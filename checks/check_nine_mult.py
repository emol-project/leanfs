"""The 9-Gamma with multiplicity for O* and I* (LeanFS stage J: `NineMult`, `MSys.nine_sum`).

Reads tables/ostar_mult.json, tables/istar_mult.json (written by tools/gen_mult_cg.py) and checks:
  1. the couplings: in the unitary bases rho' = S rho S^-1 of the Lean channels (`check_ostar.py`, `check_istar.py`)
     they are intertwiners, commute with the time reversal (real, `D = R`), are orthonormal (b_r^dag b_s = delta) and
     complete (sum b b^dag = 1), with the multiplicities 2 (O*) and 3 (I*);
  2. the 6-Gamma tables: recomputed from the couplings, real and orthogonal (F F^T = 1);
  3. the pentagon, on samples of four channels, from the 6-Gamma; control: re-gauging one coupling inside one
     6-Gamma only breaks it;
  4. gauge invariants: after random orthogonal re-gauges of all multiplicity labels the 6-Gamma change, but their
     block norms ||F_(e, f)||^2 and the pentagon do not;
  5. **`MSys.nine_sum`**: the 9-Gamma (gauge matrix from (12)(34) to (13)(24)) equals the sum
     sum W' kappa s W kappa_1 of the numbers `IsRecL`, `IsRecW`, `IsSwap` as Lean defines them (one entry of a gauge
     matrix each), over all channels and multiplicity labels; also for random real non-orthogonal gauges (a = b^-1),
     which `MSys` allows; the block norms of the 9-Gamma are invariant under orthogonal re-gauges; control: the sum
     restricted to the first multiplicity label fails.
Standard library only.
"""
import contextlib
import io
import json
import math
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, 'tools'))
import gen_mult_cg as GM  # noqa: E402

mm, dag, conjm, inverse, ltens, rtens, swapP, trace = (GM.mm, GM.dag, GM.conjm, GM.inverse, GM.ltens, GM.rtens,
                                                       GM.swapP, GM.trace)
FAIL = []


def report(label, ok, detail=""):
    print(f"  [{'ok' if ok else 'FAIL'}] {label}" + (f"  ({detail})" if detail else ""))
    if not ok:
        FAIL.append(label)


def dev(A, B):
    return max((abs(complex(a) - complex(b)) for r1, r2 in zip(A, B) for a, b in zip(r1, r2)), default=0)


def dec(M):
    return [[complex(re, im) for re, im in row] for row in M]


class Tab:
    def __init__(self, name):
        with open(os.path.join(ROOT, 'tables', f'{name}_mult.json'), encoding='utf-8') as fh:
            d = json.load(fh)
        self.name, self.CH, self.DIM = name, d['channels'], d['dim']
        self.S = {x: dec(M) for x, M in d['S'].items()}
        self.cg = {tuple(k.split('|')): [dec(B) for B in Bs] for k, Bs in d['cg'].items()}
        self.six_tab = d['six']

    def m(self, x, y, z):
        return len(self.cg.get((x, y, z), []))


def lean_reps(name):
    with contextlib.redirect_stdout(io.StringIO()):
        if name == 'ostar':
            import check_ostar as O
            A = {x: [list(r) for r in zip(*[O.Tx(x, [1 if i == k else 0 for i in range(O.DIM[x])])
                                            for k in range(O.DIM[x])])] for x in O.CH}
            return [O.C4, O.C3], O.rho, A
        import check_istar as I
        return list(I.GENS), I.rho, {x: I.tau(x) for x in I.CH}


def kron(A, B):
    return [[a * b for a in ra for b in rb] for ra in A for rb in B]


# ---------------------------------------------------------------- 6-Gamma and pentagon
class Gauge:
    """Couplings b and duals a (any real gauge) with memoized 6-Gamma and recoupling numbers."""

    def __init__(self, T, b, a):
        self.T, self.b, self.a, self.D, self.memo = T, b, a, T.DIM, {}

    def F(self, a, b, c, d):
        k = ('F', a, b, c, d)
        if k not in self.memo:
            left, right, F = GM.six(self.T, self.b, self.a, a, b, c, d)
            self.memo[k] = {l: {r: complex(F[i][j]).real for j, r in enumerate(right)} for i, l in enumerate(left)}
        return self.memo[k]

    def cached(f):
        def g(self, *k):
            key = (f.__name__,) + k
            if key not in self.memo:
                self.memo[key] = f(self, *k)
            return self.memo[key]
        return g

    @cached
    def recL(self, e, x, y, x1, z0, z, p1, q, p0, p):
        """`MSys.IsRecL p₁ q p₀ p`: a_q (a_p₁ (x) 1) (1 (x) b_p₀) b_p = kappa."""
        V = rtens(self.D[e], self.b[(x, y, z0)][p0], self.b[(e, z0, z)][p])
        V = mm(self.a[(x1, y, z)][q], ltens(self.a[(e, x, x1)][p1], self.D[y], V))
        return complex(trace(V)).real / self.D[z]

    @cached
    def recW(self, e1, e2, pi, z0, z1, z, l, p1, p, q):
        """`MSys.IsRecW l p′ p q`: a_p (1 (x) a_p′) (b_l (x) 1) b_q = w."""
        V = ltens(self.b[(e1, e2, pi)][l], self.D[z0], self.b[(pi, z0, z)][q])
        V = mm(self.a[(e1, z1, z)][p], rtens(self.D[e1], self.a[(e2, z0, z1)][p1], V))
        return complex(trace(V)).real / self.D[z]

    @cached
    def swap(self, x, y, z, p, q):
        V = mm(self.a[(y, x, z)][q], mm(swapP(self.D[x], self.D[y]), self.b[(x, y, z)][p]))
        return complex(trace(V)).real / self.D[z]


def labs(T, x, y):
    return [(z, r) for z in T.CH for r in range(T.m(x, y, z))]


def pentagon(g, a, b, c, d, u, override=None):
    """max |P1 - P2| over the entries <a(b(cd)) | ((ab)c)d> -> u; `override` replaces F(a b c -> g) for one g."""
    T, m, worst = g.T, g.T.m, 0.0
    F = lambda *k: override[1] if override and k == override[0] else g.F(*k)
    for e, r1 in labs(T, a, b):
        for gg, r2 in labs(T, e, c):
            for r3 in range(m(gg, d, u)):
                for h, s1 in labs(T, c, d):
                    for k, s2 in labs(T, b, h):
                        for s3 in range(m(a, k, u)):
                            p1 = sum(F(e, c, d, u)[(gg, r2, r3)][(h, s1, t)] * F(a, b, h, u)[(e, r1, t)][(k, s2, s3)]
                                     for t in range(m(e, h, u)))
                            p2 = sum(F(a, b, c, gg)[(e, r1, r2)][(f, q1, q2)] * F(a, f, d, u)[(gg, q2, r3)][(k, q3, s3)]
                                     * F(b, c, d, k)[(f, q1, q3)][(h, s1, s2)]
                                     for f, q1 in labs(T, b, c) for q2 in range(m(a, f, gg))
                                     for q3 in range(m(f, d, k)))
                            worst = max(worst, abs(p1 - p2))
    return worst


def rand_orth(rng, n):
    Q = []
    while len(Q) < n:
        v = [rng.gauss(0, 1) for _ in range(n)]
        for q in Q:
            c = sum(a * b for a, b in zip(q, v))
            v = [b - c * a for a, b in zip(q, v)]
        nv = math.sqrt(sum(a * a for a in v))
        if nv > 1e-3:
            Q.append([a / nv for a in v])
    return Q


def regauge(T, b, a, rng, orth=True):
    """b'_r = sum_s b_s G_sr, a'_r = sum_s (G^-1)_rs a_s, G real orthogonal or a random invertible real matrix."""
    b2, a2 = {}, {}
    for k, Bs in b.items():
        n = len(Bs)
        G = rand_orth(rng, n) if orth else [[(1 if i == j else 0) + 0.6 * rng.gauss(0, 1) for j in range(n)]
                                            for i in range(n)]
        Gi = [[v.real for v in row] for row in inverse(G)]
        b2[k] = [[[sum(Bs[s][i][j] * G[s][r] for s in range(n)) for j in range(len(Bs[0][0]))]
                  for i in range(len(Bs[0]))] for r in range(n)]
        As = a[k]
        a2[k] = [[[sum(Gi[r][s] * As[s][i][j] for s in range(n)) for j in range(len(As[0][0]))]
                  for i in range(len(As[0]))] for r in range(n)]
    return Gauge(T, b2, a2)


# ---------------------------------------------------------------- 9-Gamma
def nine_direct(g, e1, e2, e3, e4, u):
    """`nine u` : entries (Tb.a o Ta.b), labels (x' r' z' s' t'), (x r z s t)."""
    T, D, b, a = g.T, g.D, g.b, g.a
    d1, d2, d3, d4 = D[e1], D[e2], D[e3], D[e4]
    perm = [((i1 * d3 + i3) * d2 + i2) * d4 + i4 for i1 in range(d1) for i2 in range(d2) for i3 in range(d3)
            for i4 in range(d4)]                                   # index in (13)(24) of the vector of 1234
    TaB, TbA = {}, {}
    for x, r in labs(T, e1, e2):
        for z, s in labs(T, e3, e4):
            for t in range(T.m(x, z, u)):
                Bt, Br, Bs = b[(x, z, u)][t], b[(e1, e2, x)][r], b[(e3, e4, z)][s]
                cols = []
                for j in range(D[u]):
                    N = [[Bt[i * D[z] + k][j] for k in range(D[z])] for i in range(D[x])]
                    cols.append([v for row in mm(mm(Br, N), [list(c) for c in zip(*Bs)]) for v in row])
                TaB[(x, r, z, s, t)] = cols
    for x, r in labs(T, e1, e3):
        for z, s in labs(T, e2, e4):
            for t in range(T.m(x, z, u)):
                At, Ar, As = a[(x, z, u)][t], a[(e1, e3, x)][r], a[(e2, e4, z)][s]
                rows = []
                for i in range(D[u]):
                    R = [[At[i][k * D[z] + l] for l in range(D[z])] for k in range(D[x])]
                    w = [v for row in mm(mm([list(c) for c in zip(*Ar)], R), As) for v in row]
                    rows.append([w[p] for p in perm])
                TbA[(x, r, z, s, t)] = rows
    return {(l2, l1): complex(sum(sum(p * q for p, q in zip(TbA[l2][i], TaB[l1][i])) for i in range(D[u]))).real
            / D[u] for l2 in TbA for l1 in TaB}


def nine_lean(g, e1, e2, e3, e4, u, l2, l1, first=False):
    """The sum of `MSys.nine_sum` for the entry (l2 = (x' r' z' s' t'), l1 = (x r z s t))."""
    T, m = g.T, g.T.m
    (x1, r1, z1, s1, t1), (x, r, z, s, t) = l2, l1
    R = (lambda n: range(min(n, 1))) if first else range
    tot = 0.0
    for y in T.CH:
        for q1 in range(m(x1, e2, y)):
            for p in R(m(y, e4, u)):
                W1 = g.recW(x1, e2, y, e4, z1, u, q1, s1, t1, p)
                if abs(W1) < 1e-13:
                    continue
                for q in R(m(x, e3, y)):
                    k1 = g.recL(x, e3, e4, y, z, u, q, p, s, t)
                    if abs(k1) < 1e-13:
                        continue
                    for w in T.CH:
                        for l in R(m(e2, e3, w)):
                            for mu in R(m(e1, w, y)):
                                W = g.recW(e1, e2, x, e3, w, y, r, l, mu, q)
                                for l1_ in R(m(e3, e2, w)):
                                    tot += (W1 * g.recL(e1, e3, e2, x1, w, y, r1, q1, l1_, mu)
                                            * g.swap(e2, e3, w, l, l1_) * W * k1)
    return tot


def block_norms(N):
    out = {}
    for (l2, l1), v in N.items():
        k = (l2[0], l2[2], l1[0], l1[2])
        out[k] = out.get(k, 0) + v * v
    return out


# ---------------------------------------------------------------- run
PENT = {'ostar': 40, 'istar': 12}
NINE = {'ostar': [('u', 'u', 'u', 'u'), ('u', 't1', 'u', 't2'), ('e1', 'u', 't2', 'u')],
        'istar': [("g'", "i'", 'e1', "i'"), ("i'", "g'", "g'", 'e2')]}
rng = random.Random(23)
for name in ('ostar', 'istar'):
    T = Tab(name)
    print(f"== {name}: {len(T.CH)} channels, {len(T.cg)} coupling triples, multiplicities "
          f"{sorted({len(v) for v in T.cg.values()})}, {len(T.six_tab)} 6-Gamma blocks")
    gens, rho, A = lean_reps(name)
    # 1. couplings
    Sinv = {x: inverse(T.S[x]) for x in T.CH}
    rp = {x: [mm(mm(T.S[x], rho(x, M)), Sinv[x]) for M in gens] for x in T.CH}
    Ap = {x: mm(mm(T.S[x], A[x]), conjm(Sinv[x])) for x in T.CH}
    e_unit = max(dev(mm(dag(R), R), GM.ident(len(R))) for x in T.CH for R in rp[x])
    e_int = e_T = e_on = 0.0
    for (x, y, z), Bs in T.cg.items():
        Axy, Rxy = kron(Ap[x], Ap[y]), [kron(R1, R2) for R1, R2 in zip(rp[x], rp[y])]
        for i, B in enumerate(Bs):
            e_int = max(e_int, max(dev(mm(R12, B), mm(B, R3)) for R12, R3 in zip(Rxy, rp[z])))
            e_T = max(e_T, dev(mm(Axy, conjm(B)), mm(B, Ap[z])))
            for j, B2 in enumerate(Bs):
                e_on = max(e_on, dev(mm(dag(B), B2), [[(1 if i == j and k == l else 0) for l in range(T.DIM[z])]
                                                        for k in range(T.DIM[z])]))
    e_cpl = 0.0
    for x in T.CH:
        for y in T.CH:
            n = T.DIM[x] * T.DIM[y]
            Ssum = [[0j] * n for _ in range(n)]
            for z, r in labs(T, x, y):
                Bm = T.cg[(x, y, z)][r]
                Ssum = [[a + c for a, c in zip(r1, r2)] for r1, r2 in zip(Ssum, mm(Bm, dag(Bm)))]
            e_cpl = max(e_cpl, dev(Ssum, GM.ident(n)))
    report("unitary bases; couplings intertwine, commute with T, orthonormal, complete",
           max(e_unit, e_int, e_T, e_on, e_cpl) < 1e-8,
           f"devs {e_unit:.0e} {e_int:.0e} {e_T:.0e} {e_on:.0e} {e_cpl:.0e}")
    # 2. 6-Gamma tables
    ag = GM.adj(T.cg)
    g0 = Gauge(T, T.cg, ag)
    e_tab = e_orth = 0.0
    for blk in T.six_tab:
        Fd = g0.F(*blk['abcd'])
        F = [[Fd[tuple(lb)][tuple(rb)] for rb in blk['right']] for lb in blk['left']]
        e_tab = max(e_tab, dev(F, blk['F']))
        e_orth = max(e_orth, dev(mm(F, [list(c) for c in zip(*F)]), GM.ident(len(F))),
                     0 if len(F) == len(F[0]) else 1)
    report("6-Gamma tables reproduced from the couplings; real orthogonal", max(e_tab, e_orth) < 1e-8,
           f"{len(T.six_tab)} blocks, devs {e_tab:.0e} {e_orth:.0e}")
    # 3. pentagon
    quads = [tuple(rng.choice(T.CH) for _ in range(4)) for _ in range(PENT[name])]
    cases = [(q, u) for q in quads for u in T.CH if any(T.m(e, q[3], u) for e in T.CH)]
    wp = max(pentagon(g0, *q, u) for q, u in cases)
    report("pentagon (orthonormal gauge)", wp < 1e-8, f"{len(cases)} cases, dev {wp:.0e}")
    ctl = 0
    for q, u in cases:
        a_, b_, c_, d_ = q
        for gg in T.CH:
            Fo = g0.F(a_, b_, c_, gg)
            if not Fo or all(T.m(e, c_, gg) < 2 for e in T.CH):
                continue
            gl = regauge(T, {k: v for k, v in T.cg.items() if k[2] == gg and k[1] == c_},
                         {k: v for k, v in ag.items() if k[2] == gg and k[1] == c_}, rng)
            gl.b = {**T.cg, **gl.b}
            gl.a = {**ag, **gl.a}
            ctl += pentagon(g0, *q, u, override=(('F', a_, b_, c_, gg)[1:], gl.F(a_, b_, c_, gg))) > 1e-6
            break
    report("control: one 6-Gamma in another gauge breaks the pentagon", ctl > 0, f"{ctl} cases broken")
    # 4. gauge invariants
    g1 = regauge(T, T.cg, ag, rng)
    e_bn = e_ch = 0.0
    for blk in T.six_tab:
        F0, F1 = g0.F(*blk['abcd']), g1.F(*blk['abcd'])
        n0, n1 = {}, {}
        for lb, row in F0.items():
            for rb, v in row.items():
                n0[(lb[0], rb[0])] = n0.get((lb[0], rb[0]), 0) + v * v
                n1[(lb[0], rb[0])] = n1.get((lb[0], rb[0]), 0) + F1[lb][rb] ** 2
                e_ch = max(e_ch, abs(v - F1[lb][rb]))
        e_bn = max(e_bn, max(abs(n0[k] - n1[k]) for k in n0))
    wp1 = max(pentagon(g1, *q, u) for q, u in cases[:len(cases) // 3])
    report("orthogonal re-gauge: 6-Gamma entries change, block norms and the pentagon do not",
           e_ch > 1e-2 and e_bn < 1e-8 and wp1 < 1e-8, f"change {e_ch:.2f}, norms {e_bn:.0e}, pentagon {wp1:.0e}")
    # 5. 9-Gamma
    gGL = regauge(T, T.cg, ag, rng, orth=False)
    for quad in NINE[name]:
        n_ent = e_on9 = e_gl = e_inv = big = 0.0
        n_ctl = n_mult = 0
        for u in T.CH:
            N0 = nine_direct(g0, *quad, u)
            if not N0:
                continue
            N1, NG = nine_direct(g1, *quad, u), nine_direct(gGL, *quad, u)
            for (l2, l1), v in N0.items():
                n_ent += 1
                e_on9 = max(e_on9, abs(v - nine_lean(g0, *quad, u, l2, l1)))
                e_gl = max(e_gl, abs(NG[(l2, l1)] - nine_lean(gGL, *quad, u, l2, l1)))
                big = max(big, abs(NG[(l2, l1)]))
                if abs(v - nine_lean(g0, *quad, u, l2, l1, first=True)) > 1e-6:
                    n_ctl += 1
            b0, b1 = block_norms(N0), block_norms(N1)
            e_inv = max(e_inv, max(abs(b0[k] - b1[k]) for k in b0))
            n_mult += sum(1 for l2, l1 in N0 if max(l2[1], l2[3], l2[4], l1[1], l1[3], l1[4]) > 0)
        report(f"9-Gamma {quad}: nine_sum (orthonormal and non-orthogonal gauges), invariant block norms",
               max(e_on9, e_gl / max(1, big), e_inv) < 1e-8 and n_mult > 0,
               f"{int(n_ent)} entries ({n_mult} with a label > 0), devs {e_on9:.0e} {e_gl / max(1, big):.0e} (rel.) "
               f"{e_inv:.0e}")
        report(f"control {quad}: the sum without the multiplicity labels fails", n_ctl > 0, f"{n_ctl} entries off")

print("all checks passed" if not FAIL else f"FAILED: {FAIL}")
sys.exit(1 if FAIL else 0)
