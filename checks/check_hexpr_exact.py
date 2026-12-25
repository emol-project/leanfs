# hexpr's reduction in exact arithmetic (preparation of the Lean reducer, LeanFSHexpr).
# Numbers: Q[sqrt n, n squarefree], as {n: Fraction}; no floating point anywhere.
#  1. The 9j in the form the Lean reducer will use,
#       ninej = sqrt(D(abc) D(def) D(ghi) D(adg) D(beh) D(cfi)) * (a rational sum over k),
#     against Edmonds' sum of products of three 6j (each 6j = racah6 * sqrt(D D D D), LeanFS `sixj`).
#  2. The reduced elements <g|h|f> of hexpr's ten one-orbital operators (the signs of hexpr's table: CCS = -[a+a+]^0,
#     AAS = [a~a~]^0, CCA = -1/2 ([a+a+]^0 a~)^(1/2), CAA = -1/2 (a+ [a~a~]^0)^(1/2), CCAA = -1/2 ([a+a+]^0 [a~a~]^0)^0).
#  3. Sasaki's recursion: for all CSF pairs and operator chains of 2 and 3 orbitals and a sample of 4 orbitals the
#     reduced element R = sum (theta q, Phi M'|Psi M) <Psi_M|Theta_q|Phi_M'> (the same for every M) is exactly
#       prod_k (-1)^(n(Theta_(k-1)) n(f_k)) sqrt([theta_k][Phi_k][g_k][Psi_(k-1)]) {9j} r(g_k, h_k, f_k)
#     (LeanFS `stepU`, `tower_hexpr`), and every factor is c sqrt(n) with c rational: one term.
#  4. The chain table of hexpr_rank2e_pair (rank2e_table.h, 222 rows): every row is an exact identity of operators on
#     the Fock space of four orbitals, O^{(k1 k2)K}_M(ijkl) = sum_c coef_c (chain c)_M for every M.
#  Controls: a changed sign of one chain coefficient, a changed rank in a chain, the 9j with two rows exchanged.
# The table is checks/hexpr_rank2e_table.h, a copy of c/src/csf/rank2e_table.h of hexpr (MIT licence, the same authors;
# its commit 2ba1100). Usage: python check_hexpr_exact.py [another copy of rank2e_table.h]
from fractions import Fraction as Fr
from math import factorial as fa, gcd
import os, re, sys, random

# ------------------------------------------------------------------ numbers
def sqf(n):
    s, m, p = 1, 1, 2
    while p * p <= n:
        e = 0
        while n % p == 0: n //= p; e += 1
        s *= p ** (e // 2)
        if e % 2: m *= p
        p += 1
    return s, m * n

class Nb:
    __slots__ = ('d',)
    def __init__(self, d=None): self.d = d if d is not None else {}
    @staticmethod
    def of(x): return Nb({1: Fr(x)}) if x else Nb()
    @staticmethod
    def sqrt(q):  # q a nonnegative rational
        q = Fr(q)
        if q == 0: return Nb()
        s, m = sqf(q.numerator * q.denominator)
        return Nb({m: Fr(s, q.denominator)})
    def __add__(self, o):
        d = dict(self.d)
        for n, c in o.d.items():
            c2 = d.get(n, 0) + c
            if c2: d[n] = c2
            else: d.pop(n, None)
        return Nb(d)
    def __neg__(self): return Nb({n: -c for n, c in self.d.items()})
    def __sub__(self, o): return self + (-o)
    def __mul__(self, o):
        if not isinstance(o, Nb):
            return Nb({n: c * o for n, c in self.d.items()}) if o else Nb()
        d = {}
        for n1, c1 in self.d.items():
            for n2, c2 in o.d.items():
                g = gcd(n1, n2); n = n1 * n2 // (g * g); c = d.get(n, 0) + c1 * c2 * g
                if c: d[n] = c
                else: d.pop(n, None)
        return Nb(d)
    __rmul__ = __mul__
    def __eq__(self, o): return self.d == (o.d if isinstance(o, Nb) else Nb.of(o).d)
    def __bool__(self): return bool(self.d)
    def mono(self): return len(self.d) <= 1
    def __repr__(self): return ' + '.join(f"{c}*sqrt({n})" for n, c in sorted(self.d.items())) or '0'

ZERO, ONE = Nb(), Nb.of(1)

def tri(a, b, c): return (a + b + c) % 2 == 0 and abs(a - b) <= c <= a + b
def D(a, b, c): return Fr(fa((a+b-c)//2) * fa((a-b+c)//2) * fa((-a+b+c)//2), fa((a+b+c)//2 + 1))

def cg(j1, m1, j2, m2, J, M):  # doubled; Condon-Shortley
    if m1 + m2 != M or not tri(j1, j2, J) or abs(m1) > j1 or abs(m2) > j2 or abs(M) > J: return ZERO
    if (j1 + m1) % 2 or (j2 + m2) % 2 or (J + M) % 2: return ZERO
    pre2 = Fr((J + 1) * fa((j1+j2-J)//2) * fa((j1-j2+J)//2) * fa((-j1+j2+J)//2), fa((j1+j2+J)//2 + 1))
    pre2 *= fa((j1+m1)//2) * fa((j1-m1)//2) * fa((j2+m2)//2) * fa((j2-m2)//2) * fa((J+M)//2) * fa((J-M)//2)
    s = Fr(0)
    for z in range(0, (j1 + j2 + J)//2 + 2):
        d = [z, (j1+j2-J)//2 - z, (j1-m1)//2 - z, (j2+m2)//2 - z, (J-j2+m1)//2 + z, (J-j1-m2)//2 + z]
        if min(d) < 0: continue
        s += Fr((-1)**z, fa(d[0]) * fa(d[1]) * fa(d[2]) * fa(d[3]) * fa(d[4]) * fa(d[5]))
    return Nb.sqrt(pre2) * s

def racah6(a, b, c, d, e, f):  # LeanFS Whipple.racah6 (rational), with the triangle conditions
    if not (tri(a, b, c) and tri(a, e, f) and tri(d, b, f) and tri(d, e, c)): return Fr(0)
    t = [(a+b+c)//2, (a+e+f)//2, (d+b+f)//2, (d+e+c)//2]; u = [(a+b+d+e)//2, (b+c+e+f)//2, (c+a+f+d)//2]
    return sum(Fr((-1)**k * fa(k+1), fa(k-t[0]) * fa(k-t[1]) * fa(k-t[2]) * fa(k-t[3]) * fa(u[0]-k) * fa(u[1]-k)
               * fa(u[2]-k)) for k in range(max(t), min(u) + 1))
def sixj(a, b, c, d, e, f):
    r = racah6(a, b, c, d, e, f)
    return Nb.sqrt(D(a, b, c) * D(a, e, f) * D(d, b, f) * D(d, e, c)) * r if r else ZERO

def nine_tri(a, b, c, d, e, f, g, h, i):
    return tri(a, b, c) and tri(d, e, f) and tri(g, h, i) and tri(a, d, g) and tri(b, e, h) and tri(c, f, i)
def ninej_edmonds(a, b, c, d, e, f, g, h, i):  # LeanFS ninej: rows (a b c), (d e f), (g h i)
    if not nine_tri(a, b, c, d, e, f, g, h, i): return ZERO
    s = ZERO
    for k in range(0, d + h + 1):
        if tri(d, h, k) and tri(a, k, i) and tri(b, f, k):
            s = s + (-1)**k * (k + 1) * sixj(a, b, c, f, i, k) * sixj(d, e, f, b, k, h) * sixj(g, h, i, k, a, d)
    return s
def ninej_rat(a, b, c, d, e, f, g, h, i):  # (rational, radicand): ninej = rational * sqrt(radicand)
    if not nine_tri(a, b, c, d, e, f, g, h, i): return Fr(0), Fr(1)
    s = Fr(0)
    for k in range(0, d + h + 1):
        if tri(d, h, k) and tri(a, k, i) and tri(b, f, k):
            s += ((-1)**k * (k + 1) * racah6(a, b, c, f, i, k) * racah6(d, e, f, b, k, h) * racah6(g, h, i, k, a, d)
                  * D(a, i, k) * D(b, f, k) * D(d, h, k))
    return s, D(a, b, c) * D(d, e, f) * D(g, h, i) * D(a, d, g) * D(b, e, h) * D(c, f, i)
def ninej(*x):
    r, q = ninej_rat(*x)
    return Nb.sqrt(q) * r

fails = 0
def report(ok, msg):
    global fails
    fails += not ok
    print(('ok   ' if ok else 'FAIL ') + msg)

# ---- 1. the two forms of the 9j
cnt = bad = 0
import itertools
random.seed(11)
for x in list(itertools.product(range(0, 4), repeat=9)) + [[random.choice(range(0, 8)) for _ in range(9)] for _ in range(400000)]:
    if not nine_tri(*x): continue
    cnt += 1; bad += not (ninej_edmonds(*x) == ninej(*x))
report(bad == 0 and cnt > 500, f"9j = sqrt(six triangles) * rational sum, against the sum of three 6j: {cnt} cases, bad {bad}")

# ------------------------------------------------------------------ Fock space (as in check_hexpr_lj.py)
def key(k, m): return (-k, -m)
def cre(p, v):
    out = {}
    for det, c in v.items():
        if p in det: continue
        sgn = (-1) ** sum(1 for x in det if x < p)
        nd = tuple(sorted(det + (p,)))
        out[nd] = c * sgn
    return out
def ann(p, v):
    out = {}
    for det, c in v.items():
        if p not in det: continue
        sgn = (-1) ** sum(1 for x in det if x < p)
        out[tuple(x for x in det if x != p)] = c * sgn
    return out
def add(u, v, s=ONE):
    w = dict(u)
    for k_, c in v.items():
        c2 = w.get(k_, ZERO) + s * c
        if c2: w[k_] = c2
        else: w.pop(k_, None)
    return w
def dot(u, v):
    s = ZERO
    for k_, c in u.items():
        if k_ in v: s = s + c * v[k_]
    return s

def couple(A, B, c):  # (A B)^c, A applied after B
    ra, na, fa_ = A; rb, nb, fb = B
    def comp(q):
        def f(v):
            out = {}
            for qa in range(-ra, ra + 1, 2):
                qb = q - qa
                if abs(qb) > rb: continue
                w = cg(ra, qa, rb, qb, c, q)
                if w: out = add(out, fa_(qa)(fb(qb)(v)), w)
            return out
        return f
    return (c, na + nb, comp)
def scal(A, x):
    r, n, f = A
    return (r, n, lambda q: (lambda v: {d: c * x for d, c in f(q)(v).items()}))

def one_ops(k):
    I = (0, 0, lambda q: (lambda v: v))
    C = (1, 1, lambda q: (lambda v: cre(key(k, q), v)))
    A = (1, 1, lambda q: (lambda v: {d: c * (-1) ** ((1 - q) // 2) for d, c in ann(key(k, -q), v).items()}))
    CC = couple(C, C, 0); AA = couple(A, A, 0)
    return {'I': I, 'C': C, 'A': A, 'CAS': couple(C, A, 0), 'CAT': couple(C, A, 2), 'CCS': scal(CC, -1), 'AAS': AA,
            'CCA': scal(couple(CC, A, 1), Fr(-1, 2)), 'CAA': scal(couple(C, AA, 1), Fr(-1, 2)),
            'CCAA': scal(couple(CC, AA, 0), Fr(-1, 2))}
RANK = {'I': 0, 'C': 1, 'A': 1, 'CAS': 0, 'CAT': 2, 'CCS': 0, 'AAS': 0, 'CCA': 1, 'CAA': 1, 'CCAA': 0}
DELTA = {'I': 0, 'C': 1, 'A': -1, 'CAS': 0, 'CAT': 0, 'CCS': 2, 'AAS': -2, 'CCA': 1, 'CAA': -1, 'CCAA': 0}
NOPS = {'I': 0, 'C': 1, 'A': 1, 'CAS': 2, 'CAT': 2, 'CCS': 2, 'AAS': 2, 'CCA': 3, 'CAA': 3, 'CCAA': 4}

def orb_state(k, f):
    if f == 0: return (0, lambda m: (lambda v: v))
    if f == 1: return (1, lambda m: (lambda v: cre(key(k, m), v)))
    return (0, lambda m: (lambda v: cre(key(k, 1), cre(key(k, -1), v))))
SPIN = {0: 0, 1: 1, 2: 0}

def csf(fs, Ss):  # occupations fs[k-1] in 0, 1, 2; Ss[k-1] = Phi_k (doubled)
    st = {0: {(): ONE}}; S0 = 0
    for k, (f, S) in enumerate(zip(fs, Ss), start=1):
        sf, F = orb_state(k, f)
        new = {}
        for M in range(-S, S + 1, 2):
            v = {}
            for m in range(-sf, sf + 1, 2):
                M0 = M - m
                if M0 not in st: continue
                w = cg(sf, m, S0, M0, S, M)
                if w: v = add(v, F(m)(st[M0]), w)
            new[M] = v
        st, S0 = new, S
    return st

def red(bra, ket, op, Sb, Sk):
    r, _, comp = op
    vals = []
    for M in range(-Sb, Sb + 1, 2):
        s = ZERO
        for q in range(-r, r + 1, 2):
            Mp = M - q
            if abs(Mp) > Sk: continue
            w = cg(r, q, Sk, Mp, Sb, M)
            if w: s = s + w * dot(bra[M], comp(q)(ket[Mp]))
        vals.append(s)
    return vals

# ---- 2. the one-orbital reduced elements
OPS1 = one_ops(1)
RONE = {}
for g in (0, 1, 2):
    for h, op in OPS1.items():
        for f in (0, 1, 2):
            if g != f + DELTA[h] or not tri(op[0], SPIN[f], SPIN[g]): RONE[(g, h, f)] = ZERO; continue
            RONE[(g, h, f)] = red(csf([g], [SPIN[g]]), csf([f], [SPIN[f]]), op, SPIN[g], SPIN[f])[0]
nz = {k: v for k, v in RONE.items() if v}
report(len(nz) == 15 and all(v.mono() for v in nz.values()),
       "one-orbital reduced elements r(g, h, f): " + ', '.join(f"{g}{h}{f}: {v}" for (g, h, f), v in sorted(nz.items(), key=str)))
# hexpr's <g~ h f> = sqrt([g]) r: Table of the one-orbital matrix elements of the v1 paper
GHF = {k: Nb.sqrt(SPIN[k[0]] + 1) * v for k, v in nz.items()}
print("     <g~ h f> = sqrt([g]) r: " + ', '.join(f"{g}{h}{f}: {v}" for (g, h, f), v in sorted(GHF.items(), key=str)))

# ---- 3. the recursion
def walks(spins):  # all sequences of intermediate couplings
    out = [[]]
    for s in spins:
        out = [w + [c] for w in out for c in range(abs(s - (w[-1] if w else 0)), s + (w[-1] if w else 0) + 1, 2)]
    return out

def product(hs, fs, gs, th, Phi, Psi, swap=False):
    p, nTh, P0, S0, T0 = ONE, 0, 0, 0, 0
    mono = True
    for k in range(len(hs)):
        sgn = (-1) ** (nTh * fs[k])
        f9, g9 = SPIN[fs[k]], SPIN[gs[k]]
        if swap: nj = ninej(f9, P0, Phi[k], RANK[hs[k]], T0, th[k], g9, S0, Psi[k])
        else: nj = ninej(RANK[hs[k]], T0, th[k], f9, P0, Phi[k], g9, S0, Psi[k])
        fac = Nb.sqrt((th[k] + 1) * (Phi[k] + 1) * (g9 + 1) * (S0 + 1)) * nj * RONE[(gs[k], hs[k], fs[k])] * sgn
        mono = mono and fac.mono()
        p = p * fac
        nTh += NOPS[hs[k]]; P0, S0, T0 = Phi[k], Psi[k], th[k]
    return p, mono

names = list(OPS1)
_csf = {}
def csf_c(fs, Ss):
    k = (tuple(fs), tuple(Ss))
    if k not in _csf: _csf[k] = csf(fs, Ss)
    return _csf[k]

def run_case(hs, fs):
    """All couplings of one choice of operators and ket occupations; returns (cases, nonzero, bad, badM, mono, swapbad)."""
    N = len(hs)
    gs = [f + DELTA[h] for f, h in zip(fs, hs)]
    if min(gs) < 0 or max(gs) > 2: return None
    ops = [one_ops(k + 1)[hs[k]] for k in range(N)]
    res = [0, 0, 0, 0, 0, 0]
    for th in walks([RANK[h] for h in hs]):
        Theta = ops[0]
        for k in range(1, N): Theta = couple(ops[k], Theta, th[k])
        for Phi in walks([SPIN[f] for f in fs]):
            ket = csf_c(fs, Phi)
            for Psi in walks([SPIN[g] for g in gs]):
                if not tri(th[-1], Phi[-1], Psi[-1]): continue
                vals = red(csf_c(gs, Psi), ket, Theta, Psi[-1], Phi[-1])
                pred, mono = product(hs, fs, gs, th, Phi, Psi)
                res[0] += 1; res[1] += bool(vals[0]); res[2] += not (vals[0] == pred)
                res[3] += any(not (v == vals[0]) for v in vals); res[4] += not mono
                res[5] += not (product(hs, fs, gs, th, Phi, Psi, swap=True)[0] == vals[0])
    return res

tot = [0] * 6
for N in (2, 3):
    for hs in itertools.product(names, repeat=N):
        for fs in itertools.product((0, 1, 2), repeat=N):
            r = run_case(list(hs), list(fs))
            if r: tot = [a + b for a, b in zip(tot, r)]
all23 = tot[0]
random.seed(7)
for _ in range(400):
    r = run_case([random.choice(names) for _ in range(4)], [random.choice((0, 1, 2)) for _ in range(4)])
    if r: tot = [a + b for a, b in zip(tot, r)]
report(tot[2] == 0 and tot[3] == 0 and tot[4] == 0 and tot[1] > 1000,
       f"recursion, exact: {tot[0]} cases ({all23} = all of 2 and 3 orbitals), nonzero {tot[1]}, bad {tot[2]}, "
       f"M-dependent {tot[3]}, factors that are not one term {tot[4]}")
report(tot[5] > 0, f"control: the 9j with the rows of h and f exchanged differs in {tot[5]} cases")

# ---- 4. the chain table of hexpr_rank2e_pair
path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'hexpr_rank2e_table.h')
if not path or not os.path.exists(path):
    print("skip rank2e_table.h (give its path as the argument)")
else:
    src = open(path, encoding='utf-8').read()
    pats = [[int(x) for x in m.group(2).split(',')][:int(m.group(1))]
            for m in re.finditer(r'\{ "case\w+", (\d), \{ ([\d, ]+) \} \}', src)]
    K1, K2, KK = [0, 1, 0, 1, 1, 1], [0, 0, 1, 1, 1, 1], [0, 1, 1, 0, 1, 2]
    rows = []
    for m in re.finditer(r'\{ (\d+), (\d), \{ (\d), (\d), (\d), (\d) \}, (\d), \{(.*?)\n  \} \}', src, re.S):
        chains = [(int(c.group(1)), int(c.group(2)), int(c.group(3)), c.group(4).replace(' ', '').split(','),
                   [int(x) for x in c.group(5).split(',')])
                  for c in re.finditer(r'\{\s*[-\d.e]+,\s*(-?\d+),\s*(\d+),\s*(\d+), \{ ([\w, ]+) \}, \{ ([\d, ]+) \} \}', m.group(8))]
        assert len(chains) == int(m.group(7))
        rows.append((int(m.group(1)), int(m.group(2)), [int(m.group(i)) for i in (3, 4, 5, 6)], chains))
    CODE = {'OP_A': 'A', 'OP_C': 'C', 'OP_AAS': 'AAS', 'OP_CAS': 'CAS', 'OP_CAT': 'CAT', 'OP_CCS': 'CCS',
            'OP_CAA': 'CAA', 'OP_CCA': 'CCA', 'OP_CCAA': 'CCAA'}
    NO = 4
    spinorb = [key(k, m) for k in range(1, NO + 1) for m in (1, -1)]
    DETS = [tuple(sorted(c)) for r in range(len(spinorb) + 1) for c in itertools.combinations(spinorb, r)]
    ONEOP = {k: one_ops(k) for k in range(1, NO + 1)}

    def target(i, j, k, l, k1, k2, K):  # O^{(k1 k2)K}(ijkl), doubled ranks
        C = lambda p: ONEOP[p]['C'][2]; A = lambda p: ONEOP[p]['A'][2]
        def comp(M):
            def f(v):
                out = {}
                for m1 in range(-k1, k1 + 1, 2):
                    m2 = M - m1
                    if abs(m2) > k2: continue
                    w0 = cg(k1, m1, k2, m2, K, M)
                    if not w0: continue
                    for mu in (1, -1):
                        nu = m1 - mu
                        if abs(nu) != 1: continue
                        w1 = cg(1, mu, 1, nu, k1, m1)
                        if not w1: continue
                        for rho in (1, -1):
                            lam = m2 - rho
                            if abs(lam) != 1: continue
                            w2 = cg(1, rho, 1, lam, k2, m2)
                            if not w2: continue
                            out = add(out, C(i)(mu)(C(k)(rho)(A(l)(lam)(A(j)(nu)(v)))), w0 * w1 * w2)
                return out
            return f
        return comp
    def chain_op(codes, thetas):
        T = None
        for p, (c, th) in enumerate(zip(codes, thetas), start=1):
            h = ONEOP[p][CODE[c]]
            T = h if T is None else couple(h, T, th - 1)
            assert T[0] == th - 1
        return T
    def row_ok(row, flip=None, rank=None):
        pat, typ, lab, chains = row
        n = len(pats[pat])
        i, j, k, l = [x + 1 for x in lab]
        K = 2 * KK[typ]
        tg = target(i, j, k, l, 2 * K1[typ], 2 * K2[typ], K)
        chs = []
        for ci, (sg, num, den, codes, thetas) in enumerate(chains):
            thetas = list(thetas[:n]); codes = codes[:n]
            if rank is not None and ci == 0:
                thetas[rank[0]] = rank[1]
                if any(not tri(RANK[CODE[codes[q]]], (thetas[q - 1] - 1) if q else 0, thetas[q] - 1) for q in range(n)) \
                        or thetas[0] - 1 != RANK[CODE[codes[0]]] or thetas[-1] - 1 != K: return None
            if flip == ci: sg = -sg
            chs.append((Nb.sqrt(Fr(num, den)) * sg, chain_op(codes, thetas)))
        for M in range(-K, K + 1, 2):
            for d in DETS:
                v = {d: ONE}
                lhs = tg(M)(v)
                for coef, T in chs: lhs = add(lhs, T[2](M)(v), -coef)
                if lhs: return False
        return True
    # the cells of the pattern must be the creators and annihilators of the row's labels
    bad = badpat = 0
    for row in rows:
        pat, typ, lab, chains = row
        cells = [0] * len(pats[pat])
        cells[lab[0]] += 3; cells[lab[2]] += 3; cells[lab[1]] += 1; cells[lab[3]] += 1
        badpat += cells != pats[pat]
        bad += not row_ok(row)
    report(len(rows) == 222 and bad == 0 and badpat == 0,
           f"rank2e_table.h: {len(rows)} rows, {sum(len(r[3]) for r in rows)} chains; exact operator identities on the "
           f"Fock space of 4 orbitals (all M, all 256 determinants): bad {bad}, patterns bad {badpat}")
    random.seed(3)
    cflip = sum(row_ok(r, flip=0) is False for r in random.sample(rows, 12))
    crank = 0; tried = 0
    for r in rows:
        n = len(pats[r[0]])
        for pos in range(n - 1):
            for new in (1, 2, 3, 4):
                if new == r[3][0][4][pos]: continue
                x = row_ok(r, rank=(pos, new))
                if x is not None: tried += 1; crank += x is False
        if tried >= 12: break
    report(cflip == 12 and crank == tried and tried >= 12,
           f"controls: a changed sign fails in {cflip} of 12 rows, a changed intermediate rank in {crank} of {tried}")

print(f"FAILURES {fails}")
sys.exit(1 if fails else 0)
