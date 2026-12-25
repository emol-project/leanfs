"""The spin-free Hamiltonian in shell tensor operators, the reduced integrals, the rearrangement into chains over
the shells, and the matrix elements between CSFs as products of step factors (docs/SHELL_ENGINE.md, sections 4-6, 11;
requests R5, R11, R12, R13, R15), against determinants. Standard library only.

A. Reduced integrals. For real orbitals and shells a, b, c, d (irreps ga .. gd of a group without multiplicity,
   all irreps real):
     X^k(ab; cd) = (1/[k]) sum_(ijkl, q) B^(ga gb -> k)[(i,j), q] B^(gc gd -> k)[(k,l), q] (a_i b_j | c_k d_l),
     (a_i b_j | c_k d_l) = sum_k X^k(ab; cd) sum_q B^(ga gb -> k)[(i,j), q] B^(gc gd -> k)[(k,l), q],
     h(a_i, d_l) = h(a, d) delta_il  (ga = gd),
   h(a, d) = h(d, a),  X^k(ab; cd) = X^k(cd; ab),  X^k(ba; cd) = s(ga, gb, k) X^k(ab; cd)  (s the exchange sign);
   and, with a~ as in tools/gen_shellops.py and the products taken in the written order,
     H = - sum_(a d) sqrt(2 [ga]) h(a, d) (a+_a a~_d)^(A1, 0)
         + sum_(a b c d) sum_k sqrt([k]) X^k(ab; cd) Z^k(a, c, d, b),
     Z^k(a, c, d, b) = a+_a a+_c a~_d a~_b coupled as ((a+_a a~_b)^(k 0) (a+_c a~_d)^(k 0))^(A1 0)
   (normal order: the coupling pairs the first with the fourth and the second with the third operator).
   The same with the products ((a+_a a~_b)^(k 0) (a+_c a~_d)^(k 0))^(A1 0) taken in that order needs the
   one-electron term 1/2 sum k(a, d) sqrt(2 [ga]) (a+_a a~_d)^(A1 0),
   k(a, d) = sum_b sum_k s(ga, gb, k) ([k]/[ga]) X^k(ab; bd).
B. Chains. Z^k(a, c, d, b) = eps * sum over the labels of
     (space recoupling) (spin recoupling) (h_N (h_(N-1) ( .. h_1)..)),
   the four operators sorted by shell (highest first, stable; eps the sign of that permutation), the operators of
   one shell coupled as in the shell tables (C, A, CA, CC, AA, (CC)A, C(AA), (CC)(AA)), the recoupling numbers the
   overlaps of the two coupling trees (`lfshell.tree_overlap`). Every pattern of coinciding shells and every order.
   In every case the squares of the recoupling numbers, over all labels of the chain, add up to 1.
C. Matrix elements. <Psi| H |Phi> between CSFs (shell states and a chain of couplings, new shell on the left) from
   A, B, the tables tables/lf/shellops_*.json and the step factor of checks/check_shell_step.py, against the
   determinants; the CSFs are an orthonormal basis of each (N, S, Gamma) (counted against the determinants).
D. Parity. The same for shells of D_inf_h, with the shell tables of C_inf_v: a state of a shell of parity p with n
   electrons has the parity p^n, a product of m operators of the shell p^m. The CSFs of D_inf_h are those of C_inf_v
   with the parities written to the labels, and so are the chains and the matrix elements; X^k(ab; cd) = 0 unless
   pa pb = pc pd, h(a, d) = 0 unless pa = pd.
Usage: python checks/check_shell_ham.py [--full]
"""
import itertools
import json
import math
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lfshell as S  # noqa: E402
import lftab as L  # noqa: E402
import gen_shellops as GO  # noqa: E402

FAIL = 0


def check(ok, msg):
    global FAIL
    if not ok:
        FAIL += 1
        print("  FAIL", msg)


# ---------------------------------------------------------------- integrals
def orbitals(sp):
    return [(s, i) for s in range(sp.N) for i in range(sp.d[s])]


def random_integrals(sp, rng):
    """Random h_pq and (pq|rs) with the permutation symmetries of real orbitals, averaged over the group."""
    orbs = orbitals(sp)
    n = len(orbs)
    h = [[0.0] * n for _ in range(n)]
    for p in range(n):
        for q in range(p + 1):
            h[p][q] = h[q][p] = rng.uniform(-1, 1)
    g = {}
    for p, q, r, s in itertools.product(range(n), repeat=4):
        key = min((p, q, r, s), (q, p, r, s), (p, q, s, r), (q, p, s, r), (r, s, p, q), (s, r, p, q), (r, s, q, p),
                  (s, r, q, p))
        if key not in g:
            g[key] = rng.uniform(-1, 1)
        g[(p, q, r, s)] = g[key]
    rho = [sp.t["_irrep"][x]["matrices"] for x in sp.gam]
    nel = len(rho[0])
    pos = {o: k for k, o in enumerate(orbs)}

    def big(e):
        R = [[0.0] * n for _ in range(n)]
        for (s, i) in orbs:
            for j in range(sp.d[s]):
                R[pos[(s, i)]][pos[(s, j)]] = complex(rho[s][e][i][j]).real
        return R
    h2 = [[0.0] * n for _ in range(n)]
    g2 = {k: 0.0 for k in itertools.product(range(n), repeat=4)}
    for e in range(nel):
        R = big(e)
        nz = [[q for q in range(n) if abs(R[p][q]) > 1e-14] for p in range(n)]
        for p in range(n):
            for q in range(n):
                h2[p][q] += sum(R[p][a] * R[q][b] * h[a][b] for a in nz[p] for b in nz[q]) / nel
        cur = g
        for axis in range(4):
            nxt = {}
            for key in itertools.product(range(n), repeat=4):
                p = key[axis]
                nxt[key] = sum(R[p][a] * cur[key[:axis] + (a,) + key[axis + 1:]] for a in nz[p])
            cur = nxt
        for key, v in cur.items():
            g2[key] += v / nel
    return h2, g2, pos


def reduced_integrals(sp, h, g, pos):
    """h(a, d) and X^k(ab; cd), with the checks of part A."""
    G = sp.G
    hred = {}
    for a in range(sp.N):
        for d in range(sp.N):
            blk = [[h[pos[(a, i)]][pos[(d, l)]] for l in range(sp.d[d])] for i in range(sp.d[a])]
            if sp.gam[a] != sp.gam[d]:
                check(max(abs(v) for r in blk for v in r) < 1e-10, "h between different irreps")
                continue
            check(all(abs(blk[i][l] - (blk[0][0] if i == l else 0.0)) < 1e-10
                      for i in range(sp.d[a]) for l in range(sp.d[d])), "h(a_i, d_l) = h(a, d) delta")
            hred[(a, d)] = blk[0][0]
    X = {}
    for a, b, c, d in itertools.product(range(sp.N), repeat=4):
        da, db, dc, dd = sp.d[a], sp.d[b], sp.d[c], sp.d[d]
        ks1, ks2 = G.products(sp.gam[a], sp.gam[b]), G.products(sp.gam[c], sp.gam[d])
        for k1 in ks1:
            B1 = G.cgs(sp.gam[a], sp.gam[b], k1)[0]
            for k2 in ks2:
                B2 = G.cgs(sp.gam[c], sp.gam[d], k2)[0]
                M = [[sum(B1[i * db + j][q] * B2[k * dd + l][q2] * g[(pos[(a, i)], pos[(b, j)], pos[(c, k)], pos[(d, l)])]
                          for i in range(da) for j in range(db) for k in range(dc) for l in range(dd))
                      for q2 in range(G.dim(k2))] for q in range(G.dim(k1))]
                if k1 != k2:
                    check(max(abs(v) for r in M for v in r) < 1e-10, "integral between different kappa")
                    continue
                check(all(abs(M[q][q2] - (M[0][0] if q == q2 else 0.0)) < 1e-10
                          for q in range(G.dim(k1)) for q2 in range(G.dim(k1))), "integral block = X delta")
                X[(a, b, c, d, k1)] = M[0][0]
        # reconstruction
        for i, j, k, l in itertools.product(range(da), range(db), range(dc), range(dd)):
            rec = 0.0
            for kap in ks1:
                if (a, b, c, d, kap) not in X:
                    continue
                B1, B2 = G.cgs(sp.gam[a], sp.gam[b], kap)[0], G.cgs(sp.gam[c], sp.gam[d], kap)[0]
                rec += X[(a, b, c, d, kap)] * sum(B1[i * db + j][q] * B2[k * dd + l][q] for q in range(G.dim(kap)))
            check(abs(rec - g[(pos[(a, i)], pos[(b, j)], pos[(c, k)], pos[(d, l)])]) < 1e-10, "reconstruction")
    return hred, X


def symmetries(sp, hred, X):
    """The relations between the reduced integrals."""
    for (a, d), v in hred.items():
        check(abs(v - hred[(d, a)]) < 1e-12, "h(a, d) = h(d, a)")
    for (a, b, c, d, k), v in X.items():
        check(abs(v - X[(c, d, a, b, k)]) < 1e-10, "X(ab; cd) = X(cd; ab)")
        check(abs(v - S.swap_sign(sp.G, sp.gam[a], sp.gam[b], k) * X[(b, a, c, d, k)]) < 1e-10, "X(ba; cd) = s X(ab; cd)")


def direct_H(sp, h, g, pos):
    """sum h_pq E_pq + 1/2 sum (pq|rs) a+_p a+_r a_s a_q on the spin-orbitals."""
    orbs = orbitals(sp)
    terms = {}
    for p, q in itertools.product(orbs, repeat=2):
        v = h[pos[p]][pos[q]]
        if abs(v) > 1e-14:
            for sg in (0, 1):
                key = (("c", sp.so(p[0], p[1], sg)), ("a", sp.so(q[0], q[1], sg)))
                terms[key] = terms.get(key, 0.0) + v
    for p, q, r, s in itertools.product(orbs, repeat=4):
        v = g[(pos[p], pos[q], pos[r], pos[s])]
        if abs(v) > 1e-14:
            for sg in (0, 1):
                for ta in (0, 1):
                    key = (("c", sp.so(p[0], p[1], sg)), ("c", sp.so(r[0], r[1], ta)),
                           ("a", sp.so(s[0], s[1], ta)), ("a", sp.so(q[0], q[1], sg)))
                    terms[key] = terms.get(key, 0.0) + 0.5 * v
    return S.Op(terms)


def Z_op(sp, a, b, c, d, kap):
    A1 = sp.G.unit
    ops = [S.create_op(sp, a), S.create_op(sp, c), S.ann_op(sp, d), S.ann_op(sp, b)]
    return ops, ((0, 3, kap), (1, 2, kap), A1), ((0, 3, 0), (1, 2, 0), 0)


def tensor_H(sp, hred, X):
    A1 = sp.G.unit
    H = S.Op()
    for (a, d), v in hred.items():
        T = S.cprod(sp, S.create_op(sp, a), S.ann_op(sp, d), A1, 0)
        H = H + T.comps[(0, 0)] * (-math.sqrt(2 * sp.d[a]) * v)
    for (a, b, c, d, kap), x in X.items():
        if abs(x) < 1e-14:
            continue
        ops, tg, ts = Z_op(sp, a, b, c, d, kap)
        Z = S.tree_operator(sp, tg, ts, ops)
        H = H + Z.comps[(0, 0)] * (math.sqrt(sp.G.dim(kap)) * x)
    return H


def part_A(group, gammas, rng):
    sp = S.Space(S.load_group(group), gammas)
    G = sp.G
    for x in G.labels:                      # conventions used by the formulas
        if G.cgs(x, x, G.unit):
            B = G.cgs(x, x, G.unit)[0]
            dx = G.dim(x)
            check(all(abs(B[i * dx + j][0] - (1 / math.sqrt(dx) if i == j else 0.0)) < 1e-12
                      for i in range(dx) for j in range(dx)), f"B(x x -> A1) = delta / sqrt dim, {x}")
        for (u, v) in ((G.unit, x), (x, G.unit)):
            B = G.cgs(u, v, x)[0]
            check(all(abs(B[i][j] - (1.0 if i == j else 0.0)) < 1e-12 for i in range(G.dim(x))
                      for j in range(G.dim(x))), f"B(A1 x -> x) = 1, {x}")
    h, g, pos = random_integrals(sp, rng)
    hred, X = reduced_integrals(sp, h, g, pos)
    symmetries(sp, hred, X)
    Hd, Ht = direct_H(sp, h, g, pos), tensor_H(sp, hred, X)
    worst = 0.0
    for n in (1, 2, 3):
        for v in S.all_dets(sp, n):
            x, y = Hd.apply(v), Ht.apply(v)
            worst = max(worst, max((abs(x.get(k, 0.0) - y.get(k, 0.0)) for k in set(x) | set(y)), default=0.0))
    check(worst < 1e-9, f"H in tensor form differs, {group} {gammas}: {worst}")
    # the same two-electron part with the products (a+_a a~_b)^(k 0) (a+_c a~_d)^(k 0) in that order
    A1 = G.unit
    Hp = S.Op()
    for (a, d), v in hred.items():
        kad = sum(S.swap_sign(G, sp.gam[a], sp.gam[b], kap) * G.dim(kap) / sp.d[a] * X[(a, b, b, d, kap)]
                  for b in range(sp.N) for kap in G.products(sp.gam[a], sp.gam[b]))
        U = S.cprod(sp, S.create_op(sp, a), S.ann_op(sp, d), A1, 0).comps[(0, 0)]
        Hp = Hp + U * (-math.sqrt(2 * sp.d[a]) * v + 0.5 * kad * math.sqrt(2 * sp.d[a]))
    for (a, b, c, d, kap), x in X.items():
        P = S.cprod(sp, S.cprod(sp, S.create_op(sp, a), S.ann_op(sp, b), kap, 0),
                    S.cprod(sp, S.create_op(sp, c), S.ann_op(sp, d), kap, 0), A1, 0)
        Hp = Hp + P.comps[(0, 0)] * (math.sqrt(G.dim(kap)) * x)
    worst2 = 0.0
    for n in (1, 2):
        for v in S.all_dets(sp, n):
            x, y = Hd.apply(v), Hp.apply(v)
            worst2 = max(worst2, max((abs(x.get(k, 0.0) - y.get(k, 0.0)) for k in set(x) | set(y)), default=0.0))
    check(worst2 < 1e-9, f"H in the product form with the one-electron term k(a, d) differs, {group}: {worst2}")
    nX = sum(1 for v in X.values() if abs(v) > 1e-12)
    print(f"  A {group} {'.'.join(gammas)}: {len(hred)} h(a,d), {len(X)} X^k(ab;cd) ({nX} nonzero), "
          f"H on 1-3 electrons: largest difference {worst:.1e}")
    return sp, h, g, pos, hred, X


# ---------------------------------------------------------------- chains
def chain_shape(shells, kinds):
    """shells[p], kinds[p] ('c' / 'a') of the operators at the positions p (in the written order).
    Returns (order, eps, groups, shape): the positions sorted by shell (highest first, stable), the sign, the
    groups [(shell, [positions])] from the top, and the tree shape (h_top (.. (h_low)))."""
    order = sorted(range(len(shells)), key=lambda p: -shells[p])
    eps = S.perm_sign([-shells[p] for p in range(len(shells))])
    groups = []
    for p in order:
        if groups and groups[-1][0] == shells[p]:
            groups[-1][1].append(p)
        else:
            groups.append((shells[p], [p]))
    def gshape(ps):
        ks = "".join(kinds[p] for p in ps)
        if len(ps) == 1:
            return ps[0]
        if len(ps) == 2:
            return (ps[0], ps[1])
        if ks == "cca":
            return ((ps[0], ps[1]), ps[2])
        if ks == "caa":
            return (ps[0], (ps[1], ps[2]))
        assert ks == "ccaa", ks
        return ((ps[0], ps[1]), (ps[2], ps[3]))
    shape = gshape(groups[-1][1])
    for s, ps in reversed(groups[:-1]):
        shape = (gshape(ps), shape)
    return order, eps, groups, shape


def expand(sp, ops, shells, kinds, src_g, src_s):
    """[(coef, tree_g, tree_s)] with (product coupled by src) = sum coef * (sorted product coupled by tree)."""
    order, eps, groups, shape = chain_shape(shells, kinds)
    lg, ls = [o.kap for o in ops], [o.k2 for o in ops]
    out = []
    norm_g = sum(S.tree_overlap(sp.G, t, src_g, lg) ** 2
                 for t in S.tree_labelings(sp.G, shape, lg, root=S.tree_label(src_g, lg)))
    norm_s = sum(S.tree_overlap(S.SPIN, t, src_s, ls) ** 2
                 for t in S.tree_labelings(S.SPIN, shape, ls, root=S.tree_label(src_s, ls)))
    check(abs(norm_g - 1) < 1e-10 and abs(norm_s - 1) < 1e-10, f"the squares of the overlaps add up to 1: {norm_g} {norm_s}")
    for tg in S.tree_labelings(sp.G, shape, lg, root=S.tree_label(src_g, lg)):
        cgv = S.tree_overlap(sp.G, tg, src_g, lg)
        if abs(cgv) < 1e-12:
            continue
        for ts in S.tree_labelings(S.SPIN, shape, ls, root=S.tree_label(src_s, ls)):
            csv = S.tree_overlap(S.SPIN, ts, src_s, ls)
            if abs(csv) > 1e-12:
                out.append((eps * cgv * csv, tg, ts))
    return order, groups, out


def part_B(group, gammas, full):
    sp = S.Space(S.load_group(group), gammas)
    vecs = S.all_dets(sp, 1) + S.all_dets(sp, 2)
    worst, ncase, nterm = 0.0, 0, 0
    patterns = set()
    for a, b, c, d in itertools.product(range(sp.N), repeat=4):
        common = [k for k in sp.G.products(sp.gam[a], sp.gam[b]) if k in sp.G.products(sp.gam[c], sp.gam[d])]
        pat = tuple(sorted(set((a, c, d, b)), reverse=True).index(x) for x in (a, c, d, b))
        if not full and pat in patterns and (a + 2 * b + 3 * c + 5 * d) % 7:
            continue
        for kap in common:
            ops, sg, ss = Z_op(sp, a, b, c, d, kap)
            Z = S.tree_operator(sp, sg, ss, ops)
            order, groups, terms = expand(sp, ops, [a, c, d, b], "ccaa", sg, ss)
            acc = S.Op()
            for coef, tg, ts in terms:
                D = S.tree_operator(sp, tg, ts, ops, order=order)
                acc = acc + D.comps[(0, 0)] * coef
            w = 0.0
            for v in vecs:
                x, y = Z.comps[(0, 0)].apply(v), acc.apply(v)
                w = max(w, max((abs(x.get(k, 0.0) - y.get(k, 0.0)) for k in set(x) | set(y)), default=0.0))
            worst = max(worst, w)
            check(w < 1e-9, f"chain expansion {group} {gammas} {(a, b, c, d, kap)}: {w}")
            ncase += 1
            nterm += len(terms)
            patterns.add(pat)
    print(f"  B {group} {'.'.join(gammas)}: {ncase} products Z^k(a,c,d,b), {len(patterns)} patterns of shells, "
          f"{nterm} chains, largest difference {worst:.1e}")
    return patterns


def part_B_table():
    """tables/lf/chain_patterns.json (the cases with their spin recoupling numbers) in the group C1."""
    t = json.load(open(os.path.join(ROOT, "tables", "lf", "chain_patterns.json"), encoding="utf-8"))
    sp = S.Space(S.load_group("C1"), ["A"] * 4)
    vecs = S.all_dets(sp, 1) + S.all_dets(sp, 2)

    def totree(x, lab):
        return x if isinstance(x, int) else (totree(x[0], lab), totree(x[1], lab), lab(x[2]))
    worst, used = 0.0, set()
    for name, nops in (("two_electron", 4), ("one_electron", 2)):
        cases = {tuple(c["pattern"]): c for c in t[name]}
        for sh in itertools.product(range(4), repeat=nops):
            ranks = tuple(sorted(set(sh)).index(x) for x in sh)
            c = cases[ranks]
            used.add((name, ranks))
            if nops == 4:
                a, b, cc, d = sh
                ops, sg, ss = Z_op(sp, a, b, cc, d, "A")
                shells = [a, cc, d, b]
            else:
                a, d = sh
                ops, sg, ss = [S.create_op(sp, a), S.ann_op(sp, d)], (0, 1, "A"), (0, 1, 0)
                shells = [a, d]
            order, eps, groups, shape = chain_shape(shells, "ccaa" if nops == 4 else "ca")
            check(order == c["order"] and eps == c["eps"], f"chain_patterns.json: order and sign {ranks}")
            check(abs(sum(e["value"] ** 2 for e in c["spin"]) - 1) < 1e-10, f"chain_patterns.json: sum of squares {ranks}")
            Z = S.tree_operator(sp, sg, ss, ops)
            acc = S.Op()
            for e in c["spin"]:
                D = S.tree_operator(sp, totree(e["tree"], lambda k: "A"), totree(e["tree"], lambda k: k), ops,
                                    order=c["order"])
                acc = acc + D.comps[(0, 0)] * (c["eps"] * e["value"])
            for v in vecs:
                x, y = Z.comps[(0, 0)].apply(v), acc.apply(v)
                worst = max(worst, max((abs(x.get(k, 0.0) - y.get(k, 0.0)) for k in set(x) | set(y)), default=0.0))
    check(worst < 1e-9, f"chain_patterns.json against determinants: {worst}")
    check(len(used) == 78, "chain_patterns.json: all cases used")
    print(f"  B tables/lf/chain_patterns.json: {len(used)} cases in C1, largest difference {worst:.1e}")


# ---------------------------------------------------------------- CSFs and matrix elements
_tables = {}


def without_parity(x):
    """(label of G, parity) of a label of G x C_i (the inverse of lftab.parity_label)."""
    for par in "gu":
        i = x.rfind(par)
        if i > 0 and L.parity_label(x[:i] + x[i + 1:], par) == x:
            return x[:i] + x[i + 1:], par
    raise ValueError(x)


def shell_table(group, gamma):
    key = (group, gamma)
    if key not in _tables:
        base = group
        t = S.load_group(group)
        g2 = gamma
        par = None
        if t["group"].get("parity_product_of"):       # G x C_i: the shell of G, the parities written to the labels
            base = t["group"]["parity_product_of"]
            g2, par = without_parity(gamma)

        def lab(x, m):                                # the label x of something made of m operators of the shell
            return x if par is None else L.parity_label(x, "u" if par == "u" and m % 2 else "g")
        p = os.path.join(ROOT, "tables", "lf", f"shellops_{base}_{GO.fname(g2)}.json")
        t = json.load(open(p, encoding="utf-8"))
        el = {}
        for e in t["elements"]:
            o = t["ops"][e["o"]]
            bra, ket = (tuple(x[:3]) + (lab(x[3], x[0]),) + tuple(x[4:]) for x in (e["bra"], e["ket"]))
            inner = tuple((lab(k, 2), k2) for k, k2 in o["inner"])
            el[(o["op"], inner, lab(o["kappa"], 0 if o["op"] == "I" else len(o["op"])), o["2k"], bra, ket)] = e["value"]
        _tables[key] = el
    return _tables[key]


def csfs(sp, nel, Gam, S2):
    """All CSFs: lists [(shell state Mult, Gamma_k, 2S_k)] for k = 1..N with the last coupling (Gam, S2);
    each with its multiplet built on the determinants."""
    sts = [S.shell_states(sp, s) for s in range(sp.N)]
    out = []

    def rec(k, chain, mult, n):
        if k == sp.N:
            if n == nel and mult.Gam == Gam and mult.S2 == S2:
                out.append((chain, mult))
            return
        for m, lst in sorted(sts[k].items()):
            if n + m > nel:
                continue
            for st in lst:
                if k == 0:
                    rec(1, [(st, st.Gam, st.S2)], st, m)
                    continue
                for g in sp.G.products(st.Gam, mult.Gam):
                    for s2 in S.SPIN.products(st.S2, mult.S2):
                        rec(k + 1, chain + [(st, g, s2)], S.couple(sp, st, mult, g, s2), n + m)
    rec(0, [], None, 0)
    return out


def chain_ops(sp, ops, kinds, shells, groups, tg, ts):
    """Per shell (from the lowest): (table key of h_k, (kappa, 2k) of h_k, (theta_k), parity) from the trees."""
    lg, ls = [o.kap for o in ops], [o.k2 for o in ops]
    A1 = sp.G.unit
    per = {}
    node_g, node_s = tg, ts
    for idx, (s, ps) in enumerate(groups):
        last = idx == len(groups) - 1
        hg, hs = (node_g, node_s) if last else (node_g[0], node_s[0])
        theta = (S.tree_label(node_g, lg), S.tree_label(node_s, ls))
        ks = "".join(kinds[p] for p in ps).upper()
        if len(ps) == 1:
            inner = ()
        elif len(ps) == 2:
            inner = ()
        elif ks == "CCA":
            inner = ((hg[0][2], hs[0][2]),)
        elif ks == "CAA":
            inner = ((hg[1][2], hs[1][2]),)
        else:
            inner = ((hg[0][2], hs[0][2]), (hg[1][2], hs[1][2]))
        rank = (S.tree_label(hg, lg), S.tree_label(hs, ls))
        per[s] = (ks, inner, rank, theta, len(ps) % 2)
        if not last:
            node_g, node_s = node_g[1], node_s[1]
    return per


def chain_reduced(sp, group, per, bra, ket):
    """The reduced element of the chain between two CSFs as the product of the step factors."""
    A1 = sp.G.unit
    R = 1.0
    th_prev, par_prev = (A1, 0), 0
    Psi_prev = Phi_prev = (A1, 0)
    for k in range(sp.N):
        g, f = bra[k][0], ket[k][0]
        Psi, Phi = (bra[k][1], bra[k][2]), (ket[k][1], ket[k][2])
        if k in per:
            name, inner, rank, theta, par = per[k]
        else:
            name, inner, rank, theta, par = "I", (), (A1, 0), th_prev, 0
        r = shell_table(group, sp.gam[k]).get((name, inner, rank[0], rank[1], g.label, f.label), 0.0)
        if r == 0.0:
            return 0.0
        nsp = S.nine_entry(sp.G, rank[0], th_prev[0], f.Gam, Phi_prev[0], Psi[0], theta[0], Phi[0], g.Gam, Psi_prev[0])
        if nsp == 0.0:
            return 0.0
        nss = S.nine_entry(S.SPIN, rank[1], th_prev[1], f.S2, Phi_prev[1], Psi[1], theta[1], Phi[1], g.S2, Psi_prev[1])
        sign = -1 if (par_prev * f.n) % 2 else 1
        R *= sign * nsp * nss * r
        if R == 0.0:
            return 0.0
        th_prev, par_prev = theta, (par_prev + par) % 2
        Psi_prev, Phi_prev = Psi, Phi
    return R


def hamiltonian_terms(sp, hred, X):
    """H as [(coefficient, per-shell chain data)]."""
    A1 = sp.G.unit
    out = []
    for (a, d), v in hred.items():
        ops = [S.create_op(sp, a), S.ann_op(sp, d)]
        order, groups, terms = expand(sp, ops, [a, d], "ca", (0, 1, A1), (0, 1, 0))
        for coef, tg, ts in terms:
            out.append((-math.sqrt(2 * sp.d[a]) * v * coef, chain_ops(sp, ops, "ca", [a, d], groups, tg, ts)))
    for (a, b, c, d, kap), x in X.items():
        if abs(x) < 1e-14:
            continue
        ops, sg, ss = Z_op(sp, a, b, c, d, kap)
        order, groups, terms = expand(sp, ops, [a, c, d, b], "ccaa", sg, ss)
        for coef, tg, ts in terms:
            out.append((math.sqrt(sp.G.dim(kap)) * x * coef,
                        chain_ops(sp, ops, "ccaa", [a, c, d, b], groups, tg, ts)))
    return out


def part_C(group, sp, h, g, pos, hred, X, sectors):
    Hd = direct_H(sp, h, g, pos)
    terms = hamiltonian_terms(sp, hred, X)
    worst, npair, nnz = 0.0, 0, 0
    for nel, Gam, S2 in sectors:
        cs = csfs(sp, nel, Gam, S2)
        # orthonormal, and as many as the determinants allow
        for i, (_, m1) in enumerate(cs):
            for j, (_, m2) in enumerate(cs):
                ov = S.dot(m1.comps[(0, S2)], m2.comps[(0, S2)])
                check(abs(ov - (1.0 if i == j else 0.0)) < 1e-9, f"CSFs orthonormal {group} {(nel, Gam, S2)}")
        for i, (bra, mb) in enumerate(cs):
            for j, (ket, mk) in enumerate(cs):
                direct = S.dot(mb.comps[(0, S2)], Hd.apply(mk.comps[(0, S2)]))
                val = sum(coef * chain_reduced(sp, group, per, bra, ket) for coef, per in terms)
                worst = max(worst, abs(val - direct))
                check(abs(val - direct) < 1e-8, f"<Psi|H|Phi> {group} {(nel, Gam, S2)} {i} {j}: {val} {direct}")
                npair += 1
                nnz += abs(direct) > 1e-9
    print(f"  C {group} {'.'.join(sp.gam)}: {len(terms)} chains in H, {npair} pairs of CSFs ({nnz} nonzero), "
          f"largest difference {worst:.1e}")


def part_D(rng):
    """D_inf_h: part C, and the comparison with C_inf_v."""
    gammas = ["Sigmag+", "Piu", "Sigmau+", "Pig"]
    sp, h, g, pos, hred, X = part_A("Dinfh", gammas, rng)
    par = [without_parity(x)[1] for x in gammas]
    check(all(par[a] == par[d] for a, d in hred), "h(a, d) between different parities")
    check(all((par[a] == par[b]) == (par[c] == par[d]) == (without_parity(k)[1] == "g")
              for a, b, c, d, k in X), "the parity of kappa is pa pb = pc pd")
    sp0 = S.Space(S.load_group("Cinfv"), [without_parity(x)[0] for x in gammas])
    h0, X0 = dict(hred), {(a, b, c, d, without_parity(k)[0]): v for (a, b, c, d, k), v in X.items()}
    t1, t0 = hamiltonian_terms(sp, hred, X), hamiltonian_terms(sp0, h0, X0)
    check(len(t1) == len(t0), "as many chains in D_inf_h as in C_inf_v")
    secs = [(3, "Piu", 1), (3, "Pig", 1), (4, "Sigmag+", 0), (4, "Sigmau-", 2), (4, "Deltag", 0)]
    part_C("Dinfh", sp, h, g, pos, hred, X, secs)

    def strip(chain):
        return [(tuple(st.label[:3]) + (without_parity(st.label[3])[0],) + tuple(st.label[4:]), without_parity(G)[0], s2)
                for st, G, s2 in chain]

    def parity(chain):
        return "u" if sum(st.n for (st, _, _), p in zip(chain, par) if p == "u") % 2 else "g"
    npair, worst = 0, 0.0
    for nel, Gam, S2 in ((3, "Pi", 1), (4, "Sigma-", 2)):
        cs0 = [c for c, _ in csfs(sp0, nel, Gam, S2)]
        cs = {p: [c for c, _ in csfs(sp, nel, L.parity_label(Gam, p), S2)] for p in "gu"}
        for p in "gu":
            check(all(parity(c) == p for c in cs[p]), "the parity of a CSF is the product of p^n")
        key0 = [[(tuple(st.label), G, s2) for st, G, s2 in c] for c in cs0]
        where = {p: [key0.index(strip(c)) for c in cs[p]] for p in "gu"}
        check(sorted(where["g"] + where["u"]) == list(range(len(cs0))), "the CSFs of C_inf_v = those of g and of u")
        for p, q in itertools.product("gu", repeat=2):
            for i, b in zip(where[p], cs[p]):
                for j, k in zip(where[q], cs[q]):
                    v0 = sum(c * chain_reduced(sp0, "Cinfv", per, cs0[i], cs0[j]) for c, per in t0)
                    v1 = sum(c * chain_reduced(sp, "Dinfh", per, b, k) for c, per in t1) if p == q else 0.0
                    worst = max(worst, abs(v0 - v1))
                    check(abs(v0 - v1) < 1e-10, f"D_inf_h against C_inf_v {Gam} {p} {q} {v0} {v1}")
                    npair += 1
    print(f"  D Dinfh {'.'.join(gammas)}: {npair} pairs of CSFs against C_inf_v with the same integrals, "
          f"largest difference {worst:.1e}")


def count_states(sp, nel):
    """The number of multiplets (Gamma, 2S) among the determinants of nel electrons, by characters."""
    import math as _m
    t = sp.t
    nG = len(t["group"]["elements"])
    rho = [t["_irrep"][x]["matrices"] for x in sp.gam]
    out = {}
    # character of the orbital space on each element; the determinant space with M_S fixed by counting up/down
    orbs = orbitals(sp)
    n = len(orbs)
    for nu in range(nel + 1):
        nd = nel - nu
        if nu > n or nd > n:
            continue
        chi = []
        for e in range(nG):
            R = [[0.0] * n for _ in range(n)]
            o = 0
            for s in range(sp.N):
                for i in range(sp.d[s]):
                    for j in range(sp.d[s]):
                        R[o + i][o + j] = complex(rho[s][e][i][j]).real
                o += sp.d[s]

            def wedge_char(k):
                return sum(S.GS.det([[R[i][j] for j in c] for i in c]) for c in itertools.combinations(range(n), k))
            chi.append(wedge_char(nu) * wedge_char(nd))
        for r in t["irreps"]:
            m = sum(c * complex(sum(M[i][i] for i in range(r["dim"]))).real for c, M in zip(chi, r["matrices"])) / nG
            out[(r["label"], nu - nd)] = round(m)
    # multiplets of spin S: (states with M = S) - (states with M = S + 1)
    res = {}
    for (lab, m2), c in out.items():
        if m2 >= 0:
            res[(lab, m2)] = c - out.get((lab, m2 + 2), 0)
    return res


def main(argv):
    full = "--full" in argv
    rng = random.Random(20261211)
    print("== the Hamiltonian in shell tensor operators, chains and CSF matrix elements against determinants")
    A = {}
    for group, gammas in (("C1", ["A", "A", "A"]), ("Cinfv", ["Sigma+", "Pi", "Sigma+", "Pi"]),
                          ("Cinfv", ["Pi", "Delta", "Sigma-"]), ("C3v", ["E", "A1", "E"]), ("O", ["T2", "E"])):
        A[(group, tuple(gammas))] = part_A(group, gammas, rng)
    pats = set()
    pats |= part_B("C1", ["A", "A", "A", "A"], True)
    pats |= part_B("Cinfv", ["Pi", "Pi", "Pi", "Pi"], full)
    part_B("Cinfv", ["Sigma+", "Pi", "Delta", "Pi"], full)
    part_B("C3v", ["E", "A1", "E", "E"], full)
    part_B_table()
    check(len(pats) == 75, f"all 75 ordered patterns of four operators over shells: {len(pats)}")
    print(f"  B: {len(pats)} of the 75 patterns (ordered partitions of the four operators) covered")
    # C
    sp, h, g, pos, hred, X = A[("C1", ("A", "A", "A"))]
    part_C("C1", sp, h, g, pos, hred, X, [(3, "A", 1), (3, "A", 3), (2, "A", 0), (4, "A", 0), (4, "A", 2)])
    sp, h, g, pos, hred, X = A[("Cinfv", ("Sigma+", "Pi", "Sigma+", "Pi"))]
    secs = [(3, "Pi", 1), (4, "Sigma+", 0), (4, "Sigma-", 2), (4, "Delta", 0)]
    if full:
        secs += [(5, "Pi", 1), (4, "Sigma-", 0), (6, "Sigma+", 0), (5, "Phi", 1)]
    cnt = count_states(sp, 4)
    for nel, Gam, S2 in secs:
        if nel == 4:
            check(len(csfs(sp, nel, Gam, S2)) == cnt[(Gam, S2)], f"number of CSFs {(nel, Gam, S2)}")
    part_C("Cinfv", sp, h, g, pos, hred, X, secs)
    sp, h, g, pos, hred, X = A[("C3v", ("E", "A1", "E"))]
    part_C("C3v", sp, h, g, pos, hred, X, [(3, "E", 1), (4, "A1", 0), (4, "A2", 2)] + ([(5, "E", 1)] if full else []))
    sp, h, g, pos, hred, X = A[("O", ("T2", "E"))]
    part_C("O", sp, h, g, pos, hred, X, [(3, "T1", 1), (2, "A1", 0)] + ([(4, "T2", 2), (5, "E", 1)] if full else []))
    part_D(rng)
    print(f"FAILURES {FAIL}")
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
