"""The 6-Gamma is the matrix of the associator (`CatSixJ`: `sixj_eq_assoc`, `sixj_tree`, `sixj_gauge`,
`T4_eq`, `pentagon_edge`).

Objects are SU(2) corepresentations with no antiunitary elements (anti = false, so D = C), built as nested tensor
products of spins 1/2, 1, 3/2; a basis vector of a nested product is a nested tuple of m-values, so the associator
alpha_(a,b,c) is the relabelling ((k1, k2), k3) -> (k1, (k2, k3)). A convention (a `Decomp`) is a list of channels
(J, label, b, a) with b_r : V_J -> W (a vector for each M) and a_r : W -> V_J (a covector for each M), a_r b_s = delta.
Trees are built from Condon-Shortley Clebsch-Gordan coefficients (Racah's formula). The 6-Gamma entry is computed as
the composite of morphisms b_t ; alpha ; a_r of `sixj_eq_assoc` (for trees: b_s ; (b_r |> c) ; alpha ; (a <| a'_r') ;
a'_s', `sixj_tree`), checked to be a scalar on V_J (Schur; zero between different J), and compared with
  <(j1 j2)j12, j3; J | j1, (j2 j3)j23; J> = (-1)^((j1+j2+j3+J)/2) sqrt((j12+1)(j23+1)) {j1 j2 j12; j3 J j23}
(doubled spins), where {..} is `RacahGeneral.sixj` = `racah6 * sqrt(tri tri tri tri)` (`SixJClosed`, `Whipple`).
Then: random invertible gauges (entries in D = C) on both sides give the 6-Gamma of `sixj_gauge`; for four spins the
two composites of associators from (((12)3)4) to (1(2(34))) agree on basis labels (`T4_eq`) and the five edge
matrices, each a composite through an associator (T5 -> T4 through alpha_(1,2,34), `pentagon_edge`), are the closed
6j forms and satisfy the pentagon.
Controls: (1) the associator ignored, i.e. the label of (a b) matched with the label of (b c) by value, disagrees
with the closed form and breaks the pentagon; (2) for b = c, the braiding of b and c in place of alpha is still a
morphism (entries scalar) but disagrees with the closed form; (3) leaving out one gauge factor breaks `sixj_gauge`.
Standard library only.
"""
import random
import sys
from fractions import Fraction as Q
from math import factorial as f, sqrt

random.seed(3)
TOL = 1e-9
SPINS = (1, 2, 3)  # doubled: 1/2, 1, 3/2


def prod(xs):
    p = 1
    for x in xs:
        p *= x
    return p


def cg(j1, m1, j2, m2, J, M):
    """<j1 m1 j2 m2 | J M>, doubled, Racah's formula (Condon-Shortley)."""
    if m1 + m2 != M or (j1 + j2 + J) % 2 or not abs(j1 - j2) <= J <= j1 + j2 or abs(m1) > j1 or abs(m2) > j2:
        return 0.0
    a, b, c = (j1 + j2 - J) // 2, (j1 - j2 + J) // 2, (-j1 + j2 + J) // 2
    pre = Q((J + 1) * f(a) * f(b) * f(c), f((j1 + j2 + J) // 2 + 1)) * prod(
        f(x) for x in ((j1 + m1) // 2, (j1 - m1) // 2, (j2 + m2) // 2, (j2 - m2) // 2, (J + M) // 2, (J - M) // 2))
    s = Q(0)
    for k in range(a + 1):
        d = [k, a - k, (j1 - m1) // 2 - k, (j2 + m2) // 2 - k, (J - j2 + m1) // 2 + k, (J - j1 - m2) // 2 + k]
        if min(d) >= 0:
            s += Q((-1) ** k, prod(f(x) for x in d))
    return float(s) * sqrt(pre)


def tri(a, b, c):  # RacahGeneral.tri
    return Q(f((a + b - c) // 2) * f((a + c - b) // 2) * f((b + c - a) // 2), f((a + b + c) // 2 + 1))


def racah6(a, b, c, d, e, g):  # Whipple.racah6
    s = Q(0)
    for t in range((c + a + g + d) // 2 + 1):
        lo = [(a + b + c) // 2, (a + e + g) // 2, (d + b + g) // 2, (d + e + c) // 2]
        hi = [(a + b + d + e) // 2, (b + c + e + g) // 2, (c + a + g + d) // 2]
        if max(lo) <= t <= min(hi[:2]):
            s += Q((-1) ** t * f(t + 1), prod(f(t - x) for x in lo) * prod(f(x - t) for x in hi))
    return s


def sixj(a, b, c, d, e, g):  # RacahGeneral.sixj
    return float(racah6(a, b, c, d, e, g)) * sqrt(float(tri(a, b, c) * tri(a, e, g) * tri(d, b, g) * tri(d, e, c)))


def tr(a, b, c):
    return (a + b + c) % 2 == 0 and abs(a - b) <= c <= a + b


def recoup(j1, j2, j3, j12, j23, J):
    if not (tr(j1, j2, j12) and tr(j12, j3, J) and tr(j2, j3, j23) and tr(j1, j23, J)):
        return 0.0
    return (-1) ** ((j1 + j2 + j3 + J) // 2) * sqrt((j12 + 1) * (j23 + 1)) * sixj(j1, j2, j12, j3, J, j23)


def ms(j):
    return range(-j, j + 1, 2)


def decomp(shape):
    """The tree convention of a nested shape: list of [J, label, b, a]; label = (l1, l2, J) or () at a leaf."""
    if isinstance(shape, int):
        return [[shape, (), {m: {m: 1.0} for m in ms(shape)}, {m: {m: 1.0} for m in ms(shape)}]]
    out = []
    for J1, l1, b1, _ in decomp(shape[0]):
        for J2, l2, b2, _ in decomp(shape[1]):
            for J in range(abs(J1 - J2), J1 + J2 + 1, 2):
                b = {}
                for M in ms(J):
                    v = {}
                    for m1 in ms(J1):
                        c = cg(J1, m1, J2, M - m1, J, M)
                        if abs(c) > 1e-15:
                            for k1, x1 in b1[m1].items():
                                for k2, x2 in b2[M - m1].items():
                                    v[(k1, k2)] = v.get((k1, k2), 0) + c * x1 * x2
                    b[M] = v
                out.append([J, (l1, l2, J), b, b])  # real CG: a = b^T
    return out


def inter(l):  # the intermediate spins of a label, in postorder
    return inter(l[0]) + inter(l[1]) + [l[2]] if l else []


def chan(P, J):
    return [c for c in P if c[0] == J]


def fmat(P, Qc, keymap, J):
    """Entries (r, t) of b_t ; keymap ; a_r on V_J; checks Schur (scalar, and zero towards other J')."""
    bad, mat = 0, None
    for M in ms(J):
        rows = []
        for Jr, _, _, ar in Qc:
            row = []
            for Jt, _, bt, _ in chan(P, J):
                w = {keymap(k): x for k, x in bt[M].items()}
                row.append(sum(ar[M].get(k, 0) * x for k, x in w.items()) if abs(M) <= Jr else 0)
            if Jr == J:
                rows.append(row)
            else:
                bad += any(abs(x) > TOL for x in row)
        if mat is None:
            mat = rows
        else:
            bad += any(abs(x - y) > TOL for r, q in zip(rows, mat) for x, y in zip(r, q))
    return mat, bad


def mmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def mdist(A, B):
    return max([abs(x - y) for r, q in zip(A, B) for x, y in zip(r, q)] + [0])


def minv(A):
    n = len(A)
    M = [list(r) + [complex(i == j) for j in range(n)] for i, r in enumerate(A)]
    for c in range(n):
        p = max(range(c, n), key=lambda t: abs(M[t][c]))
        M[c], M[p] = M[p], M[c]
        M[c] = [x / M[c][c] for x in M[c]]
        for t in range(n):
            if t != c:
                M[t] = [x - M[t][c] * y for x, y in zip(M[t], M[c])]
    return [r[n:] for r in M]


def gauged(P):
    """A random other convention: b'_t' = sum_t g_(t t') b_t, a'_r' = sum_r (g^-1)_(r' r) a_r, per J."""
    out, gs = [], {}
    for J in sorted({c[0] for c in P}):
        cs = chan(P, J)
        n = len(cs)
        g = [[complex(random.gauss(0, 1), random.gauss(0, 1)) + 2 * (i == j) for j in range(n)] for i in range(n)]
        h = minv(g)
        gs[J] = g
        for j in range(n):
            b = {M: {} for M in ms(J)}
            a = {M: {} for M in ms(J)}
            for i in range(n):
                for M in ms(J):
                    for k, x in cs[i][2][M].items():
                        b[M][k] = b[M].get(k, 0) + g[i][j] * x
                    for k, x in cs[i][3][M].items():
                        a[M][k] = a[M].get(k, 0) + h[j][i] * x
            out.append([J, ('gauge', j), b, a])
    return out, gs


def ident(k):
    return k


def alpha(k):
    return (k[0][0], (k[0][1], k[1]))


fail, cases, ctrl_close, ctrl_braid, ctrl_gauge, braid_tried = 0, 0, 0, 0, 0, 0
for a in SPINS:  # three spins: sixj_eq_assoc, sixj_tree, sixj_gauge
    for b in SPINS:
        for c in SPINS:
            L, R = decomp(((a, b), c)), decomp((a, (b, c)))
            L2, _ = gauged(L)
            R2, _ = gauged(R)
            for J in sorted({ch[0] for ch in L}):
                F, bad = fmat(L, R, alpha, J)
                exp = [[recoup(a, b, c, inter(t[1])[0], inter(r[1])[0], J) for t in chan(L, J)] for r in chan(R, J)]
                fail += bad + (mdist(F, exp) > TOL)
                naive = [[float(inter(t[1])[0] == inter(r[1])[0]) for t in chan(L, J)] for r in chan(R, J)]
                ctrl_close += mdist(naive, exp) > TOL
                if b == c:
                    Fb, badb = fmat(L, R, lambda k: (k[0][0], (k[1], k[0][1])), J)
                    braid_tried += 1
                    fail += badb
                    ctrl_braid += mdist(Fb, exp) > TOL
                F2, bad2 = fmat(L2, R2, alpha, J)
                GR, badR = fmat(R, R2, ident, J)  # gaugeMat M M'
                GL, badL = fmat(L2, L, ident, J)  # gaugeMat L' L
                fail += bad2 + badR + badL + (mdist(F2, mmul(GR, mmul(F, GL))) > 1e-8)
                ctrl_gauge += mdist(F2, mmul(F, GL)) > 1e-8
                cases += 1
print('three spins: channels', cases, ', failures', fail)
print('controls: associator ignored disagrees in', ctrl_close, '; braiding for b = c disagrees in', ctrl_braid,
      'of', braid_tried, '; one gauge factor left out breaks', ctrl_gauge, 'of', cases)
if ctrl_close == 0 or ctrl_braid == 0 or ctrl_gauge == 0:
    print('a control did not fail')
    fail += 1

E12 = lambda k: ((k[0][0][0], (k[0][0][1], k[0][1])), k[1])  # alpha_(1,2,3) |> 4
E23 = lambda k: (k[0][0], (k[0][1], k[1]))                    # alpha_(1,23,4)
E34 = lambda k: (k[0], (k[1][0][0], (k[1][0][1], k[1][1])))   # 1 <| alpha_(2,3,4)
E15 = lambda k: ((k[0][0][0], k[0][0][1]), (k[0][1], k[1]))   # alpha_(12,3,4)
E54 = lambda k: (k[0][0], (k[0][1], k[1]))                    # alpha_(1,2,34)
QUADS = [(1, 1, 1, 1), (1, 2, 1, 2), (2, 2, 2, 2), (1, 2, 3, 2), (3, 1, 1, 3), (3, 3, 1, 1), (2, 3, 3, 2), (3, 3, 3, 3)]
pfail, pn, pctrl = 0, 0, 0
for s1, s2, s3, s4 in QUADS:
    T = [decomp(sh) for sh in ((((s1, s2), s3), s4), ((s1, (s2, s3)), s4), (s1, ((s2, s3), s4)),
                               (s1, (s2, (s3, s4))), ((s1, s2), (s3, s4)))]
    keys = [k for ch in T[0] for M in ms(ch[0]) for k in ch[2][M]]
    pfail += any(E34(E23(E12(k))) != E54(E15(k)) for k in keys)  # T4_eq: the two paths relabel alike
    for J in sorted({ch[0] for ch in T[0]}):
        F = {}
        for name, (i, j, km) in {'12': (0, 1, E12), '23': (1, 2, E23), '34': (2, 3, E34),
                                 '15': (0, 4, E15), '54': (4, 3, E54)}.items():
            F[name], bad = fmat(T[i], T[j], km, J)
            pfail += bad
        I = {k: [inter(c[1]) for c in chan(T[k], J)] for k in range(5)}
        d = lambda x, y: float(x == y)
        exp = {'12': [[d(t[1], r[1]) * recoup(s1, s2, s3, t[0], r[0], t[1]) for t in I[0]] for r in I[1]],
               '23': [[d(t[0], r[0]) * recoup(s1, t[0], s4, t[1], r[1], J) for t in I[1]] for r in I[2]],
               '34': [[d(t[1], r[1]) * recoup(s2, s3, s4, t[0], r[0], t[1]) for t in I[2]] for r in I[3]],
               '15': [[d(t[0], r[0]) * recoup(t[0], s3, s4, t[1], r[1], J) for t in I[0]] for r in I[4]],
               '54': [[d(t[1], r[0]) * recoup(s1, s2, t[1], t[0], r[1], J) for t in I[4]] for r in I[3]]}
        pfail += sum(mdist(F[k], exp[k]) > TOL for k in F)
        lhs = mmul(F['34'], mmul(F['23'], F['12']))
        pfail += mdist(lhs, mmul(F['54'], F['15'])) > 1e-8
        naive = [[d(t[0], r[0]) for t in I[0]] for r in I[1]]  # control: T1 -> T2 with labels matched by value
        pctrl += mdist(mmul(F['34'], mmul(F['23'], naive)), mmul(F['54'], F['15'])) > 1e-8
        pn += 1
print('four spins: total spins', pn, ', failures', pfail, '; control (associator ignored on T1 -> T2) breaks',
      pctrl, 'pentagons')
if pctrl == 0:
    print('the control did not fail')
    fail += 1
fail += pfail
print('FAIL' if fail else 'all agree')
sys.exit(1 if fail else 0)
