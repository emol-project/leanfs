"""Stage 243 (step C4c-8): Sym^3 V7 = 7 + 77 under G2 (Racah's (300) -> (10) + (30)).

Self-contained (standard library only). Symmetric 3-tensors T (84 sorted coordinates i <= j <= k) with the
action of G2Phi.actQ. With L+, L-, Lz, Y_k of G2Dec and B of G2Phi:

* the B-trace tr(T)_k = sum_ij B_ij T_ijk is g2-equivariant (X . B = 0), and P(w)_ijk = B_ij w_k + B_jk w_i +
  B_ki w_j has tr P(w) = 9 w, so Sym^3 = P(V7) + ker tr (direct);
* so(3) content: Sym^3 = l 9, 7, 6, 5, 4, 3, 3, 1, and ker tr (dimension 77) = l 9, 7, 6, 5, 4, 3, 1, each once;
* the strings v_0..v_76 of ker tr (tops: the kernel of L- and tr on the weight space, one-dimensional; then L+,
  made primitive), with L- v_k = a_k v_(k-1) and L+ v_(k-1) = b_k v_k inside a string, Lz v_k = m_k v_k, so
  H = L+ . L- . + Lz . Lz . has the eigenvalues a_k b_k + m_k^2 = l(l + 1) - m, all 77 distinct;
* the tops are joined to lower strings by some Y_j in both directions (expansions in the basis v).

Controls: so(3) alone does not join the strings; the trace-free condition is needed for one top per weight
(at weight 3 the kernel of L- is two-dimensional).

With --lean <file>, writes the data of LeanFS/G2Sym3.lean.
"""
import sys
import itertools
import math
from fractions import Fraction as F

N = 7
R7 = range(N)
Lp = [[0] * N for _ in R7]
for a, c in enumerate([6, 10, 12, 12, 10, 6]):
    Lp[a][a + 1] = c
Lm = [[1 if i == j + 1 else 0 for j in R7] for i in R7]
Lz = [[(3 - i) if i == j else 0 for j in R7] for i in R7]
Bf = [[(-1) ** i if j == 6 - i else 0 for j in R7] for i in R7]


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in R7) for j in R7] for i in R7]


def ad(A, B):
    P, Q = mm(A, B), mm(B, A)
    return [[P[i][j] - Q[i][j] for j in R7] for i in R7]


Y = [[[0] * N for _ in R7]]
Y[0][0][5] = 1
Y[0][1][6] = 1
for k in range(10):
    Y.append(ad(Lm, Y[-1]))
BASIS = [Lp, Lm, Lz] + Y

MS = list(itertools.combinations_with_replacement(R7, 3))
NM = len(MS)
IDX = {t: s for s, t in enumerate(MS)}


def idx3(i, j, k):
    return IDX[tuple(sorted((i, j, k)))]


def full(c):
    return {(i, j, k): c[idx3(i, j, k)] for i in R7 for j in R7 for k in R7}


def act_at(X, T, i, j, k):
    return sum(X[l][i] * T[(l, j, k)] + X[l][j] * T[(i, l, k)] + X[l][k] * T[(i, j, l)] for l in R7)


def act_c(X, c):
    T = full(c)
    return [act_at(X, T, *t) for t in MS]


def trc(c):
    T = full(c)
    return [sum(Bf[i][j] * T[(i, j, k)] for i in R7 for j in R7) for k in R7]


def Pw(w):
    return [Bf[i][j] * w[k] + Bf[j][k] * w[i] + Bf[k][i] * w[j] for (i, j, k) in MS]


ok = True


def check(name, cond):
    global ok
    ok = ok and cond
    print('%-66s %s' % (name, 'ok' if cond else 'FAIL'))


def nullspace(rows, n):
    A = [[F(v) for v in r] for r in rows]
    piv = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        A[r] = [v / A[r][c] for v in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        piv.append(c)
        r += 1
    out = []
    for f in [c for c in range(n) if c not in piv]:
        x = [F(0)] * n
        x[f] = F(1)
        for i, c in enumerate(piv):
            x[c] = -A[i][f]
        out.append(x)
    return out


def prim(x):
    d = 1
    for v in x:
        d = d * F(v).denominator // math.gcd(d, F(v).denominator)
    y = [int(F(v) * d) for v in x]
    g = 0
    for v in y:
        g = math.gcd(g, v)
    y = [v // g for v in y]
    s0 = next(v for v in y if v)
    return [-v for v in y] if s0 < 0 else y


E = [[int(s == u) for u in range(NM)] for s in range(NM)]
check('X . B = 0 on the basis of g2', all(
    all(sum(X[l][i] * Bf[l][j] + X[l][j] * Bf[i][l] for l in R7) == 0 for i in R7 for j in R7) for X in BASIS))
check('tr(X . T) = X . tr(T) (basis of g2, T elementary)', all(
    trc(act_c(X, E[s])) == [sum(X[l][k] * trc(E[s])[l] for l in R7) for k in R7] for X in BASIS for s in range(NM)))
check('tr P(w) = 9 w', all(trc(Pw([int(a == b) for b in R7])) == [9 * int(a == b) for b in R7] for a in R7))
WT = [9 - sum(t) for t in MS]

V, TOPS, LV = [], [], []
for l in (9, 7, 6, 5, 4, 3, 1):
    sub = [s for s in range(NM) if WT[s] == l]
    rows = [[act_c(Lm, E[s])[u] for s in sub] for u in range(NM)]
    nl = len(nullspace(rows, len(sub)))
    rows += [[trc(E[s])[k] for s in sub] for k in R7]
    ns = nullspace(rows, len(sub))
    check('weight %d: the top (L- = 0, tr = 0) is one-dimensional (ker L-: %d)' % (l, nl), len(ns) == 1)
    v = [0] * NM
    for i, s in enumerate(sub):
        v[s] = ns[0][i]
    v = prim(v)
    TOPS.append(len(V))
    for k in range(2 * l + 1):
        V.append(v)
        LV.append(l)
        w = act_c(Lp, v)
        v = prim(w) if any(w) else w
    check('the l = %d string ends' % l, not any(v))
check('77 vectors, traceless', len(V) == 77 and all(not any(trc(v)) for v in V))
NV = len(V)
M = [9 - sum(MS[next(s for s in range(NM) if v[s])]) for v in V]
check('Lz v_k = m_k v_k', all(act_c(Lz, v) == [M[k] * x for x in v] for k, v in enumerate(V)))


def ratio(w, v):
    s0 = next(s for s in range(NM) if v[s])
    lam = F(w[s0], v[s0])
    return lam if all(F(w[s]) == lam * v[s] for s in range(NM)) else None


PM = [k if k in TOPS else k - 1 for k in range(NV)]
AM = []
BP = []
for k in range(NV):
    w = act_c(Lm, V[k])
    if k in TOPS:
        AM.append(0 if not any(w) else None)
        BP.append(0)
    else:
        a = ratio(w, V[k - 1])
        AM.append(a)
        BP.append(ratio(act_c(Lp, V[k - 1]), V[k]))
check('L- v_k = a_k v_(k-1) (a = 0 at the tops), L+ v_(k-1) = b_k v_k', all(
    a is not None and a.denominator == 1 for a in AM) and all(b is not None and b.denominator == 1 for b in BP))
check('a_k != 0, b_k != 0 off the tops', all(AM[k] != 0 and BP[k] != 0 for k in range(NV) if k not in TOPS))
HV = [AM[k] * BP[k] + M[k] ** 2 for k in range(NV)]
check('H v_k = (a_k b_k + m_k^2) v_k directly', all(
    [x + M[k] ** 2 * y for x, y in zip(act_c(Lp, act_c(Lm, V[k])), V[k])] == [HV[k] * y for y in V[k]]
    for k in range(NV)))
check('H eigenvalues = l(l + 1) - m, 77 distinct', all(HV[k] == LV[k] * (LV[k] + 1) - M[k] for k in range(NV))
      and len(set(HV)) == NV)


def left_inverse():
    """A 77 x 84 rational matrix K with K v_j = e_j (the v_j are independent)."""
    A = [[F(V[j][s]) for j in range(NV)] + [F(int(s == u)) for u in range(NM)] for s in range(NM)]
    r = 0
    for c in range(NV):
        p = next(i for i in range(r, NM) if A[i][c] != 0)
        A[r], A[p] = A[p], A[r]
        A[r] = [x / A[r][c] for x in A[r]]
        for i in range(NM):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        r += 1
    return [row[NV:] for row in A[:NV]], [row[NV:] for row in A[NV:]]


KL, KZ = left_inverse()


def expand(w):
    """w = sum_j a_j v_j (checked: w lies in the span)."""
    assert all(sum(k[s] * w[s] for s in range(NM)) == 0 for k in KZ)
    return [sum(k[s] * w[s] for s in range(NM) if w[s]) for k in KL]


def intify(a):
    d = 1
    for v in a:
        d = d * v.denominator // math.gcd(d, v.denominator)
    return d, [int(v * d) for v in a]


CROSS = []   # (top, Y index b (3 + j), down target, dd, Ad, up source, du, Au)
for t in TOPS[1:]:
    best = None
    for b in range(3, 14):
        ex = expand(act_c(BASIS[b], V[t]))
        dn = [j for j in range(t) if ex[j] != 0]
        ups = [j for j in range(t) if expand(act_c(BASIS[b], V[j]))[t] != 0]
        if dn and ups:
            best = (b, dn[0], ups[0])
            break
    check('top v_%d (l = %d) joined to lower strings by some Y' % (t, LV[t]), best is not None)
    b, jd, ju = best
    dd, Ad = intify(expand(act_c(BASIS[b], V[t])))
    du, Au = intify(expand(act_c(BASIS[b], V[ju])))
    CROSS.append((t, b, jd, dd, Ad, ju, du, Au))
check('cross edges: dd Y v_top = sum Ad_j v_j, du Y v_src = sum Au_j v_j', all(
    [dd * x for x in act_c(BASIS[b], V[t])] == [sum(Ad[j] * V[j][s] for j in range(NV)) for s in range(NM)]
    and [du * x for x in act_c(BASIS[b], V[ju])] == [sum(Au[j] * V[j][s] for j in range(NV)) for s in range(NM)]
    and Ad[jd] != 0 and Au[t] != 0 for (t, b, jd, dd, Ad, ju, du, Au) in CROSS))
reach, todo = {0}, [0]
while todo:
    k = todo.pop()
    for b in (0, 1, 2):
        a = expand(act_c(BASIS[b], V[k]))
        for j in range(NV):
            if a[j] != 0 and j not in reach:
                reach.add(j)
                todo.append(j)
check('control: so(3) alone reaches only the l = 9 string from v_0', reach == set(range(19)))
print('all checks passed:', ok)
print('tops', TOPS, 'cross', [(t, b - 3, jd, ju) for (t, b, jd, dd, Ad, ju, du, Au) in CROSS])
print('max |entry|', max(abs(x) for v in V for x in v))


def lit(x):
    return str(x) if x >= 0 else '(%d)' % x


def vec(v):
    return '![%s]' % ', '.join(lit(x) for x in v)


if '--lean' in sys.argv:
    out = ['def c3Z : Fin 77 → Fin 84 → ℤ := ![%s]' % ',\n  '.join(vec(v) for v in V)]
    out.append('def ms : Fin 84 → Fin 7 × Fin 7 × Fin 7 := ![%s]' % ', '.join('(%d, %d, %d)' % t for t in MS))
    out.append('def idx3 : Fin 7 → Fin 7 → Fin 7 → Fin 84 := ![%s]' % ',\n  '.join(
        '![%s]' % ', '.join(vec([idx3(i, j, k) for k in R7]) for j in R7) for i in R7))
    out.append('def mz : Fin 77 → ℤ := %s' % vec(M))
    out.append('def pm : Fin 77 → Fin 77 := %s' % vec(PM))
    out.append('def am : Fin 77 → ℤ := %s' % vec([int(a) for a in AM]))
    out.append('def bp : Fin 77 → ℤ := %s' % vec([int(b) for b in BP]))
    out.append('def hv3 : Fin 77 → ℤ := %s' % vec([int(h) for h in HV]))
    out.append('def ctop : Fin 6 → Fin 77 := %s' % vec([c[0] for c in CROSS]))
    out.append('def cY : Fin 6 → Fin 11 := %s' % vec([c[1] - 3 for c in CROSS]))
    out.append('def cdn : Fin 6 → Fin 77 := %s' % vec([c[2] for c in CROSS]))
    out.append('def cdd : Fin 6 → ℤ := %s' % vec([c[3] for c in CROSS]))
    out.append('def cAd : Fin 6 → Fin 77 → ℤ := ![%s]' % ',\n  '.join(vec(c[4]) for c in CROSS))
    out.append('def cup : Fin 6 → Fin 77 := %s' % vec([c[5] for c in CROSS]))
    out.append('def cdu : Fin 6 → ℤ := %s' % vec([c[6] for c in CROSS]))
    out.append('def cAu : Fin 6 → Fin 77 → ℤ := ![%s]' % ',\n  '.join(vec(c[7]) for c in CROSS))
    open(sys.argv[sys.argv.index('--lean') + 1], 'w', encoding='utf-8', newline='').write('\n\n'.join(out) + '\n')
sys.exit(0 if ok else 1)
