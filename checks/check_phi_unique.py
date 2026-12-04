#!/usr/bin/env python3
"""phi is the only SO(3)-invariant 3-form on the f orbitals (stage 234, for LeanFS/PhiUnique.lean).

Basis e_a = L-^a e_3 of check_g2phi.py. A 3-form is T = sum_s t_s e_(abc)_s over the 35 triples a < b < c. The
equations (X.T)_(ijk) = 0 for X = L+, L-, Lz and i < j < k are M t = 0 with an integer 105 x 35 matrix M; its kernel is
the line of phi. The certificate: an integer K (35 x 105) with K M = d (I - r e_0^T), r = phi / phi_0, where index 0 is
the triple (0, 3, 6) (phi_036 = -1); so t_s = r_s t_0 for every invariant T.
Controls: with the Lz equations alone the kernel is the weight-0 space (dimension > 1); a wrong phi (2e045 -> e045) is
not in the kernel. Exact arithmetic, standard library only. With --lean the data for Lean is printed.
"""
import itertools
import sys
from fractions import Fraction as F
from math import gcd

FAIL = []


def ok(msg, cond):
    print(('ok   ' if cond else 'FAIL ') + msg)
    if not cond:
        FAIL.append(msg)


Lp, Lm, Lz = ([[F(0)] * 7 for _ in range(7)] for _ in range(3))
for a in range(7):
    Lz[a][a] = F(3 - a)
    if a < 6:
        Lm[a + 1][a] = F(1)
        Lp[a][a + 1] = F((a + 1) * (6 - a))
LV = [Lp, Lm, Lz]
T3 = list(itertools.combinations(range(7), 3))
T3.remove((0, 3, 6))
T3 = [(0, 3, 6)] + T3          # index 0 is (0, 3, 6)


def e3(t, i, j, k):
    a, b, c = t
    pos = {(a, b, c): 1, (b, c, a): 1, (c, a, b): 1, (b, a, c): -1, (a, c, b): -1, (c, b, a): -1}
    return pos.get((i, j, k), 0)


def act(X, T, i, j, k):
    return sum(X[l][i] * T(l, j, k) + X[l][j] * T(i, l, k) + X[l][k] * T(i, j, l) for l in range(7))


M = [[act(LV[l], lambda i, j, k: e3(T3[s], i, j, k), *T3[u]) for s in range(35)] for l in range(3) for u in range(35)]
PHI = {(0, 3, 6): -1, (0, 4, 5): 2, (1, 2, 6): 1, (1, 3, 5): -1, (2, 3, 4): 1}
phiv = [F(PHI.get(t, 0)) for t in T3]


def rref_track(rows, n, order=None):
    A = [r[:] + [F(int(i == j)) for j in range(len(rows))] for i, r in enumerate(rows)]
    piv, r = [], 0
    for c in (order or range(n)):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c)
        r += 1
    return piv, A[:r]


piv, A = rref_track([[F(x) for x in row] for row in M], 35, list(range(1, 35)) + [0])
ok('M has rank 34 (the invariant 3-forms are one line)', len(piv) == 34 and piv == list(range(1, 35)))
ok('phi is in the kernel', all(sum(F(M[e][s]) * phiv[s] for s in range(35)) == 0 for e in range(105)))
# pivot rows: t_s + A[s][0] t_0 = (combination of equations), s = 1..34; so t_s = -A[s][0] t_0 = r_s t_0
r = [F(1)] + [-A[i][0] for i in range(34)]
ok('the kernel vector is phi / phi_0', all(r[s] == phiv[s] / phiv[0] for s in range(35)))
Krows = [[F(0)] * 105] + [A[i][35:] for i in range(34)]
den = 1
for row in Krows:
    for x in row:
        den = den * x.denominator // gcd(den, x.denominator)
K = [[int(x * den) for x in row] for row in Krows]
target = [[den * ((s == s2) - (r[s] if s2 == 0 else 0)) for s2 in range(35)] for s in range(35)]
ok('K M = d (I - r e_0^T) with d = %d' % den,
   all(sum(K[s][e] * M[e][s2] for e in range(105)) == target[s][s2] for s in range(35) for s2 in range(35)))
Mz = M[70:]
pz, _ = rref_track([[F(x) for x in row] for row in Mz], 35)
ok('control: the Lz equations alone leave %d invariant directions' % (35 - len(pz)), 35 - len(pz) > 1)
bad = [x for x in phiv]
bad[T3.index((0, 4, 5))] = F(1)
ok('control: 2e045 -> e045 is not invariant', any(sum(F(M[e][s]) * bad[s] for s in range(35)) != 0 for e in range(105)))

if '--lean' in sys.argv:
    print('def tri : Fin 35 → Fin 7 × Fin 7 × Fin 7 := ![%s]' % ', '.join('(%d, %d, %d)' % t for t in T3))
    print('def rv : Fin 35 → ℤ := ![%s]' % ', '.join(str(int(x)) for x in r))
    print('-- d = %d' % den)
    print('def Kf : Fin 35 → Fin 3 → Fin 35 → ℤ := ![\n%s]' % ',\n'.join(
        '  ![%s]' % ', '.join('![%s]' % ', '.join(str(K[s][35 * l + u]) for u in range(35)) for l in range(3))
        for s in range(35)))

print()
print('FAIL: %d' % len(FAIL) if FAIL else 'all checks pass')
raise SystemExit(1 if FAIL else 0)
