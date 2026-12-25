"""The shell j^n for any half-integer j from 6j symbols alone, without states and without tables (docs/SHELL_ENGINE.md,
section 22, items 6 and 7; hexpr R35). Exact: every number is a signed square (Fraction), value = sign * sqrt(|x|).

R(c, p) is the reduced element of a+ in the convention of shellops_j (<J M|a+_m|J' M'> = <j m J' M'|J M> R).
Terms are (v, 2J, alpha); e = 2j.
  * children of seniority v < n from the quasi-spin factors. Let A(v) = (2j + 1)/2 - v, and let the child have k pairs:
      from the parent of seniority v - 1 :  R^2 = R0^2 (A(v - 1) - k) / A(v - 1),  R0 = R(c, p) at n = v;
      from the parent q of seniority v + 1 :  R = (-1)^((2j + 2Jc - 2Jq)/2) R0 sqrt((2Jq + 1)/(2Jc + 1) k / A(v)),
      R0 = R(q, c) at n = v + 1.
  * the new states (seniority n): the vectors [a+ x p]^J over the parents p of n - 1 electrons have the Gram matrix
      G_pp' = delta + (-1)^(Jp + Jp') sqrt((2Jp+1)(2Jp'+1)) sum_q {Jq j Jp; J j Jp'} R(p, q) R(p', q) = sum_c R(c, p) R(c, p');
      take away the children of lower seniority; what is left has only parents of seniority n - 1.
  * THE RULE for the label alpha and for the signs: go through the parents (n - 1, J0, alpha0) in the order
      J0 = j first, then J0 = 1/2, 3/2, ..., and alpha0 = 1, 2, ...; a parent whose vector is not a combination of the
      earlier ones gives the next state alpha (Gram-Schmidt), and R to that parent is positive.
    So alpha = 1, 2, ...; the matrix R(alpha, parent) is in echelon form with positive pivots, which fixes it.
"""
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen_shellops_j as O  # noqa: E402

memo = {}


def rec(*a):
    if a not in memo:
        memo[a] = O.recoup(*a)
    return memo[a]


def sgn(x):
    return 1 if x > 0 else -1


def mul(a, b):
    """product of two signed squares"""
    return a * abs(b) * sgn(b)


def add(l):
    l = [x for x in l if x]
    return O.add_ssq(l) if l else Fr(0)


def root(x):
    n, d = O.math.isqrt(x.numerator if x > 0 else 0), O.math.isqrt(x.denominator)
    assert x >= 0 and n * n == x.numerator and d * d == x.denominator, x
    return Fr(n, d)


def jfirst(e):
    return lambda p: (p[1] != e, p[1], p[2])


def shell(e, vmax, nmax=None, order=jfirst):
    """{n: terms (v, 2J, alpha)}, {(n, c, p): signed square of R} for n <= nmax, with the new states of seniority
    v <= vmax (all of them for vmax = (2j + 1)/2)."""
    A = lambda v: (e + 1) // 2 - v  # twice the quasi-spin at n = v
    nmax = nmax or e + 1
    prim = {0: [(0, 0, 1)]}              # v -> terms
    low = {}                             # (c, p): R from v - 1 to v, at n = v
    R = {}
    terms = {n: [] for n in range(-1, nmax + 1)}
    terms[0] = [(0, 0, 1)]
    for n in range(1, nmax + 1):
        # children of seniority v < n
        for v in range(n - 2, -1, -2):
            k = (n - v) // 2
            if v not in prim:
                continue
            for c in prim[v]:
                if k > A(v):
                    continue
                terms[n].append(c)
                for p in prim.get(v - 1, []):
                    x = low.get((c, p))
                    if x and A(v - 1) - k > 0:
                        R[n, c, p] = x * Fr(A(v - 1) - k, A(v - 1))
                for q in prim.get(v + 1, []):
                    x = low.get((q, c))
                    if x:
                        # the pair operator on c; |<q|a+|c>|^2 (2Jq+1)/(2Jc+1) k / A(v), sign as for a~
                        s = (-1) ** ((e + c[1] - q[1]) // 2)
                        R[n, c, q] = s * x * Fr(q[1] + 1, c[1] + 1) * Fr(k, A(v))
        if n <= min(vmax, (e + 1) // 2):
            prim[n] = []
            par = terms[n - 1]
            new = sorted((p for p in par if p[0] == n - 1), key=order(e))
            for J in range(n * e, -1, -2):
                P = [p for p in par if abs(p[1] - e) <= J <= p[1] + e]
                old = [c for c in terms[n] if c[1] == J]

                def G(p, p1):
                    l = [Fr(1)] if p == p1 else []
                    for q in terms[n - 2]:
                        a, b = R.get((n - 1, p, q)), R.get((n - 1, p1, q))
                        if a and b:
                            w = rec(q[1], e, p[1], J, p1[1], e)
                            l.append(mul(mul(a, b), w) * (-1) ** ((q[1] + J + 2 * e + p[1] + p1[1]) // 2))
                    l += [-mul(R[n, c, p], R[n, c, p1]) for c in old if R.get((n, c, p)) and R.get((n, c, p1))]
                    return add(l)
                rows = []
                for i, p in enumerate(x for x in new if x in P):
                    Q = [x for x in new if x in P]
                    r = root(add([G(p, p)] + [-x[p] ** 2 for x in rows if x.get(p)]))
                    assert r >= 0, (n, J, p, r)
                    if not r:
                        continue
                    row = {p: r}
                    for p1 in Q[i + 1:]:
                        x = add([G(p, p1)] + [-mul(y[p], y[p1]) for y in rows if y.get(p) and y.get(p1)])
                        if x:
                            row[p1] = x / r
                    rows.append(row)
                for al, row in enumerate(rows, 1):
                    c = (n, J, al)
                    prim[n].append(c)
                    terms[n].append(c)
                    for p, x in row.items():
                        low[c, p] = R[n, c, p] = x
        terms[n].sort()
    return terms, R


def norms(terms, R, e):
    """sum over parents R^2 = n, and a a+ + a+ a = 1 summed: sum over children (2J+1) R^2 = (2j+1-n)(2J0+1)"""
    bad = 0
    for n in range(1, max(terms) + 1):
        for c in terms[n]:
            bad += sum(abs(R.get((n, c, p), 0)) for p in terms[n - 1]) != n
        for p in terms[n - 1]:
            bad += sum((c[1] + 1) * abs(R.get((n, c, p), 0)) for c in terms[n]) != (e + 2 - n) * (p[1] + 1)
    return bad


def tilde(e, terms, R):
    """{(n, q, p): signed square} of a~ from the term p of n + 1 electrons to the term q of n (tld of LeanFS.RedCar)"""
    return {(n - 1, q, p): x * (-1) ** (e + (e + p[1] - q[1]) // 2) * Fr(p[1] + 1, q[1] + 1) for (n, p, q), x in R.items()}


def product(terms, kx, ky, k, X, dx, Y, dy):
    """The coupled product (x y)^k, x on the left: {(n, c, p): signed square}, n the electrons before it. X, Y in the same
    form, dx, dy the change of the number of electrons."""
    out = {}
    col, row = {}, {}
    for (n, q, p) in Y:
        col.setdefault((n, p), []).append(q)
    for (n, c, q) in X:
        row.setdefault((n, q), []).append(c)
    for (n, p), qs in col.items():
        acc = {}
        for q in qs:
            for c in row.get((n + dy, q), []):
                w = rec(kx, ky, k, p[1], q[1], c[1])
                if w:
                    acc.setdefault(c, []).append(mul(mul(X[n + dy, c, q], Y[n, q, p]), w))
        for c, l in acc.items():
            v = add(l)
            if v:
                out[n, c, p] = v
    return out


def creation(R):
    """a+ as {(n, c, p)} with n the electrons before it"""
    return {(n - 1, c, p): x for (n, c, p), x in R.items()}


def annihilation(e, terms, R):
    """a~ as {(n, q, p)} with n the electrons before it"""
    return {(n + 1, q, p): x for (n, q, p), x in tilde(e, terms, R).items()}


def closed(e):
    """Up to two electrons, closed (LeanFS.JPair): a+ from 0 and 1 electron, a~ from 1 and 2 electrons."""
    one = (1, e, 1)
    C, A = {(0, one, (0, 0, 1)): Fr(1)}, {(1, (0, 0, 1), one): Fr(e + 1)}
    for J in range(0, 2 * e, 4):
        t = (0 if J == 0 else 2, J, 1)
        C[1, t, one] = Fr(2)
        A[2, one, t] = Fr(2 * (J + 1), e + 1) * (-1) ** (e + J // 2)
    return C, A
