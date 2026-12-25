"""The shell l^n of LS coupling for any l from 6j symbols alone, without states and without tables (docs/SHELL_ENGINE.md,
section 23; hexpr R35, item 4). The same recursion as tools/jn.py with two angular momenta: every 6j symbol, phase and
dimension of section 22, item 7 becomes the product of one for L (the electron has l) and one for S (the electron has 1/2).

Terms are (v, 2S, 2L, alpha). R(c, p) is the reduced element of a+:
  <S MS L ML|a+_(m s)|S' MS' L' ML'> = <l m L' ML'|L ML> <1/2 s S' MS'|S MS> R(c, p);
R = R_cfp / sqrt((2S + 1)(2L + 1)) with R_cfp of cfp_d.json, cfp_f.json. Every number is a signed square (Fraction).
  * quasi-spin: A(v) = 2l + 1 - v; the formulas of jn.py, with (2J + 1) -> (2S + 1)(2L + 1), phase -> product of the phases.
  * THE RULE for alpha: go through the parents (n - 1, S0, L0, alpha0) in the order (S0, L0) = (1/2, l) first, then
    ascending S0, then ascending L0, then alpha0; Gram-Schmidt; the element to the pivot parent is positive.
The labels W, U, tau of cfp_f.json are another basis of the terms with the same (v, S, L).
"""
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from jn import add, mul, rec, root  # noqa: E402


def tri(a, b, c):
    return abs(a - b) <= c <= a + b and (a + b + c) % 2 == 0


def order(e):
    return lambda p: (p[1:3] != (1, e), p[1], p[2], p[3])


def dim(t):
    return (t[1] + 1) * (t[2] + 1)


def shell(l, nmax=None, vmax=None):
    """{n: terms}, {(n, c, p): signed square of R}, n <= nmax; vmax (default min(nmax, 2l + 1)) the last new seniority"""
    e = 2 * l
    nmax = 4 * l + 2 if nmax is None else nmax
    vmax = min(nmax, e + 1) if vmax is None else vmax
    vac = (0, 0, 0, 1)
    prim, low, R = {0: [vac]}, {}, {}
    up = {}                               # (n, p) -> {q: R(p, q)}
    terms = {n: [] for n in range(-1, nmax + 1)}
    terms[0] = [vac]

    def A(v):
        return e + 1 - v

    def put(n, c, p, x):
        R[n, c, p] = x
        up.setdefault((n, c), {})[p] = x
    by_child, by_parent = {}, {}
    for n in range(1, nmax + 1):
        for v in range(n - 2, -1, -2):
            k = (n - v) // 2
            if v not in prim or k > A(v):
                continue
            for c in prim[v]:
                terms[n].append(c)
                for p, x in by_child.get(c, {}).items():
                    if A(v - 1) > k:
                        put(n, c, p, x * Fr(A(v - 1) - k, A(v - 1)))
                for q, x in by_parent.get(c, {}).items():
                    s = (-1) ** ((1 + c[1] - q[1]) // 2 + (e + c[2] - q[2]) // 2)
                    put(n, c, q, s * x * Fr(dim(q), dim(c)) * Fr(k, A(v)))
        if n <= vmax:
            prim[n] = []
            new = sorted((p for p in terms[n - 1] if p[0] == n - 1), key=order(e))
            LS = sorted({(S, L) for p in new for S in (p[1] - 1, p[1] + 1) if S >= 0
                         for L in range(abs(p[2] - e), p[2] + e + 1, 2)})
            for S, L in LS:
                Q = [p for p in new if tri(p[1], 1, S) and tri(p[2], e, L)]
                old = [c for c in terms[n] if c[1:3] == (S, L)]

                def G(p, p1):
                    t = [Fr(1)] if p == p1 else []
                    b = up.get((n - 1, p1), {})
                    for q, x in up.get((n - 1, p), {}).items():
                        if q in b:
                            w = mul(rec(q[1], 1, p[1], S, p1[1], 1), rec(q[2], e, p[2], L, p1[2], e))
                            if w:
                                f = (q[1] + S + 2 + p[1] + p1[1]) // 2 + (q[2] + L + 2 * e + p[2] + p1[2]) // 2
                                t.append(mul(mul(x, b[q]), w) * (-1) ** f)
                    for c in old:
                        x = up[n, c]
                        if p in x and p1 in x:
                            t.append(-mul(x[p], x[p1]))
                    return add(t)
                rows = []
                for i, p in enumerate(Q):
                    r = root(add([G(p, p)] + [-x[p] ** 2 for x in rows if x.get(p)]))
                    if not r:
                        continue
                    row = {p: r}
                    for p1 in Q[i + 1:]:
                        x = add([G(p, p1)] + [-mul(y[p], y[p1]) for y in rows if y.get(p) and y.get(p1)])
                        if x:
                            row[p1] = x / r
                    rows.append(row)
                for al, row in enumerate(rows, 1):
                    c = (n, S, L, al)
                    prim[n].append(c)
                    terms[n].append(c)
                    for p, x in row.items():
                        put(n, c, p, x)
                        by_child.setdefault(c, {})[p] = x
                        by_parent.setdefault(p, {})[c] = x
        terms[n].sort()
    return terms, R


def norms(l, terms, R):
    """the number of violated sums: over the parents R^2 = n; over the children dim(c) R^2 = (4l + 3 - n) dim(p)"""
    N = max(terms)
    a, b = {}, {}
    for (n, c, p), x in R.items():
        a[n, c] = a.get((n, c), 0) + abs(x)
        b[n, p] = b.get((n, p), 0) + abs(x) * dim(c)
    return (sum(a.get((n, c), 0) != n for n in range(1, N + 1) for c in terms[n]) +
            sum(b.get((n, p), 0) != (4 * l + 3 - n) * dim(p) for n in range(1, N + 1) for p in terms[n - 1]))


def creation(R):
    """a+ as {(n, c, p): signed square}, n the electrons before it"""
    return {(n - 1, c, p): x for (n, c, p), x in R.items()}


def annihilation(l, R):
    """a~_(m s) = (-1)^(l - m + 1/2 - s) a_(-m, -s) in the same form (LeanFS.LSPair.tld2)"""
    e = 2 * l
    return {(n, q, p): x * (-1) ** (1 + (1 + p[1] - q[1]) // 2 + (e + p[2] - q[2]) // 2) * Fr(dim(p), dim(q))
            for (n, p, q), x in R.items()}


def product(kx, ky, k, X, Y, dy):
    """The coupled product (X Y)^k, X on the left (LeanFS.RacahGeneral.Acts2.comp); kx, ky, k are pairs (2S, 2L) of
    ranks, X and Y {(n, c, p): signed square}, n the electrons before it, dy the change of their number by Y."""
    row, out = {}, {}
    for (n, c, q), x in X.items():
        row.setdefault((n, q), []).append((c, x))
    for (n, q, p), y in Y.items():
        for c, x in row.get((n + dy, q), []):
            if tri(k[0], p[1], c[1]) and tri(k[1], p[2], c[2]):
                w = mul(rec(kx[0], ky[0], k[0], p[1], q[1], c[1]), rec(kx[1], ky[1], k[1], p[2], q[2], c[2]))
                if w:
                    out.setdefault((n, c, p), []).append(mul(mul(x, y), w))
    return {k: v for k, v in ((k, add(v)) for k, v in out.items()) if v}


def closed(l):
    """Up to two electrons (LeanFS.LSPair): a+ from 0 and 1 electron as {(n, c, p)}, n the electrons before it; a~_(m s) =
    (-1)^(l - m + 1/2 - s) a_(-m, -s) from 1 and 2 electrons."""
    e = 2 * l
    one, vac = (1, 1, e, 1), (0, 0, 0, 1)
    C, A = {(0, one, vac): Fr(1)}, {(1, vac, one): Fr(2 * (e + 1))}
    for L in range(0, e + 1):
        S = L % 2
        t = (2 if L else 0, 2 * S, 2 * L, 1)
        C[1, t, one] = Fr(2)
        A[2, one, t] = -Fr(2 * dim(t), 2 * (e + 1))
    return C, A
