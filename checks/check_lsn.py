#!/usr/bin/env python3
"""The shell l^n of LS coupling for any l without states (tools/lsn.py; docs/SHELL_ENGINE.md, section 23; hexpr R35, item 4).

1. Up to two electrons, l = 0 .. 6, on determinants: every element of a+ and a~ has the closed value (LeanFS/LSPair.lean);
   the states with odd L + S vanish.
2. The recursion against the certified tables: cfp_d.json, every square equal, one sign per term (the same for all n; the
   list is the one of section 23); cfp_f.json, one orthogonal matrix per (v, S, L), the same for all n, connects the labels.
3. The recursion on determinants: p^n, d^n (all n), f^n (n <= 4), g^n (n <= 4), h^3, i^3: the states built with it are
   orthonormal and as many as the determinants, every component of every a+_(m s) has the matrix elements
   <l m L' ML'|L ML><1/2 s S' MS'|S MS> R, and the pair operator changes n by 2 and no label.
4. Where (v, S, L) repeats, l <= 6, v <= 4, from dimensions, against the number of alpha of the recursion.
5. The product formula: (a+ a~)^k, and ((a+ a+)^k1 (a~ a~)^k2)^0 and ^1 for two g electrons, on determinants.
Controls (must fail): one changed sign in g^3; the factor 1 in place of the quasi-spin factor.  Needs numpy.
"""
import itertools
import json
import math
import os
import sys
from fractions import Fraction as Fr

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lsn  # noqa: E402
from gen_shellops_j import cg  # noqa: E402

FAIL = []


def ok(msg, cond):
    print(("ok   " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAIL.append(msg)


def root(x):
    return math.copysign(math.sqrt(abs(x)), x)


memo = {}


def C(k, jp, jc):
    """<k t, jp mp|jc mc> as [t, mc, mp]"""
    if (k, jp, jc) not in memo:
        memo[k, jp, jc] = np.array([[[cg(k, jp, (k + jp - jc) // 2, t, mp, mc) for mp in range(jp + 1)]
                                     for mc in range(jc + 1)] for t in range(k + 1)], dtype=float)
    return memo[k, jp, jc]


class Space:
    """determinants of 0 .. nmax electrons in 2(2l + 1) orbitals u = t + (2l + 1) t'"""

    def __init__(self, l, nmax):
        self.l, self.m = l, 2 * (2 * l + 1)
        self.det = [[sum(1 << i for i in c) for c in itertools.combinations(range(self.m), n)] for n in range(nmax + 1)]
        self.ix = [{d: i for i, d in enumerate(x)} for x in self.det]

    def cre(self, u, n):
        """a+_u from n to n + 1 electrons: destination, source, sign"""
        r = [(self.ix[n + 1][d | 1 << u], i, (-1) ** bin(d & ((1 << u) - 1)).count("1"))
             for i, d in enumerate(self.det[n]) if not d >> u & 1]
        a = np.array(r, dtype=int).reshape(-1, 3)
        return a[:, 0], a[:, 1], a[:, 2].astype(float)

    def up(self, u, n, X):
        Y = np.zeros((len(self.det[n + 1]), X.shape[1]))
        if n + 1 < len(self.det) and len(self.det[n + 1]):
            d, s, g = self.cre(u, n)
            Y[d] = g[:, None] * X[s]
        return Y


def offs(ts):
    o, k = {}, 0
    for t in ts:
        o[t] = k
        k += lsn.dim(t)
    return o, k


def element(k, X, n, tc, tp, comp):
    """the matrix of the component comp = (t, t') of the operator X (ranks k = (2S, 2L)) from n electrons"""
    (oc, dc), (op, dp) = offs(tc), offs(tp)
    M = np.zeros((dc, dp))
    for (n0, c, p), x in X.items():
        if n0 == n:
            M[oc[c]:oc[c] + lsn.dim(c), op[p]:op[p] + lsn.dim(p)] += root(x) * np.kron(
                C(k[1], p[2], c[2])[comp[0]], C(k[0], p[1], c[1])[comp[1]])
    return M


def build(l, T, R, nmax, sp):
    """states from the reduced elements, and the worst errors: orthonormality, elements of a+"""
    e, X = 2 * l, lsn.creation(R)
    psi, e1, e2 = [np.ones((1, 1))], 0.0, 0.0
    for n in range(nmax):
        el = [element((1, e), X, n, T[n + 1], T[n], (u % (e + 1), u // (e + 1))) for u in range(sp.m)]
        im = [sp.up(u, n, psi[n]) for u in range(sp.m)]
        new = sum(a @ b.T for a, b in zip(im, el)) / (n + 1)
        if new.shape[0] != new.shape[1]:
            return psi, 9.0, 9.0
        e1 = max(e1, abs(new.T @ new - np.eye(new.shape[1])).max())
        e2 = max(e2, max(abs(a - new @ b).max() for a, b in zip(im, el)))
        psi.append(new)
    return psi, e1, e2


# 1
worst = odd = 0.0
for l in range(0, 7):
    e = 2 * l
    sp = Space(l, 2)
    Cl, Al = lsn.closed(l)
    T = {0: [(0, 0, 0, 1)], 1: [(1, 1, e, 1)], 2: [c for (n, c, p) in Cl if n == 1]}
    R = {(n + 1, c, p): x for (n, c, p), x in Cl.items()}
    psi, a, b = build(l, T, R, 2, sp)
    worst = max(worst, a, b)
    A = lsn.annihilation(l, R)
    ok(f"l = {l}: a~ from a+ is the closed one", A == Al)
    for n in (1, 2):
        for u in range(sp.m):
            t, s = u % (e + 1), u // (e + 1)
            an = (psi[n].T @ sp.up((e - t) + (e + 1) * (1 - s), n - 1, psi[n - 1])).T * (-1) ** (t + s)
            worst = max(worst, abs(an - element((1, e), Al, n, T[n - 1], T[n], (t, s))).max())
    for L in range(0, e + 1):
        v = np.zeros((sp.m, sp.m))
        for t, t1, s, s1 in itertools.product(range(e + 1), range(e + 1), (0, 1), (0, 1)):
            v[t + (e + 1) * s, t1 + (e + 1) * s1] = C(e, e, 2 * L)[t, L, t1] * C(1, 1, 2 * (1 - L % 2))[s, 0, s1]
        odd = max(odd, abs(v - v.T).max())
ok(f"at most two electrons, l = 0 .. 6, states, a+, a~ on determinants: error {worst:.1e}", worst < 1e-12)
ok(f"L + S odd: the coefficients are symmetric, the state vanishes: {odd:.1e}", odd < 1e-12)

# 2
T, R = lsn.shell(2)
tb = json.load(open(os.path.join(ROOT, "tables", "lf", "cfp_d.json"), encoding="utf-8"))
sg, bad, cnt, seen = {(0, 0, 0): 1}, 0, 0, 0
for r in sorted(tb["cfp"], key=lambda r: r["n"]):
    c, p = tuple(r["child"]), tuple(r["parent"])
    x, y = Fr(r["value_ssq"]) / ((c[1] + 1) * (c[2] + 1)), R.get((r["n"], c + (1,), p + (1,)), 0)
    cnt += 1
    bad += abs(x) != abs(y)
    s = (1 if x > 0 else -1) * (1 if y > 0 else -1) * sg[p]
    bad += sg.setdefault(c, s) != s
ok(f"cfp_d: {cnt} squares equal, one sign per term", bad == 0 and cnt == sum(1 for k in R if k[0] <= 7))
neg = sorted(c for c in sg if sg[c] < 0)
print("     signs opposite to the table [v, 2S, 2L]:", neg)
ok("the list of section 23", neg == [(3, 1, 8), (3, 3, 6), (4, 0, 6), (4, 2, 6), (4, 2, 10), (4, 4, 4), (5, 1, 6), (5, 1, 8),
                                    (5, 1, 12), (5, 5, 0)])
T, R = lsn.shell(3, 7)
tb = json.load(open(os.path.join(ROOT, "tables", "lf", "cfp_f.json"), encoding="utf-8"))
ft = {int(n): [tuple(s) for s in v] for n, v in tb["states"].items()}
Q = {n: np.zeros((len(ft[n]), len(ft[n - 1]))) for n in range(1, 8)}
for r in tb["cfp"]:
    c, p = tuple(r["child"]), tuple(r["parent"])
    Q[r["n"]][ft[r["n"]].index(c), ft[r["n"] - 1].index(p)] = root(Fr(r["value_ssq"]) / ((c[1] + 1) * (c[2] + 1)))
U, e1, e2, e3, blk = {0: np.ones((1, 1))}, 0.0, 0.0, 0.0, {}
for n in range(1, 8):
    q = np.zeros((len(T[n]), len(T[n - 1])))
    for (n0, c, p), x in R.items():
        if n0 == n:
            q[T[n].index(c), T[n - 1].index(p)] = root(x)
    g = np.array([[c[:3] == d[:3] for d in T[n]] for c in ft[n]])
    U[n] = np.where(g, Q[n] @ U[n - 1] @ q.T / n, 0)
    e1 = max(e1, abs(U[n] @ U[n].T - np.eye(len(g))).max())
    e2 = max(e2, abs(Q[n] @ U[n - 1] - U[n] @ q).max())
    for i, c in enumerate(ft[n]):
        for j, d in enumerate(T[n]):
            if g[i, j]:
                e3 = max(e3, abs(blk.setdefault((c, d), U[n][i, j]) - U[n][i, j]))
ok(f"cfp_f, n <= 7: one orthogonal matrix per (v, S, L), the same for all n: {e1:.1e} {e2:.1e} {e3:.1e}", max(e1, e2, e3) < 1e-11)

# 3
for l, nmax in ((1, 6), (2, 10), (3, 4), (4, 4), (5, 3), (6, 3)):
    T, R = lsn.shell(l, nmax)
    sp = Space(l, nmax)
    psi, a, b = build(l, T, R, nmax, sp)
    pe = 0.0
    for n in range(nmax - 1):
        Y = sum((-1) ** t * sp.up(t, n + 1, sp.up(2 * l - t + 2 * l + 1, n, psi[n])) for t in range(2 * l + 1))
        M = psi[n + 2].T @ Y
        (oc, _), (op, _) = offs(T[n + 2]), offs(T[n])
        for p in T[n]:
            i = slice(op[p], op[p] + lsn.dim(p))
            if p in oc:
                j = slice(oc[p], oc[p] + lsn.dim(p))
                f = M[j, i][0, 0]
                pe = max(pe, 0.0 if f * M[op[T[0][0]] if n == 0 else j.start, i.start] > 0 else 9.0)
                M[j, i] -= f * np.eye(lsn.dim(p))
        pe = max(pe, abs(M).max())
    ok(f"l = {l}, n <= {nmax}: {sum(map(len, sp.det))} states; orthonormal {a:.1e}, a+ {b:.1e}, pair operator {pe:.1e}; "
       f"{len(R)} elements", max(a, b, pe) < 1e-11 and lsn.norms(l, T, R) == 0)

# 4
rep = {}
for l in range(1, 7):
    T, R = lsn.shell(l, min(4, 2 * l + 1))
    prev = {}
    good = True
    for v in range(0, min(4, 2 * l + 1) + 1):
        w = {}
        mom = [(2 * l - 2 * t, 1 - 2 * s) for t in range(2 * l + 1) for s in (0, 1)]
        for c in itertools.combinations(mom, v):
            k = (sum(x[0] for x in c), sum(x[1] for x in c))
            w[k] = w.get(k, 0) + 1
        mult = {(S, L): w.get((L, S), 0) - w.get((L + 2, S), 0) - w.get((L, S + 2), 0) + w.get((L + 2, S + 2), 0)
                for L in range(0, 2 * l * v + 1, 2) for S in range(v % 2, v + 1, 2)}
        mult = {k: x for k, x in mult.items() if x}
        prim = {k: x - prev.get(v - 2, {}).get(k, 0) for k, x in mult.items()}
        prev[v] = mult
        for k, x in prim.items():
            good &= x == sum(1 for c in T[v] if c[0] == v and c[1:3] == k)
            if x > 1:
                rep.setdefault(l, {}).setdefault(v, []).append((k, x))
    ok(f"l = {l}: the numbers of alpha are the multiplicities, v <= {min(4, 2 * l + 1)}", good)
for l in rep:
    print(f"     l = {l}: first repeated at v = {min(rep[l])}: (2S, 2L) x number", rep[l][min(rep[l])])
ok("no repetition for l <= 2, from v = 3 for l = 3 .. 6", sorted(rep) == [3, 4, 5, 6] and all(min(x) == 3 for x in rep.values()))

# 5
l, e = 4, 8
T, R = lsn.shell(l, 3)
sp = Space(l, 3)
psi, _, _ = build(l, T, R, 3, sp)
Cr, An, o = lsn.creation(R), lsn.annihilation(l, R), (1, e)
cr = {(u, n): psi[n + 1].T @ sp.up(u, n, psi[n]) for n in range(3) for u in range(sp.m)}


def ONE(x, t, s, n):
    u = t + (e + 1) * s
    if x == "C":
        return cr[u, n]
    return (-1) ** (t + s) * cr[(e - t) + (e + 1) * (1 - s), n - 1].T


def couple(kx, ky, k, f, g, comp):
    t, s = comp
    out = 0
    for a in range(kx[1] + 1):
        for b in range(ky[1] + 1):
            x = cg(kx[1], ky[1], (kx[1] + ky[1] - k[1]) // 2, a, b, t)
            if x:
                for a1 in range(kx[0] + 1):
                    for b1 in range(ky[0] + 1):
                        y = cg(kx[0], ky[0], (kx[0] + ky[0] - k[0]) // 2, a1, b1, s)
                        if y:
                            out = out + x * y * (f(a, a1) @ g(b, b1))
    return out


w, cnt = 0.0, 0
for k in itertools.product((0, 2), range(0, 2 * e + 1, 2)):
    P = lsn.product(o, o, k, Cr, An, -1)
    for n in (1, 2, 3):
        for comp in ((0, 0), (k[1] // 2, k[0] // 2)):
            M = couple(o, o, k, lambda a, b: ONE("C", a, b, n - 1), lambda a, b: ONE("A", a, b, n), comp)
            w = max(w, abs(M - element(k, P, n, T[n], T[n], comp)).max())
        cnt += sum(1 for q in P if q[0] == n)
ok(f"(a+ a~)^k, g^1 .. g^3: {cnt} elements, error {w:.1e}", w < 1e-11)
w, cnt = 0.0, 0
for k1, k2, k in (((0, 0), (0, 0), (0, 0)), ((2, 2), (2, 2), (0, 0)), ((2, 6), (2, 2), (2, 4)), ((0, 4), (2, 6), (2, 2)),
                  ((0, 8), (0, 4), (0, 8))):
    P1, P2 = lsn.product(o, o, k1, Cr, Cr, 1), lsn.product(o, o, k2, An, An, -1)
    P = lsn.product(k1, k2, k, P1, P2, -2)
    for n in (2, 3):
        for comp in ((0, 0), (k[1] // 2, k[0] // 2)):
            M = couple(k1, k2, k,
                       lambda a, b: couple(o, o, k1, lambda x, y: ONE("C", x, y, n - 1), lambda x, y: ONE("C", x, y, n - 2), (a, b)),
                       lambda a, b: couple(o, o, k2, lambda x, y: ONE("A", x, y, n - 1), lambda x, y: ONE("A", x, y, n), (a, b)), comp)
            w = max(w, abs(M - element(k, P, n, T[n], T[n], comp)).max())
        cnt += sum(1 for q in P if q[0] == n)
ok(f"((a+ a+)^k1 (a~ a~)^k2)^k, g^2 and g^3, five operators: {cnt} elements, error {w:.1e}", w < 1e-11)

# controls
q = next(k for k in sorted(R) if k[0] == 3 and k[1][0] == 3 and sum(1 for z in R if z[:2] == k[:2]) > 2)
R1 = dict(R)
R1[q] = -R1[q]
_, a, b = build(l, T, R1, 3, sp)
ok(f"control: one changed sign in g^3 fails ({max(a, b):.2f})", max(a, b) > 1e-3)
R1 = dict(R)
one = (1, 1, e, 1)
for k in R:
    if k[0] == 3 and k[1] == one and k[2][0] == 2:
        R1[k] = R[k] * Fr(e + 1 - 1, 1)       # k / A(v) -> 1
_, a, b = build(l, T, R1, 3, sp)
ok(f"control: the factor 1 in place of the quasi-spin factor fails ({max(a, b):.2f})", max(a, b) > 1e-3)

print("all checks passed" if not FAIL else f"FAILURES {len(FAIL)}")
sys.exit(1 if FAIL else 0)
