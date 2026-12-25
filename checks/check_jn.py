#!/usr/bin/env python3
"""The shell j^n for any half-integer j without states (tools/jn.py; docs/SHELL_ENGINE.md, section 22, items 6 and 7;
hexpr R35), and the tables of j = 9/2, tables/lf/cfp_j9_2.json, shellops_j9_2.json (relativistic stage, step 4c;
generator tools/gen_jn.py, kernel certificate LeanFS/TabJ92.lean).

1. Up to two electrons, j = 1/2 .. 15/2, on determinants: the closed formulas (LeanFS/JPair.lean): (a+ a+)^J |0> vanishes
   for odd J and has the norm sqrt(2) for even J; every matrix element of a+ and a~ between 0, 1, 2 electrons.
2. The recursion of tools/jn.py against the certified tables j = 3/2, 5/2, 7/2: the squares are equal, and one sign per
   term (the same for all n) connects the signs; the list of these signs is the one in section 22.
3. The norms for j = 9/2, 11/2 (all n) and 13/2, 15/2 (n <= 4).
4. Where (v, 2J) stops to fix the state, j <= 15/2, from dimensions; alpha = 1 .. multiplicity in the recursion.
5. j = 9/2 on determinants (1024 states): the states built from the table with the formula of LeanFS (CfpCar.Psi) are
   orthonormal, J- and J_z act on them as on |J M>, the pair operator changes n by 2 and no label; every component of every
   operator of the table (all 22, all M, every zero) has the matrix elements <k mu J' M'|J M> R.
6. The rule of the label alpha: alpha = 1 has a positive element to v = 3, J = 9/2 and alpha = 2 has none.
7. The product formula gives three operators: ((a+ a+)^k1 a~)^k on determinants, a sample.
Controls (must fail): odd J in item 1; a~ without its sign; one changed sign in the table of 9/2; the factor 1 in place of
the quasi-spin factor.
"""
import json
import math
import os
import sys
from fractions import Fraction as Fr

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import jn  # noqa: E402
from gen_shellops_j import cg  # noqa: E402

FAIL = []


def ok(msg, cond):
    print(("ok   " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAIL.append(msg)


def root(x):
    return math.copysign(math.sqrt(abs(x)), x)


def we(k, jp, jc, t, mp, mc):
    return cg(k, jp, (k + jp - jc) // 2, t, mp, mc) if k + jp >= jc else 0.0


# ---------------------------------------------------------------- 1. two electrons, any j
def two(e, sign=True):
    """worst error of the closed formulas on the space of 0, 1, 2 electrons; the norms for odd J"""
    m = e + 1
    pairs = [(a, b) for a in range(m) for b in range(a + 1, m)]
    ix = {p: i for i, p in enumerate(pairs)}
    cr2 = np.zeros((m, len(pairs), m))          # a+_u |b>
    for u in range(m):
        for b in range(m):
            if u != b:
                cr2[u, ix[min(u, b), max(u, b)], b] = 1 if u < b else -1
    C, A = jn.closed(e)
    worst, odd, states = 0.0, 0.0, {}
    for N in range(0, 2 * e + 1, 2):
        J = N // 2
        vecs = [sum(cg(e, e, (2 * e - N) // 2, a, N_, q) * cr2[a, :, N_] for a in range(m) for N_ in range(m))
                for q in range(N + 1)]
        if ((2 * e - N) // 2) % 2 == 0:
            odd = max(odd, max(float(np.abs(v).max()) for v in vecs))
        else:
            worst = max(worst, max(abs(float(v @ v) - 2) for v in vecs))
            states[N] = [v / math.sqrt(2) for v in vecs]
            assert J % 2 == 0
    one = (1, e, 1)
    for N, vs in states.items():
        t2 = (0 if N == 0 else 2, N, 1)
        for u in range(m):
            for b in range(m):
                for q in range(N + 1):
                    worst = max(worst, abs(vs[q] @ cr2[u, :, b] - we(e, e, N, u, b, q) * root(C[1, t2, one])))
                    # a~_u = (-1)^u a_(e - u)
                    x = ((-1) ** u if sign else 1) * (cr2[e - u, :, b] @ vs[q])
                    worst = max(worst, abs(x - we(e, N, e, u, q, b) * root(A[2, one, t2])))
    for u in range(m):
        for b in range(m):
            worst = max(worst, abs(((-1) ** u if sign else 1) * (e - u == b) - we(e, e, 0, u, b, 0) * root(A[1, (0, 0, 1), one])))
            worst = max(worst, abs((u == b) - we(e, 0, e, u, 0, b) * root(C[0, one, (0, 0, 1)])))
    assert sum(N + 1 for N in states) == len(pairs)
    return worst, odd


print("== 1. up to two electrons, closed ==")
for e in range(1, 16, 2):
    w, o = two(e)
    ok(f"j = {e}/2: matrix elements of a+, a~ and norms, error {w:.1e}; odd J: {o:.1e}", w < 1e-11 and o < 1e-12)
ok("control: a~ without its sign fails", two(7, False)[0] > 1e-2)

print("== 2. the recursion and the certified tables ==")
SIGNS = {3: [], 5: [(3, 9)], 7: [(3, 3), (3, 9), (3, 11), (3, 15), (4, 4), (4, 16)]}
for e in (3, 5, 7):
    with open(os.path.join(ROOT, "tables", "lf", f"cfp_j{e}_2.json"), encoding="utf-8") as fh:
        T = {(x["n"], tuple(x["child"]) + (1,), tuple(x["parent"]) + (1,)): Fr(x["value_ssq"]) / (x["child"][1] + 1)
             for x in json.load(fh)["cfp"]}
    terms, R = jn.shell(e, (e + 1) // 2)
    ok(f"j = {e}/2: {len(T)} squares equal", {k: abs(v) for k, v in T.items()} == {k: abs(v) for k, v in R.items()})
    g = {t: -1 if t[:2] in SIGNS[e] else 1 for n in terms for t in terms[n]}
    ok(f"j = {e}/2: the signs differ by the terms {SIGNS[e]}", all(T[n, c, p] == g[c] * g[p] * R[n, c, p] for n, c, p in T))

print("== 3. norms ==")
SH = {}
for e, nmax in ((9, 10), (11, 12), (13, 4), (15, 4)):
    terms, R = SH[e] = jn.shell(e, min(nmax, (e + 1) // 2), nmax)
    full = {n: terms[n] for n in range(nmax + (nmax == e + 1))}
    bad = jn.norms(full, R, e) if nmax == e + 1 else sum(
        sum(abs(R.get((n, c, p), 0)) for p in terms[n - 1]) != n for n in range(1, nmax + 1) for c in terms[n])
    ok(f"j = {e}/2, n <= {nmax}: {len(R)} elements, sums over the parents = n", bad == 0)
e, (terms, R) = 9, SH[9]
low = {k: v for k, v in R.items() if k[1][0] == 1 and k[0] == 3 and k[2][0] == 0}
ok("control: the quasi-spin factor is not 1", all(abs(v) != R[1, k[1], k[2]] for k, v in low.items()))


# ---------------------------------------------------------------- 4. labels
def mult(e, v):
    """{2J: the number of terms of seniority v}, from the number of determinants with given M"""
    def dim(n):
        d = {0: {0: 1}}
        for t in range(e + 1):
            for k in range(n - 1, -1, -1):
                for M, c in list(d.get(k, {}).items()):
                    d.setdefault(k + 1, {})
                    d[k + 1][M + e - 2 * t] = d[k + 1].get(M + e - 2 * t, 0) + c
        x = d.get(n, {})
        return lambda J: x.get(J, 0) - x.get(J + 2, 0)
    a, b = dim(v), dim(v - 2) if v >= 2 else (lambda J: 0)
    return {J: a(J) - b(J) for J in range(v * e, -1, -2) if a(J) - b(J)}


print("== 4. where [v, 2J] stops to fix the state ==")
FIRST = {9: {4: {8: 2, 12: 2}}, 11: {3: {9: 2, 15: 2}}}
for e in range(1, 16, 2):
    rep = {}
    for v in range(0, min(4, (e + 1) // 2) + 1):
        m = mult(e, v)
        r = {J: c for J, c in m.items() if c > 1}
        if r:
            rep[v] = r
        if e in SH:
            t = {J: max(x[2] for x in SH[e][0][v] if x[0] == v and x[1] == J) for J in m}
            ok(f"j = {e}/2, v = {v}: alpha = 1 .. multiplicity", t == m and len([x for x in SH[e][0][v] if x[0] == v]) ==
               sum(m.values()))
    first = min(rep) if rep else None
    want = None if e <= 7 else 4 if e == 9 else 3
    ok(f"j = {e}/2: first repeated seniority (v <= 4) {first} {dict(sorted(rep[first].items())) if rep else ''}", first == want)
    if e in FIRST:
        ok(f"j = {e}/2: the terms {FIRST[e]}", all(rep[v] == r for v, r in FIRST[e].items()))

# ---------------------------------------------------------------- 5. 9/2 on determinants
print("== 5. j = 9/2 on determinants ==")
e, (terms, R) = 9, SH[9]
with open(os.path.join(ROOT, "tables", "lf", "cfp_j9_2.json"), encoding="utf-8") as fh:
    cf = json.load(fh)
with open(os.path.join(ROOT, "tables", "lf", "shellops_j9_2.json"), encoding="utf-8") as fh:
    so = json.load(fh)
dim = 1 << (e + 1)
num = [bin(d).count("1") for d in range(dim)]


class SOp:
    """a sparse operator on the determinants: a list of (rows, columns, signs)"""

    def __init__(self, parts):
        self.parts = parts

    def __matmul__(self, x):
        if isinstance(x, SOp):
            out = []
            for r1, c1, s1 in self.parts:
                pos = np.full(dim, -1)
                pos[c1] = np.arange(len(c1))
                for r2, c2, s2 in x.parts:
                    k = pos[r2]
                    g = k >= 0
                    out.append((r1[k[g]], c2[g], s1[k[g]] * s2[g]))
            return SOp(out)
        y = np.zeros((dim, x.shape[1]))
        for r, c, s in self.parts:
            y[r] += s[:, None] * x[c]      # the rows of one part are different
        return y

    def __rmul__(self, f):
        return SOp([(r, c, f * s) for r, c, s in self.parts])

    def __add__(self, o):
        return SOp(self.parts + (o.parts if isinstance(o, SOp) else []))

    __radd__ = __add__

    @property
    def T(self):
        return SOp([(c, r, s) for r, c, s in self.parts])


cre = []
for u in range(e + 1):
    cs = np.array([d for d in range(dim) if not d >> u & 1])
    cre.append(SOp([(cs | 1 << u, cs, np.array([(-1.0) ** bin(d & ((1 << u) - 1)).count("1") for d in cs]))]))
til = [(-1) ** u * cre[e - u].T for u in range(e + 1)]


def between(T):
    """U^T T U, by the number of electrons"""
    W = T @ U
    G = np.zeros((dim, dim))
    for n in range(e + 2):
        for n2 in range(max(0, n - 2), min(e + 1, n + 2) + 1):
            a, b, d = SEC[n2], SEC[n], DET[n2]
            G[a, b] = U[d][:, a].T @ W[d][:, b]
    return G



def build(cfp):
    """the states of the table: psi_n = (1/n) sum A a+ psi_(n-1)"""
    S = {(0, (0, 0, 1)): np.eye(dim)[:, :1]}
    by = {}
    for x in cfp:
        by.setdefault((x["n"], tuple(x["child"])), []).append((tuple(x["parent"]), root(Fr(x["value_ssq"]) / (x["child"][1] + 1))))
    for n in range(1, e + 2):
        for c in map(tuple, cf["states"][str(n)]):
            V = np.zeros((dim, c[1] + 1))
            for p, r in by[n, c]:
                for u in range(e + 1):
                    W = cre[u] @ S[n - 1, p]
                    for mp in range(p[1] + 1):
                        q2 = e + p[1] - c[1]
                        mc = u + mp - q2 // 2
                        if 0 <= mc <= c[1]:
                            V[:, mc] += we(e, p[1], c[1], u, mp, mc) * r * W[:, mp] / n
            S[n, c] = V
    return S


S = build(cf["cfp"])
keys = sorted(S)
U = np.hstack([S[k] for k in keys])
off, o = {}, 0
for k in keys:
    off[k] = o
    o += S[k].shape[1]
SEC = {n: slice(off[min(k for k in keys if k[0] == n)], off[max(k for k in keys if k[0] == n)] +
                max(k for k in keys if k[0] == n)[1][1] + 1) for n in range(e + 2)}
DET = {n: np.array([d for d in range(dim) if num[d] == n]) for n in range(e + 2)}
ok(f"{U.shape[1]} states are orthonormal, error {np.abs(U.T @ U - np.eye(dim)).max():.1e}",
   U.shape == (dim, dim) and np.abs(U.T @ U - np.eye(dim)).max() < 1e-11)
Jm = sum(math.sqrt((k + 1) * (e - k)) * cre[k + 1] @ cre[k].T for k in range(e))
Jz = sum((e / 2 - k) * cre[k] @ cre[k].T for k in range(e + 1))
X, Z = np.zeros((dim, dim)), np.zeros((dim, dim))
for (n, c) in keys:
    a = off[n, c]
    for q in range(c[1] + 1):
        Z[a + q, a + q] = c[1] / 2 - q
        if q < c[1]:
            X[a + q + 1, a + q] = math.sqrt((q + 1) * (c[1] - q))
ok("J- and J_z act as on |J M>", max(np.abs(between(Jm) - X).max(), np.abs(between(Jz) - Z).max()) < 1e-11)
P = sum((-1) ** k * cre[k] @ cre[e - k] for k in range((e + 1) // 2))
PU = between(P)
bad, A0 = 0.0, {0: 5, 1: 4, 2: 3, 3: 2, 4: 1, 5: 0}
Y = np.zeros((dim, dim))
for (n, c) in keys:
    if (n + 2, c) in off:
        k = (n - c[0]) // 2 + 1
        for q in range(c[1] + 1):
            Y[off[n + 2, c] + q, off[n, c] + q] = math.sqrt(k * (A0[c[0]] - k + 1))
ok("the pair operator: the label [v, 2J, alpha] kept, the positive factor sqrt(k (A(v) - k + 1))", np.abs(PU - Y).max() < 1e-11)

els = {}
for x in so["elements"]:
    els.setdefault(x["o"], []).append((tuple(x["bra"]), tuple(x["ket"]), root(Fr(x["value_ssq"]))))
ok("the states of the two tables agree", so["states"] == cf["states"])
CGT = {}


def block(k, jp, jc, t):
    """the matrix <k t, jp mp|jc mc>"""
    if (k, jp, jc, t) not in CGT:
        B = np.zeros((jc + 1, jp + 1))
        for mp in range(jp + 1):
            mc = t + mp - (k + jp - jc) // 2
            if 0 <= mc <= jc:
                B[mc, mp] = we(k, jp, jc, t, mp, mc)
        CGT[k, jp, jc, t] = B
    return CGT[k, jp, jc, t]


def compare(o, sgn=1):
    d = so["ops"][o]
    k, worst = d["2k"], 0.0
    for t in range(k + 1):
        if d["op"] in "CA" and len(d["op"]) == 1:
            T = cre[t] if d["op"] == "C" else til[t]
        else:
            x, y = [{"C": cre, "A": til}[s] for s in d["op"]]
            T = sum(cg(e, e, (2 * e - k) // 2, a, b, t) * x[a] @ y[b] for a in range(e + 1) for b in range(e + 1)
                    if a + b == t + (2 * e - k) // 2)
        G = between(T)
        for i, (bra, ket, r) in enumerate(els[o]):
            a, b = off[bra[0], bra[1:]], off[ket[0], ket[1:]]
            G[a:a + bra[2] + 1, b:b + ket[2] + 1] -= r * (sgn if i == 0 else 1) * block(k, ket[2], bra[2], t)
        worst = max(worst, float(np.abs(G).max()))
        if worst > 1e-2:
            break
    return worst


ws = [compare(o) for o in range(len(so["ops"]))]
ok(f"{len(ws)} operators, {len(so['elements'])} reduced elements, all components between all states, error {max(ws):.1e}",
   max(ws) < 1e-10 and len(ws) == 22)
ok("control: one changed sign fails", compare(0, -1) > 1e-2)
ok("a+ of the two tables", {(tuple(x["bra"]), tuple(x["ket"])): Fr(x["value_ssq"]) * (x["bra"][2] + 1)
                           for x in so["elements"] if x["o"] == 0} ==
   {(tuple([x["n"]] + x["child"]), tuple([x["n"] - 1] + x["parent"])): Fr(x["value_ssq"]) for x in cf["cfp"]})
mis = [dict(x) for x in cf["cfp"]]
i = next(i for i, x in enumerate(mis) if x["n"] == 4 and x["child"] == [4, 8, 2])
mis[i]["value_ssq"] = str(-Fr(mis[i]["value_ssq"]))
V = build([x for x in mis if x["n"] <= 10])[4, (4, 8, 2)]
ok("control: states from a table with one changed sign are not orthonormal", np.abs(V.T @ V - np.eye(9)).max() > 1e-3)

print("== 6. the label alpha ==")
for J in (8, 12):
    r = {x["child"][2]: Fr(x["value_ssq"]) for x in cf["cfp"]
         if x["n"] == 4 and x["child"][:2] == [4, J] and x["parent"] == [3, 9, 1]}
    ok(f"v = 4, 2J = {J}: alpha = 1 has a positive element to v = 3, 2J = 9, alpha = 2 has none", set(r) == {1} and r[1] > 0)

print("== 7. three operators by the product formula ==")
C, A = jn.creation(R), jn.annihilation(e, terms, R)
CC = jn.product(terms, e, e, 8, C, 1, C, 1)
tot = 0.0
for k in (3, 9, 13):
    Q = jn.product(terms, 8, e, k, CC, 2, A, -1)
    for t in (0, 2):
        pp = [sum(cg(e, e, (2 * e - 8) // 2, a, b, s) * cre[a] @ cre[b] for a in range(e + 1) for b in range(e + 1)
                  if a + b == s + (2 * e - 8) // 2) for s in range(9)]
        G = between(sum(cg(8, e, (8 + e - k) // 2, s, b, t) * pp[s] @ til[b] for s in range(9) for b in range(e + 1)))
        for (n, c, p), x in Q.items():
            a, b = off[n + 1, c], off[n, p]
            G[a:a + c[1] + 1, b:b + p[1] + 1] -= root(x) * block(k, p[1], c[1], t)
        tot = max(tot, float(np.abs(G).max()))
ok(f"((a+ a+)^4 a~)^k, 2k = 3, 9, 13, between all states, error {tot:.1e}", tot < 1e-10)

print("FAILED: " + "; ".join(FAIL) if FAIL else "all checks passed")
sys.exit(1 if FAIL else 0)
