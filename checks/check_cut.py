#!/usr/bin/env python3
"""A shell cut at N electrons (hexpr R39; docs/SHELL_ENGINE.md section 2, "Shells cut at N electrons", and
section 23, items 2 and 3; Lean LeanFS/SymCut.lean; notes/PLAN_symbolic_20261217_ja.md, step C).

1. Cut against whole, exactly (fractions): every coupled product of section 2 (CA, CC, AA, CCA = (CC)A, CAA = C(AA),
   CCAA = (CC)(AA), every rank) made by the product formula (tools/lsn.product) from a+ and a~ of the states with at
   most N electrons equals the one made on the whole shell, element by element, between states with at most N
   electrons: p (N = 2), d (N = 2 and 3), f (N = 2).
2. At most two electrons, every l: the closed formulas (LSPair, tools/lsn.closed) are the recursion of tools/lsn.py,
   l = 0 .. 7; the terms are [0, 0, 0], [1, 1, 2l] and for two electrons [v, 2S, 2L], L = 0 .. 2l once each, 2S = 0 for
   even L and 2 for odd L, v = 0 for L = 0 and 2 otherwise; the dimensions add up to the determinants. The tables
   cfp_p, cfp_d, cfp_f (n <= 2: every element positive) and shellops_p, shellops_d (n <= 2: the states in the order
   (v, 2S, 2L), and a+, a~ equal to the closed formulas with their signs).
3. On determinants (numpy): every element of a+, a~ and of the six products, every rank, between the states with at most
   two electrons, made from the closed formulas, against the operators on the determinants: p, d, f all, g every 5th
   product of three and four operators.
Controls (must fail): the product (a~ a+), which passes through N + 1 electrons, cut against whole; one sign of a+ changed.
Usage: python3 checks/check_cut.py (needs numpy; about 1 min)
"""
import itertools
import json
import math
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lsn  # noqa: E402

FAIL = []


def ok(msg, cond):
    print(("ok   " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAIL.append(msg)


def six(l, C, A, NA=None):
    """{(kind, ranks): elements}: every coupled product, start n, as hexpr's hxs_runtime makes them"""
    e = 2 * l; o = (1, e); out = {}
    R2 = [(s, L) for s in (0, 2) for L in range(0, 2 * e + 1, 2)]
    tri = lsn.tri
    for k in R2:
        out["CA", k] = lsn.product(o, o, k, C, A, -1)
        out["CC", k] = lsn.product(o, o, k, C, C, 1)
        out["AA", k] = lsn.product(o, o, k, A, A, -1)
        out["AC", k] = lsn.product(o, o, k, A, C, 1)          # the control: not normal-ordered
    cc = [k for k in R2 if out["CC", k]]; aa = [k for k in R2 if out["AA", k]]
    up = lambda x, y: [(s, L) for s in range(abs(x[0] - y[0]), x[0] + y[0] + 1, 2) for L in range(abs(x[1] - y[1]), x[1] + y[1] + 1, 2)]
    for k1 in cc:
        for k in up(k1, o): out["CCA", k1, k] = lsn.product(k1, o, k, out["CC", k1], A, -1)
        for k2 in aa:
            for k in up(k1, k2): out["CCAA", k1, k2, k] = lsn.product(k1, k2, k, out["CC", k1], out["AA", k2], -2)
    for k2 in aa:
        for k in up(o, k2): out["CAA", k2, k] = lsn.product(o, k2, k, C, out["AA", k2], -2)
    return out


DN = {"CA": 0, "CC": 2, "AA": -2, "AC": 0, "CCA": 1, "CAA": -1, "CCAA": 0}


DN = {"CA": 0, "CC": 2, "AA": -2, "AC": 0, "CCA": 1, "CAA": -1, "CCAA": 0}


def cut_vs_whole(l, N):
    """{kind: [elements, differences]} between states with at most N electrons"""
    T, R = lsn.shell(l, min(N + 2, 4 * l + 2))
    whole = six(l, lsn.creation(R), lsn.annihilation(l, R))
    Rc = {k: v for k, v in R.items() if k[0] <= N}
    cut = six(l, lsn.creation(Rc), lsn.annihilation(l, Rc))
    res = {}
    for key, P in whole.items():
        w = {q: v for q, v in P.items() if q[0] <= N and q[0] + DN[key[0]] <= N}
        c = cut.get(key, {})
        r = res.setdefault(key[0], [0, 0])
        r[0] += len(set(w) | set(c))
        r[1] += sum(w.get(q) != c.get(q) for q in set(w) | set(c))
    return res


print("1. cut against whole")
for l, N in ((1, 2), (2, 2), (2, 3), (3, 2)):
    res = cut_vs_whole(l, N)
    good = sum(r[0] for k, r in res.items() if k != "AC")
    bad = sum(r[1] for k, r in res.items() if k != "AC")
    ok(f"{'spdf'[l]} cut at {N}: the six products, {good} elements, {bad} differ", bad == 0 and good > 0)
    ok(f"   control: (a~ a+) differs in {res['AC'][1]} of {res['AC'][0]} elements", res["AC"][1] > 0)

print("2. at most two electrons, every l")
for l in range(0, 8):
    T, R = lsn.shell(l, 2)
    C, A = lsn.closed(l)
    lab = [t[:3] for t in T[2]] if 2 in T else []
    want = sorted([(0, 0, 0)] + [(2, 2 * (L % 2), 2 * L) for L in range(1, 2 * l + 1)])
    ok(f"l = {l}: closed formulas = recursion, labels and dimensions ({len(lab)} terms of two electrons)",
       C == lsn.creation(R) and A == lsn.annihilation(l, R) and lab == want and [t[:3] for t in T[1]] == [(1, 1, 2 * l)]
       and sum(lsn.dim(t) for t in T[2]) == (4 * l + 2) * (4 * l + 1) // 2)
for s in "pdf":
    d = json.load(open(os.path.join(ROOT, "tables", "lf", f"cfp_{s}.json"), encoding="utf8"))
    v = [x["value"] for x in d["cfp"] if x["n"] <= 2]
    ok(f"cfp_{s}: {len(v)} elements with n <= 2, all positive", len(v) > 0 and min(v) > 0)
for s in "pd":
    d = json.load(open(os.path.join(ROOT, "tables", "lf", f"shellops_{s}.json"), encoding="utf8"))
    st = {int(n): [tuple(x) for x in v] for n, v in d["states"].items()}
    ops = d["ops"]
    C, A = lsn.closed("spd".index(s))
    n = bad = 0
    for x in d["elements"]:
        if ops[x["o"]]["op"] in ("C", "A") and max(x["bra"][0], x["ket"][0]) <= 2:
            M = C if ops[x["o"]]["op"] == "C" else A
            g = M.get((x["ket"][0], tuple(x["bra"][1:4]) + (1,), tuple(x["ket"][1:4]) + (1,)))
            n += 1
            bad += g is None or lsn.Fr(x["value_ssq"]) != g
    ok(f"shellops_{s}: states n <= 2 in the order (v, 2S, 2L); {n} elements of a+, a~, {bad} differ from the closed formulas",
       all(st[k] == sorted(st[k]) for k in (0, 1, 2)) and n > 0 and bad == 0)

print("3. on determinants")
def fl(x): return math.copysign(math.sqrt(abs(x)), x)


_c = {}
def CG(a, b, c):
    """<a ma b mb|c mc> as an array, doubled momenta, component i has m = j - i; from J- on the highest state"""
    if (a, b, c) in _c: return _c[a, b, c]
    out = np.zeros((a + 1, b + 1, c + 1))
    if lsn.tri(a, b, c):
        h = (a + b - c) // 2; low = lambda j, i: math.sqrt((i + 1) * (j - i))
        x = np.zeros((a + 1, b + 1)); x[0, h] = 1
        for i in range(h):            # J+ kills the highest state
            x[i + 1, h - i - 1] = -x[i, h - i] * low(b, h - i - 1) / low(a, i)
        x /= np.linalg.norm(x) * np.sign(x[0, h]); out[:, :, 0] = x
        for k in range(c):
            y = np.zeros_like(x)
            for i in range(a + 1):
                for j in range(b + 1):
                    if i < a: y[i + 1, j] += low(a, i) * x[i, j]
                    if j < b: y[i, j + 1] += low(b, j) * x[i, j]
            x = y / low(c, k); out[:, :, k + 1] = x
    _c[a, b, c] = out
    return out


def run(l, every=1, sign=None):
    e = 2 * l; m = e + 1; N = 2 * m                     # orbital u = t + m s
    dets = {0: [()], 1: [(u,) for u in range(N)], 2: list(itertools.combinations(range(N), 2))}
    ix = {n: {d: i for i, d in enumerate(D)} for n, D in dets.items()}
    cr = np.zeros((N, 2), object)
    for n in (0, 1):
        for u in range(N):
            M = np.zeros((len(dets[n + 1]), len(dets[n])))
            for j, d in enumerate(dets[n]):
                if u not in d: M[ix[n + 1][tuple(sorted(d + (u,)))], j] = (-1) ** sum(x < u for x in d)
            cr[u, n] = M
    C1 = {n: np.array([[cr[t + m * s, n] for s in (0, 1)] for t in range(m)]) for n in (0, 1)}                        # [t, s, bra, ket]
    A1 = {n: np.array([[(-1) ** (t + s) * cr[(e - t) + m * (1 - s), n - 1].T for s in (0, 1)] for t in range(m)]) for n in (1, 2)}

    def cpl(kx, ky, k, X, Y):                           # every component (t, s)
        return np.einsum("acx,bdy,abij,cdjk->xyik", CG(kx[1], ky[1], k[1]), CG(kx[0], ky[0], k[0]), X, Y, optimize=True).transpose(0, 1, 2, 3)
    C, A = lsn.closed(l); T = lsn.shell(l, 2)[0]; o = (1, e)
    if sign:                                            # the control: one element of a+ with the wrong sign
        C = dict(C); C[sign] = -C[sign]
    # states from a+ itself: |p> = (1/sqrt 2) (a+ a+)^p |0>
    psi = {0: {T[0][0]: np.ones((1, 1, 1))}, 1: {T[1][0]: C1[0][:, :, :, 0]}}
    psi[2] = {t: cpl(o, o, t[1:3], C1[1], C1[0])[:, :, :, 0] / math.sqrt(2) for t in T[2]}
    G = np.concatenate([p.reshape(-1, len(dets[2])) for p in psi[2].values()])
    assert G.shape[0] == len(dets[2]) and abs(G @ G.T - np.eye(len(G))).max() < 1e-12
    S = six(l, C, A)
    S = {k: v for i, (k, v) in enumerate(S.items()) if k[0] != "AC" and (k[0] in ("CA", "CC", "AA") or i % every == 0)}
    S["C", o] = C; S["A", o] = A
    memo, worst, cnt, flip = {}, 0.0, 0, 0.0

    def op(key, n):
        if (key, n) not in memo:
            w, k = key[0], key[-1]
            memo[key, n] = {"C": lambda: C1[n], "A": lambda: A1[n], "CC": lambda: cpl(o, o, k, C1[n + 1], C1[n]),
                            "AA": lambda: cpl(o, o, k, A1[n - 1], A1[n]), "CA": lambda: cpl(o, o, k, C1[n - 1], A1[n]),
                            "CCA": lambda: cpl(key[1], o, k, op(("CC", key[1]), n - 1), A1[n]),
                            "CAA": lambda: cpl(o, key[1], k, C1[n - 2], op(("AA", key[1]), n)),
                            "CCAA": lambda: cpl(key[1], key[2], k, op(("CC", key[1]), n - 2), op(("AA", key[2]), n))}[w]()
        return memo[key, n]
    dn = {"C": 1, "A": -1, "CA": 0, "CC": 2, "AA": -2, "CCA": 1, "CAA": -1, "CCAA": 0}
    for key, P in S.items():
        w, k = key[0], key[-1]
        for n in range(3):
            if not 0 <= n + dn[w] <= 2 or n + min(0, -w.count("A")) < 0: continue
            M = op(key, n)
            for p in T[n]:
                for c in T[n + dn[w]]:
                    r = P.get((n, c, p), 0)
                    if not (lsn.tri(k[0], p[1], c[1]) and lsn.tri(k[1], p[2], c[2])): assert not r; continue
                    z = np.einsum("xyij,abi,cdj,xca,ydb->", M, psi[n + dn[w]][c], psi[n][p], CG(k[1], p[2], c[2]), CG(k[0], p[1], c[1]), optimize=True) / lsn.dim(c)
                    worst = max(worst, abs(z - fl(r))); cnt += 1
                    flip = max(flip, abs(z + fl(r)))
    return len(dets[2]), len(S), cnt, worst



for l, every in ((1, 1), (2, 1), (3, 1), (4, 5)):
    nd, no, cnt, w = run(l, every)
    ok(f"{'spdfg'[l]}: {nd} determinants of two electrons, {no} operators, {cnt} elements, error {w:.1e}", w < 1e-11 and cnt > 0)
e = 4
_, _, cnt, w = run(2, 3, sign=(1, (2, 2, 2, 1), (1, 1, e, 1)))
ok(f"control: one sign of a+ changed in d, {cnt} elements, error {w:.2f}", w > 1e-3)

print("all checks passed" if not FAIL else f"FAILURES {len(FAIL)}")
sys.exit(1 if FAIL else 0)
