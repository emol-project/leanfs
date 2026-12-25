#!/usr/bin/env python3
"""The p shell of LS coupling: tables/lf/cfp_p.json and shellops_p.json on determinants (hexpr R36, item 3;
docs/SHELL_ENGINE.md, section 23; tools/gen_lsp.py; kernel certificates TabShSO3P, TabOpsSO3P).

1. cfp_p: the sum over the parents of R_cfp^2 is n (2S + 1)(2L + 1); the states built from R = R_cfp / sqrt((2S+1)(2L+1))
   on the 64 determinants of the orbitals |1 m> x spin are orthonormal, as many as the determinants, and every component
   of a+_(m s) has the matrix elements <1 m L' ML'|L ML> <1/2 s S' MS'|S MS> R.
2. shellops_p: every component of every operator (a+, a~ with a~_(m s) = (-1)^(1 - m + 1/2 - s) a_(-m,-s), the coupled
   products of two, X on the left) built on determinants has between these states the matrix elements
   <kL muL L' ML'|L ML> <kS muS S' MS'|S MS> R with the numbers of the table, every zero included.
3. The inputs of the certificate (tools/lsp_lean/): the couplings of SO3.json are B^t of the real basis t = i^(l mod 2) r,
   real (D x D -> D times sqrt7); the cfp of shell_SO3_P.json are (-1)^(1 + L0 - L) (-1)^(1/2 + S0 - S) R; the numbers of
   shellops_SO3_P.json are those of shellops_p.json (R / sqrt7 for orbital rank 2 between two D terms).
Controls (must fail): one changed sign in cfp_p; one changed sign in shellops_p.  Needs numpy.
"""
import cmath
import itertools
import json
import math
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
from gen_shellops_j import cg  # noqa: E402

FAIL = []
LF = os.path.join(ROOT, "tables", "lf")
INP = os.path.join(ROOT, "tools", "lsp_lean")


def ok(msg, cond):
    print(("ok   " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAIL.append(msg)


def load(p):
    with open(p, encoding="utf-8") as fh:
        return json.load(fh)


def ssq(s):
    from fractions import Fraction as Fr
    x = Fr(s)
    return math.copysign(math.sqrt(abs(x)), x)


def dim(t):
    return (t[1] + 1) * (t[2] + 1)


memo = {}


def Cg(k, jp, jc):
    """<k t, jp mp|jc mc> as [t, mc, mp], doubled, counts from the top"""
    if (k, jp, jc) not in memo:
        memo[k, jp, jc] = np.array([[[cg(k, jp, (k + jp - jc) // 2, t, mp, mc) if (k + jp - jc) % 2 == 0 and
                                      abs(k - jp) <= jc <= k + jp else 0.0 for mp in range(jp + 1)]
                                     for mc in range(jc + 1)] for t in range(k + 1)], dtype=float)
    return memo[k, jp, jc]


M = 6           # orbitals u = t + 3 t', t = 1 - m, t' = 1/2 - s
DET = [[sum(1 << i for i in c) for c in itertools.combinations(range(M), n)] for n in range(M + 1)]
IX = [{d: i for i, d in enumerate(x)} for x in DET]


def cre(u, n):
    A = np.zeros((len(DET[n + 1]), len(DET[n])))
    for i, d in enumerate(DET[n]):
        if not d >> u & 1:
            A[IX[n + 1][d | 1 << u], i] = (-1) ** bin(d & ((1 << u) - 1)).count("1")
    return A


CR = {(u, n): cre(u, n) for u in range(M) for n in range(M)}


def offs(ts):
    o, k = {}, 0
    for t in ts:
        o[t] = k
        k += dim(t)
    return o, k


def element(k, X, n, n1, T, comp):
    """the matrix of the component comp = (t, t') of the operator X (ranks k = (2S, 2L)) from n to n1 electrons;
    X: {(n, bra, ket): value}, the components counted from the top, L before S in the product basis"""
    (oc, dc), (op, dp) = offs(T[n1]), offs(T[n])
    Mx = np.zeros((dc, dp))
    for (n0, c, p), x in X.items():
        if n0 == n:
            Mx[oc[c]:oc[c] + dim(c), op[p]:op[p] + dim(p)] += x * np.kron(Cg(k[1], p[2], c[2])[comp[0]],
                                                                           Cg(k[0], p[1], c[1])[comp[1]])
    return Mx


def states(T, A):
    """psi[n]: columns the states (terms in order, components (ML, MS), ML outer) on the determinants; errors"""
    psi, e1, e2 = [np.ones((1, 1))], 0.0, 0.0
    for n in range(M):
        el = [element((1, 2), A, n, n + 1, T, (u % 3, u // 3)) for u in range(M)]
        im = [CR[u, n] @ psi[n] for u in range(M)]
        new = sum(a @ b.T for a, b in zip(im, el)) / (n + 1)
        if new.shape[0] != new.shape[1]:
            return psi, 9.0, 9.0
        e1 = max(e1, abs(new.T @ new - np.eye(new.shape[1])).max())
        e2 = max(e2, max(abs(a - new @ b).max() for a, b in zip(im, el)))
        psi.append(new)
    return psi, e1, e2


def one(x, t, s, n, psi):
    """the matrix of a+_(t s) (x = C) or a~_(t s) (x = A) from n electrons between the states"""
    if x == "C":
        return psi[n + 1].T @ CR[t + 3 * s, n] @ psi[n]
    return (-1) ** (t + s) * (psi[n - 1].T @ CR[(2 - t) + 3 * (1 - s), n - 1].T @ psi[n])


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


def run(cfp, ops, quiet=False):
    T = {int(n): [tuple(s) for s in v] for n, v in cfp["states"].items()}
    A = {}
    norm = {}
    for c in cfp["cfp"]:
        ch, pa = tuple(c["child"]), tuple(c["parent"])
        A[c["n"] - 1, ch, pa] = c["value"] / math.sqrt(dim(ch))
        norm[c["n"], ch] = norm.get((c["n"], ch), 0) + c["value"] ** 2
    nerr = max(abs(v - n * dim(c)) for (n, c), v in norm.items())
    psi, e1, e2 = states(T, A)
    werr, cnt = 0.0, 0
    if e1 < 1e-9 and e2 < 1e-9:
        o1 = (1, 2)
        for o, op in enumerate(ops["ops"]):
            X = {}
            for e in ops["elements"]:
                if e["o"] == o:
                    X[e["ket"][0], tuple(e["bra"][1:]), tuple(e["ket"][1:])] = e["value"]
            k, dn = (op["2kS"], op["2kL"]), op["dn"]
            for n in range(M + 1):
                n1 = n + dn
                if not 0 <= n1 <= M:
                    continue
                for comp in itertools.product(range(k[1] + 1), range(k[0] + 1)):
                    if op["op"] in ("C", "A"):
                        if (op["op"] == "C" and n == M) or (op["op"] == "A" and n == 0):
                            continue
                        Mx = one(op["op"], comp[0], comp[1], n, psi)
                    else:
                        x, y = op["op"]
                        ny = n + (1 if y == "C" else -1)
                        if not 0 <= ny <= M:
                            continue
                        Mx = couple(o1, o1, k, lambda a, b: one(x, a, b, ny, psi), lambda a, b: one(y, a, b, n, psi), comp)
                    if np.isscalar(Mx):
                        continue
                    werr = max(werr, abs(Mx - element(k, X, n, n1, T, comp)).max())
                cnt += sum(1 for q in X if q[0] == n)
    return nerr, e1, e2, werr, cnt


def main():
    cfp, ops = load(os.path.join(LF, "cfp_p.json")), load(os.path.join(LF, "shellops_p.json"))
    nerr, e1, e2, werr, cnt = run(cfp, ops)
    ok(f"1. cfp_p: sums of squares {nerr:.1e}; 64 states orthonormal {e1:.1e}; every component of a+ {e2:.1e}",
       max(nerr, e1, e2) < 1e-11)
    ok(f"2. shellops_p: {len(ops['ops'])} operators, {cnt} elements, every component on determinants: {werr:.1e}",
       werr < 1e-11 and cnt == len(ops["elements"]))
    exact = max(abs(ssq(e["value_ssq"]) - e["value"]) for e in ops["elements"] + cfp["cfp"])
    ok(f"2. the exact squares agree with the decimals: {exact:.1e}", exact < 1e-12)

    # 3. the inputs of the certificate
    import gen_lsp
    grp = load(os.path.join(INP, "SO3.json"))
    w = 0.0
    for c in grp["couplings"]:
        ix = {"S": 0, "P": 1, "D": 2}
        x, y, z = ix[c["x"]], ix[c["y"]], ix[c["z"]]
        B = np.array(gen_lsp.Bt(x, y, z)) * (math.sqrt(7) if (x, y, z) == (2, 2, 2) else 1)
        w = max(w, abs(np.array(c["cg"][0], dtype=float) - B).max())
    ok(f"3. SO3.json: the couplings B^t of the real basis ({len(grp['couplings'])}): {w:.1e}", w < 1e-14)
    sh, so = load(os.path.join(INP, "shell_SO3_P.json")), load(os.path.join(INP, "shellops_SO3_P.json"))
    L = {"S": 0, "P": 2, "D": 4}
    ref = {(c["n"], tuple(c["child"]), tuple(c["parent"])): c["value"] / math.sqrt(dim(c["child"])) for c in cfp["cfp"]}
    w = 0.0
    for c in sh["cfp"]:
        ch, pa = c["child"], c["parent"]
        r = ref[c["n"], (ch[0], ch[1], L[ch[2]]), (pa[0], pa[1], L[pa[2]])]
        sg = (-1) ** ((2 + L[pa[2]] - L[ch[2]]) // 2 + (1 + pa[1] - ch[1]) // 2)
        w = max(w, abs(c["value"] - sg * r))
    ok(f"3. shell_SO3_P.json: the cfp in the convention of TabShell, {len(sh['cfp'])}: {w:.1e}",
       w < 1e-12 and len(sh["cfp"]) == len(cfp["cfp"]))
    refo = {(e["o"], tuple(e["bra"]), tuple(e["ket"])): e["value"] for e in ops["elements"]}
    w = 0.0
    for e in so["elements"]:
        b, k = e["bra"], e["ket"]
        key = (e["o"], (b[0], b[1], b[2], L[b[3]]), (k[0], k[1], k[2], L[k[3]]))
        f = math.sqrt(7) if ops["ops"][e["o"]]["2kL"] == 4 and b[3] == "D" and k[3] == "D" else 1
        w = max(w, abs(e["value"] * f - refo[key]))
    ok(f"3. shellops_SO3_P.json: the numbers of shellops_p ({len(so['elements'])}): {w:.1e}",
       w < 1e-12 and len(so["elements"]) == len(ops["elements"]))

    # controls
    bad = json.loads(json.dumps(cfp))
    i = next(i for i, c in enumerate(bad["cfp"]) if c["n"] == 3 and c["child"][1] == 1)
    bad["cfp"][i]["value"] = -bad["cfp"][i]["value"]
    _, e1, e2, _, _ = run(bad, ops)
    ok(f"control: one changed sign in cfp_p fails ({max(e1, e2):.2f})", max(e1, e2) > 1e-3)
    bad = json.loads(json.dumps(ops))
    i = next(i for i, e in enumerate(bad["elements"]) if bad["ops"][e["o"]]["op"] == "CA" and e["ket"][0] == 3)
    bad["elements"][i]["value"] = -bad["elements"][i]["value"]
    _, _, _, werr, _ = run(cfp, bad)
    ok(f"control: one changed sign in shellops_p fails ({werr:.2f})", werr > 1e-3)

    print("all checks passed" if not FAIL else f"FAILURES {len(FAIL)}")
    sys.exit(1 if FAIL else 0)


if __name__ == "__main__":
    main()
