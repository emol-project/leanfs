"""The test numbers tables/lf/csfme_*.json (tools/gen_csfme.py; docs/SHELL_ENGINE.md, section 13) against determinants.
Standard library only.

The files are read as another program would read them; none of the formulas for matrix elements (step factors, chains,
shell tables) is used. For every file:
 1. the CSFs, rebuilt from their labels on determinants, are orthonormal, and their number is the multiplicity of
    (Gamma, S) among the determinants (by characters); no label is listed twice;
 2. the list "integrals" is exactly one representative for every class of reduced integrals under the symmetries of
    section 5, without those that vanish;
 3. every coefficient: for each representative the orbital integrals h_pq, (pq|rs) with this reduced integral 1 (and
    its images under the symmetries) and all others 0, the Hamiltonian of these integrals on the determinants, and
    its matrix element between every pair of CSFs = the coefficient in the file, zero where the file lists none
    (labels not listed and pairs not listed);
 4. "value_ssq" = "value"; "H" of every pair = the matrix element on determinants with the values of "integrals";
 5. <Psi|H|Phi> = <Phi|H|Psi> coefficient by coefficient; "npairs".
Controls: a sign of a coefficient changed, a pair left out, two CSFs with the same shell states exchanged, the exchange
sign s(ga, gb, kappa) of the integrals left out: each must fail.
Usage: python checks/check_csfme.py
"""
import copy
import glob
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lftab as L  # noqa: E402
import lfshell as S  # noqa: E402
import check_shell_ham as H  # noqa: E402  (only count_states: characters)

TOL = 1e-9
FILES = 6


def images(sp, rep, signs=True):
    """{ordered label: sign} of the class of X^kappa(ab; cd); None if the integral is zero."""
    a, b, c, d, k = rep
    g = sp.gam
    out = {(a, b, c, d, k): 1}
    todo = list(out)
    while todo:
        x = todo.pop()
        a, b, c, d, k = x
        s1 = S.swap_sign(sp.G, g[a], g[b], k) if signs else 1
        s2 = S.swap_sign(sp.G, g[c], g[d], k) if signs else 1
        for y, s in (((b, a, c, d, k), s1), ((a, b, d, c, k), s2), ((c, d, a, b, k), 1)):
            if y not in out:
                out[y] = s * out[x]
                todo.append(y)
            elif out[y] != s * out[x]:
                return None
    return out


def operator(sp, vals, signs=True):
    """sum h_pq a+_ps a_qs + 1/2 sum (pq|rs) a+_ps a+_rt a_st a_qs with the orbital integrals of the reduced integrals
    vals = {representative: number}."""
    terms = {}

    def add(key, v):
        terms[key] = terms.get(key, 0.0) + v
    for rep, val in vals.items():
        if len(rep) == 2:
            for a, d in {rep, rep[::-1]}:
                for i in range(sp.d[a]):
                    for s in (0, 1):
                        add((("c", sp.so(a, i, s)), ("a", sp.so(d, i, s))), val)
            continue
        for (a, b, c, d, k), sign in images(sp, rep, signs).items():
            B1, B2 = sp.G.cgs(sp.gam[a], sp.gam[b], k)[0], sp.G.cgs(sp.gam[c], sp.gam[d], k)[0]
            for i, j, m, n in itertools.product(range(sp.d[a]), range(sp.d[b]), range(sp.d[c]), range(sp.d[d])):
                v = sign * val * sum(x * y for x, y in zip(B1[i * sp.d[b] + j], B2[m * sp.d[d] + n]))
                if abs(v) < 1e-14:
                    continue
                for s, t in itertools.product((0, 1), repeat=2):
                    add((("c", sp.so(a, i, s)), ("c", sp.so(c, m, t)), ("a", sp.so(d, n, t)), ("a", sp.so(b, j, s))),
                        0.5 * v)
    return S.Op(terms)


def build_csf(sp, csf):
    """The multiplet of a CSF of the file."""
    mult = None
    for k, (lab, Gam, S2) in enumerate(csf):
        st = next(m for m in S.shell_states(sp, k)[lab[0]] if list(m.label) == lab)
        if k == 0:
            assert (Gam, S2) == (st.Gam, st.S2)
            mult = st
        else:
            mult = S.couple(sp, st, mult, Gam, S2)
            assert mult is not None, "no such coupling"
    return mult


def verify(t, signs=True, only=None):
    """(list of failures, numbers)."""
    bad = []

    def check(ok, msg):
        if not ok:
            bad.append(msg)
    sp = S.Space(S.load_group(t["group"]), [x["gamma"] for x in t["shells"]])
    check([x["dim"] for x in t["shells"]] == sp.d, "dimensions")
    # 2. the representatives
    num = {tuple(r[:-1]): r[-1] for r in t["integrals"]["h"] + t["integrals"]["X"]}
    R = range(sp.N)
    classes, seen = 0, set()
    for lab in ((a, b, c, d, k) for a in R for b in R for c in R for d in R
                for k in sp.G.products(sp.gam[a], sp.gam[b]) if k in sp.G.products(sp.gam[c], sp.gam[d])):
        im = images(sp, lab)
        if im is None:
            check(lab not in num, f"{lab} is zero")
        elif lab not in seen:
            seen |= set(im)
            classes += 1
            check(sum(y in num for y in im) == 1, f"one representative of {lab}")
    for a in R:
        for d in range(a + 1):
            check(((a, d) in num) == (sp.gam[a] == sp.gam[d]) and (a == d or (d, a) not in num), f"h {(a, d)}")
    check(len(num) == len(t["integrals"]["h"]) + len(t["integrals"]["X"]) and
          len(t["integrals"]["X"]) == classes, "the list of representatives")
    for r in num:
        check(len(r) == 2 and r[0] >= r[1] or
              len(r) == 5 and r[0] >= r[1] and r[2] >= r[3] and r[:2] >= r[2:4], f"form of {r}")
    ops = {r: operator(sp, {r: 1.0}, signs) for r in num}
    full = operator(sp, num, signs)
    worst, ncoef, nzero, used, npair = 0.0, 0, 0, set(), 0
    for sec in t["sectors"] if only is None else [t["sectors"][only]]:
        n, Gam, S2 = sec["n"], sec["Gamma"], sec["2S"]
        name = (n, Gam, S2)
        cs = sec["csfs"]
        vec = []
        for c in cs:
            m = build_csf(sp, c)
            check((m.n, m.Gam, m.S2) == name, f"labels of a CSF {name}")
            vec.append(m.comps[(0, S2)])
        N = len(cs)
        check(all(abs(S.dot(vec[i], vec[j]) - (i == j)) < TOL for i in range(N) for j in range(N)),
              f"orthonormal {name}")
        check(N == H.count_states(sp, n).get((Gam, S2), 0), f"number of CSFs {name}")
        check(sec["npairs"] == N * N, "npairs")
        coef, val = {}, {}
        for p in sec["pairs"]:
            i, j = p["bra"], p["ket"]
            check((i, j) not in val, "a pair listed twice")
            val[(i, j)] = p["H"]
            check(bool(p["h"] or p["X"]), "a pair without coefficients")
            for r in p["h"] + p["X"]:
                rep = tuple(r[:-2])
                check(rep in num and (i, j, rep) not in coef and r[-2] != 0, f"label {rep}")
                check(abs(L.ssq_value(r[-1]) - r[-2]) < 1e-12, f"exact {r}")
                coef[(i, j, rep)] = r[-2]
                used.add(rep)
        for (i, j, rep), v in coef.items():
            check(abs(coef.get((j, i, rep), 0.0) - v) < 1e-12, f"symmetric {name} {i} {j} {rep}")
        # 3, 4
        for j in range(N):
            for rep, op in list(ops.items()) + [(None, full)]:
                img = op.apply(vec[j])
                for i in range(N):
                    v = S.dot(vec[i], img)
                    f = coef.get((i, j, rep), 0.0) if rep else val.get((i, j), 0.0)
                    worst = max(worst, abs(v - f))
                    check(abs(v - f) < TOL, f"{name} <{i}|{j}> {rep}: {f}, determinants {v}")
                    if rep:
                        ncoef += f != 0.0
                        nzero += f == 0.0
        npair += N * N
    return bad, (npair, ncoef, nzero, len(used), len(num), worst)


def main():
    fail = 0
    files = sorted(glob.glob(os.path.join(ROOT, "tables", "lf", "csfme_*.json")))
    print("== the test numbers csfme_*.json against determinants, coefficient by coefficient")
    tabs = {}
    for p in files:
        t = tabs[os.path.basename(p)] = L.load(p)
        bad, (npair, ncoef, nzero, used, nrep, worst) = verify(t)
        print(f"  {os.path.basename(p)}: {npair} pairs, {ncoef} coefficients and {nzero} zeros, "
              f"{used} of {nrep} integrals occur, largest difference {worst:.1e}", flush=True)
        for m in bad[:5]:
            print("  FAIL", m)
        fail += len(bad)
    if len(files) != FILES:
        print(f"  FAIL {len(files)} files, expected {FILES}")
        fail += 1
    # controls
    base = tabs["csfme_Cinfv_Sigma+_Pi_Sigma+_Pi.json"]

    def control(msg, change, signs=True):
        nonlocal fail
        t = copy.deepcopy(base)
        change(t)
        try:
            ok = not verify(t, signs, only=0)[0]
        except AssertionError:
            ok = False
        print(f"  control, {msg}: {'PASSES (wrong)' if ok else 'fails, as it must'}")
        fail += ok

    def flip(t):
        r = t["sectors"][0]["pairs"][3]["X"][0]
        r[-2], r[-1] = -r[-2], r[-1][1:] if r[-1].startswith("-") else "-" + r[-1]

    def drop(t):
        t["sectors"][0]["pairs"].pop(3)

    def exchange(t):
        cs = t["sectors"][0]["csfs"]
        i, j = next((i, j) for i in range(len(cs)) for j in range(i) if [x[0] for x in cs[i]] == [x[0] for x in cs[j]])
        cs[i], cs[j] = cs[j], cs[i]
    control("a sign of one coefficient", flip)
    control("one pair left out", drop)
    control("two CSFs with the same shell states exchanged", exchange)
    control("X(ba; cd) = X(ab; cd) without the exchange sign", lambda t: None, signs=False)
    print(f"FAILURES {fail}")
    return 1 if fail else 0


if __name__ == "__main__":
    sys.exit(main())
