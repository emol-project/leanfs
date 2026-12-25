#!/usr/bin/env python3
"""The p shell of LS coupling: tables and kernel certificate (hexpr R36, item 3; docs/SHELL_ENGINE.md, section 23).

    python tools/gen_lsp.py            # the tables and the inputs of the certificate
    python tools/gen_lsp.py --lean     # also the Lean modules

Standard library only, deterministic. The numbers are those of tools/lsn.py (signs included), shell(1).

Tables (tables/lf/):
  * cfp_p.json (kind "cfp", as cfp_d.json): R_cfp = sqrt((2S + 1)(2L + 1)) R.
  * shellops_p.json (kind "shellops_ls"): R of a+, a~ and of all their coupled products of two, operator on the left:
      <S MS L ML| T^(kS kL)_(muS muL) |S' MS' L' ML'> = <kL muL L' ML'|L ML> <kS muS S' MS'|S MS> R,
    a+ the tensor (1/2, l), a~_(m s) = (-1)^(l - m + 1/2 - s) a_(-m, -s), (X Y)^(kS kL) with the standard
    Clebsch-Gordan coefficients, X on the left (LeanFS.RacahGeneral.Acts2.comp).

The certificate. In the basis t = i^(l mod 2) r (r the real harmonics, order m = 0, 1c, 1s, 2c, 2s) every irrep of
SO(3) is fixed by time reversal, so (LeanFS/RealBasis.lean) the couplings B^t are real and the space part of a~ is a
component by component (tld_fix): the p shell is then a shell of the kind of the point groups (LeanFS/TabShell.lean,
TabOps.lean), with the "group" SO3 restricted to L <= 2 and its couplings B^t. Written to tools/lsp_lean/:
  SO3.json (irreps S, P, D and the couplings B^t; D x D -> D stored times sqrt7, since sqrt7 is not in the field
  Z[sqrt2, sqrt3, sqrt5, i]), shell_SO3_P.json (the cfp in the convention of TabShell: parent
  first, R_TabShell = (-1)^(1 + L0 - L) (-1)^(1/2 + S0 - S) R), shellops_SO3_P.json (the numbers R of shellops_p.json; R / sqrt7 for the operators
  of orbital rank 2 between two D terms, so that the products B R are unchanged).
With --lean: LeanFS/TabSO3Data.lean (the couplings), and by tools/gen_lean_shell.py, tools/gen_lean_ops.py the modules
TabShSO3P.lean (the states, `main`) and TabOpsSO3P.lean (every operator, the Wigner-Eckart form with R).
"""
import cmath
import json
import math
import os
import subprocess
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import lsn  # noqa: E402
from gen_shellops_j import cg as cgR  # noqa: E402

LF = os.path.join(ROOT, "tables", "lf")
INP = os.path.join(HERE, "lsp_lean")
LBL = ["S", "P", "D"]
L_SHELL = 1


def root(x):
    return math.copysign(math.sqrt(abs(x)), x)


def ssq(x):
    return str(x)


def cg(l1, m1, l2, m2, L, M):
    if m1 + m2 != M or abs(M) > L or not abs(l1 - l2) <= L <= l1 + l2:
        return 0.0
    return cgR(2 * l1, 2 * l2, l1 + l2 - L, l1 - m1, l2 - m2, L - M)


def U(l):
    """columns: the components of t = i^(l mod 2) r, order m = 0, 1c, 1s, ..., as {m: coefficient of |l m>}"""
    ph = 1j if l % 2 else 1
    cols = [{0: ph}]
    for m in range(1, l + 1):
        cols.append({-m: ph / math.sqrt(2), m: ph * (-1) ** m / math.sqrt(2)})
        cols.append({-m: ph * 1j / math.sqrt(2), m: -ph * 1j * (-1) ** m / math.sqrt(2)})
    return cols


def Bt(l1, l2, L):
    """B^t[(a, b), c] = sum conj(U1) conj(U2) <l1 m1 l2 m2|L M> U, real (rows a (2 l2 + 1) + b)"""
    U1, U2, U3 = U(l1), U(l2), U(L)
    out = []
    for u1 in U1:
        for u2 in U2:
            row = []
            for u3 in U3:
                s = sum(x1.conjugate() * x2.conjugate() * cg(l1, m1, l2, m2, L, m1 + m2) * u3.get(m1 + m2, 0)
                        for m1, x1 in u1.items() for m2, x2 in u2.items())
                assert abs(s.imag) < 1e-14
                row.append(0.0 if abs(s.real) < 1e-15 else s.real)
            out.append(row)
    return out


def ops_of(l):
    """[(name, (2kS, 2kL), dn, {(n, c, p): signed square})], every operator not identically zero"""
    terms, R = lsn.shell(l)
    e = 2 * l
    C, A = lsn.creation(R), lsn.annihilation(l, R)
    out = [("C", (1, e), 1, C), ("A", (1, e), -1, A)]
    for nm, X, Y, dy, dn in (("CA", C, A, -1, 0), ("CC", C, C, 1, 2), ("AA", A, A, -1, -2)):
        for kS in (0, 2):
            for kL in range(0, 2 * e + 1, 2):
                P = lsn.product((1, e), (1, e), (kS, kL), X, Y, dy)
                if P:
                    out.append((nm, (kS, kL), dn, P))
    return terms, R, out


def tables(l=L_SHELL):
    terms, R, ops = ops_of(l)
    N = 4 * l + 2
    states = {str(n): [list(c[:3]) for c in terms[n]] for n in range(N + 1)}
    for n in range(N + 1):
        assert all(c[3] == 1 for c in terms[n]), "alpha"
    cfp = []
    for (n, c, p), x in sorted(R.items()):
        v = x * lsn.dim(c)
        cfp.append({"n": n, "child": list(c[:3]), "parent": list(p[:3]), "value": root(v), "value_ssq": ssq(v)})
    conv = (f"The atomic shell p^n of LS coupling (hexpr R36, item 3): tables/lf/cfp_p.json (kind \"cfp\") and "
            "tables/lf/shellops_p.json (kind \"shellops_ls\"), tools/gen_lsp.py from tools/lsn.py (shell(1); the signs of "
            "lsn.py). Labels [v, 2S, 2L]: seniority, doubled S, doubled L; (S, L) fixes every term of p^n.\n"
            "Normalization. shellops_p has R: <S MS L ML| T^(kS kL)_(muS muL) |S' MS' L' ML'> = "
            "<kL muL L' ML'|L ML> <kS muS S' MS'|S MS> R (docs/SHELL_ENGINE.md, section 23; the operator first in both "
            "Clebsch-Gordan coefficients). cfp_p has R_cfp = sqrt((2S + 1)(2L + 1)) R of a+, as cfp_d.json; the sum over the "
            "parents of R_cfp^2 is n (2S + 1)(2L + 1).\n"
            "Operators: C = a+ (ranks 1/2, l), A = a~ with a~_(m s) = (-1)^(l - m + 1/2 - s) a_(-m, -s), and the coupled "
            "products CA, CC, AA of two, X on the left, (X Y)^(kS kL)_(muS muL) = sum <kSX muSX kSY muSY|kS muS> "
            "<kLX muLX kLY muLY|kL muL> X Y (standard Clebsch-Gordan coefficients); ranks doubled, '2kS', '2kL'. "
            "Operators that vanish identically are left out.\n"
            "Kernel certificate: LeanFS/TabShSO3P.lean (the states, from the matrices of a+), TabOpsSO3P.lean (every "
            "operator of this table, every component, between these states: the numbers R), in the basis "
            "t = i^(l mod 2) r of the real harmonics (LeanFS/RealBasis.lean), where the coupling B^t is real and the "
            "reduced elements are those of the standard basis. Every number is exact (value_ssq = sign times the square).")
    cfp_t = {"format": "leanfs-table/1", "kind": "cfp", "name": "p shell",
             "description": "Reduced elements of a+ in the shell p^n (n = 0..6), R_cfp = sqrt((2S+1)(2L+1)) R; labels "
                            "[v, 2S, 2L]; see the convention",
             "convention": conv, "generator": "tools/gen_lsp.py", "lean": ["RealBasis", "TabShSO3P", "TabOpsSO3P"],
             "shell": {"group": "SO(3) x SU(2)", "l": l, "s": "1/2"}, "labels": ["v", "2S", "2L"], "states": states,
             "cfp": cfp}
    els, olist = [], []
    for o, (nm, (kS, kL), dn, X) in enumerate(ops):
        olist.append({"op": nm, "inner": [], "2kS": kS, "2kL": kL, "dn": dn})
        for (n, c, p), x in sorted(X.items()):
            els.append({"o": o, "bra": [n + dn] + list(c[:3]), "ket": [n] + list(p[:3]),
                        "value": root(x), "value_ssq": ssq(x)})
    ops_t = {"format": "leanfs-table/1", "kind": "shellops_ls", "name": "p shell operators",
             "description": "reduced elements of a+, a~ and their coupled products of two inside the shell p^n "
                            "(n = 0..6); operator on the left; values R",
             "convention": conv, "generator": "tools/gen_lsp.py", "contract": "shell-contract/1",
             "lean": ["RealBasis", "LSPair", "TabShSO3P", "TabOpsSO3P"],
             "shell": {"group": "SO(3) x SU(2)", "l": l, "s": "1/2", "cfp": "cfp_p.json"},
             "labels": ["v", "2S", "2L"], "states": states, "ops": olist, "elements": els}
    return terms, R, ops, cfp_t, ops_t


def lean_inputs(terms, R, ops, l=L_SHELL):
    """the inputs of gen_lean_shell / gen_lean_ops: the 'group' SO3 (L <= 2l) in the basis t"""
    Lmax = 2 * l
    irreps = [{"label": LBL[L], "dim": 2 * L + 1} for L in range(Lmax + 1)]
    cpl = []
    for x in range(Lmax + 1):
        for y in range(Lmax + 1):
            for z in range(abs(x - y), min(x + y, Lmax) + 1):
                B = Bt(x, y, z)
                if (x, y, z) == (2, 2, 2):     # sqrt(2/7), ...: stored times sqrt7, in the field
                    B = [[v * math.sqrt(7) for v in row] for row in B]
                cpl.append({"x": LBL[x], "y": LBL[y], "z": LBL[z], "cg": [B]})
    grp = {"format": "leanfs-table/1", "kind": "group-input",
           "description": "SO(3) restricted to L <= 2 in the basis t = i^(L mod 2) r (tools/gen_lsp.py); only the "
                          "couplings B^t; an input of the certificate, not a table",
           "irreps": irreps, "couplings": cpl}
    N = 4 * l + 2

    def st(c):
        return [c[0], c[1], LBL[c[2] // 2], 0]
    states = {str(n): [st(c) for c in terms[n]] for n in range(N + 1)}
    cfp = []
    for (n, c, p), x in sorted(R.items()):
        sg = (-1) ** ((2 + p[2] - c[2]) // 2 + (1 + p[1] - c[1]) // 2)
        cfp.append({"n": n, "child": st(c), "parent": st(p), "r": 0, "value": sg * root(x), "value_ssq": ssq(sg * x)})
    shell = {"format": "leanfs-table/1", "kind": "cfp", "name": "SO3 P shell (input)",
             "description": "the p shell in the basis t, cfp in the convention of LeanFS/TabShell.lean (parent first)",
             "shell": {"group": "SO3", "table": "SO3.json", "orbital": "P", "dim": 3, "spin": "1/2"},
             "labels": ["v", "2S", "Gamma", "tau"], "states": states, "cfp": cfp}
    olist, els = [], []
    for o, (nm, (kS, kL), dn, X) in enumerate(ops):
        olist.append({"op": nm, "inner": [], "kappa": LBL[kL // 2], "2k": kS, "dn": dn})
        for (n, c, p), x in sorted(X.items()):
            if kL == 4 and c[2] == 4 and p[2] == 4:      # with the coupling D x D -> D times sqrt7
                x = x / 7
            els.append({"o": o, "bra": [n + dn] + st(c), "ket": [n] + st(p), "value": root(x), "value_ssq": ssq(x)})
    sops = {"format": "leanfs-table/1", "kind": "shellops", "name": "SO3 P shell operators (input)",
            "shell": shell["shell"], "labels": shell["labels"], "states": states, "ops": olist, "elements": els,
            "checks": {"reconstruction_max_error": 0.0}}
    return grp, shell, sops


def dump(path, obj):
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(obj, fh, indent=1, ensure_ascii=False)
        fh.write("\n")


def lean_group(grp):
    """LeanFS/TabSO3Data.lean: the couplings B^t in Z[sqrt2, sqrt3, sqrt5, i]"""
    import gen_lean_tabq as G
    G.set_field("Q")
    ix = {r["label"]: i for i, r in enumerate(grp["irreps"])}
    dim = {r["label"]: r["dim"] for r in grp["irreps"]}
    mats = []
    for c in grp["couplings"]:
        B = G.rmat(c["cg"][0])
        G.need(G.close(B, c["cg"][0]), "a coupling: recognition")
        mats.append((c, B))
    S = 1
    for _, B in mats:
        for row in B:
            for v in row:
                for q in v.v.values():
                    S = S * q.denominator // math.gcd(S, q.denominator)
    out = ["import LeanFS.TabCertQ", "", "/-!", "# The couplings of SO(3), L <= 2, in the real basis t (generated)", "",
           "Generated by `tools/gen_lsp.py --lean`; do not edit. Irreps `0` = S, `1` = P, `2` = D; dimensions [1, 3, 5],",
           "components in the order `m = 0, 1c, 1s, 2c, 2s` of `t = i^(L mod 2) r`, `r` the real harmonics (Condon–Shortley).",
           f"Every matrix is stored times the scale `{S}`; `c<x>_<y>_<z>` is the coupling `x ⊗ y → z`,",
           "`B^t[(a, b), c] = ∑ conj(U_x) conj(U_y) ⟨l_x m_x l_y m_y|L M⟩ U_z` (rows `a * dim y + b`), real",
           "(`c2_2_2` is `√7` times it: `√7` is not in the field; `TabOpsSO3P` has `R / √7` with it)",
           "(`RacahGeneral.coup_real`). The input of `TabShSO3P` and `TabOpsSO3P`; checked in `checks/check_lsp.py`.", "-/", "",
           "namespace TabCertQ.SO3", "", "open TabCertQ", ""]
    for c, B in mats:
        x, y, z = ix[c["x"]], ix[c["y"]], ix[c["z"]]
        out += [f"/-- {c['x']} ⊗ {c['y']} → {c['z']}, times {S}. -/",
                f"def c{x}_{y}_{z} : MV {dim[c['x']] * dim[c['y']]} {dim[c['z']]} := {G.wmat(B, S)}", ""]
    out += ["end TabCertQ.SO3", ""]
    with open(os.path.join(ROOT, "LeanFS", "TabSO3Data.lean"), "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(out))
    return S


def slice_ops(path, only=None):
    """Rewrite the checks of TabOpsSO3P.lean in slices (LeanFS/TabOpsSplit.lean): one theorem for every component
    q, t and number of electrons n; the kernel's caches stay small. only: the operators to keep (a test)."""
    import re
    with open(path, encoding="utf-8") as fh:
        s = fh.read()
    ops = dict((int(o), t) for o, t in re.findall(r"(?m)^def op(\d+) : Op := (.*)$", s))
    dimI = [1, 3, 5]
    nlen = len(re.search(r"dims := \[([^\]]*)\]", open(path.replace("TabOpsSO3P", "TabShSO3P"), encoding="utf-8").read())
               .group(1).split(","))

    def info(t):
        if t == ".C" or t == ".A":
            return 1, 1, None
        m = re.match(r"\(\.cp (\.\w) (\.\w) (\d+) (\d+) (\d+)\)", t)
        return int(m.group(3)), int(m.group(4)), m.groups()

    def assemble(kind, o, nk, sp):
        names = [f"{kind}_{o}_{q}_{t}_{n}" for q in range(nk) for t in range(sp + 1) for n in range(nlen)]
        one = [f"  obtain rfl : {v} = 0 := by omega\n" for v, k in (("q", nk), ("t", sp + 1)) if k == 1]
        many = [f"interval_cases {v}" for v, k in (("q", nk), ("t", sp + 1), ("n", nlen)) if k > 1]
        return names, (f"  change q < {nk} at hq; change t < {sp + 1} at ht; change n < {nlen} at hn\n"
                       + "".join(one) + "  " + " <;> ".join(many) + "\n"
                       f"  exacts [{', '.join(names)}])")
    out = []
    for o in sorted(ops):
        if only is not None and o not in only:
            continue
        kap, sp, cp = info(ops[o])
        nk = dimI[kap]
        if cp:
            x, y, _, _, _ = cp
            names, tail = assemble("nd", o, nk, sp)
            for nm in names:
                q, t, n = nm.split("_")[2:]
                out.append(f"theorem {nm} : X.nodeOKAt {x} {y} {cp[2]} {cp[3]} {cp[4]} {q} {t} {n} = true := by decide +kernel")
            out.append(f"theorem box_{o} : X.boxOK {x} {y} {cp[3]} = true := by decide +kernel")
            out.append(f"theorem chk_{o} : X.chk op{o} = true := Ctx.chk_cp X (Ctx.nodeOK_of_at X box_{o} "
                       f"(fun q hq t ht n hn => by\n{tail}) (by rfl) (by rfl)")
        names, tail = assemble("we", o, nk, sp)
        for nm in names:
            q, t, n = nm.split("_")[2:]
            out.append(f"theorem {nm} : X.weOKAt W {o} op{o} {q} {t} {n} = true := by decide +kernel")
        out.append(f"theorem we_{o} : X.weOK W {o} op{o} = true := Ctx.weOK_of_at X (fun q hq t ht n hn => by\n{tail}")
    body = "\n".join(out) + "\n"
    s = re.sub(r"(?m)^theorem (we|chk)_\d+ : .*by decide \+kernel\n", "", s)
    i = s.index("theorem cg_ok")
    j = s.index("\n", i) + 1
    s = s[:j] + body + s[j:]
    s = s.replace("import LeanFS.TabOps\n", "import LeanFS.TabOpsSplit\n", 1)
    s = s.replace("* `chk_<o>` : the rows", "* `nd_<o>_<q>_<t>_<n>`, `we_<o>_<q>_<t>_<n>` : the checks in slices (`TabOpsSplit`), put together in\n"
                  "  `chk_<o>`, `we_<o>`.\n* `chk_<o>` : the rows")
    return s


def main():
    terms, R, ops, cfp_t, ops_t = tables()
    dump(os.path.join(LF, "cfp_p.json"), cfp_t)
    dump(os.path.join(LF, "shellops_p.json"), ops_t)
    print(f"cfp_p.json: {len(cfp_t['cfp'])} elements; shellops_p.json: {len(ops_t['ops'])} operators, "
          f"{len(ops_t['elements'])} elements")
    os.makedirs(INP, exist_ok=True)
    grp, shell, sops = lean_inputs(terms, R, ops)
    dump(os.path.join(INP, "SO3.json"), grp)
    dump(os.path.join(INP, "shell_SO3_P.json"), shell)
    dump(os.path.join(INP, "shellops_SO3_P.json"), sops)
    if "--lean" in sys.argv:
        S = lean_group(grp)
        print(f"TabSO3Data.lean: scale {S}")
        env = dict(os.environ, LEANFS_LF_DIR=INP)
        for cmd in (["gen_lean_shell.py", os.path.join(INP, "shell_SO3_P.json")], ["gen_lean_ops.py", "SO3", "P"]):
            r = subprocess.run([sys.executable, os.path.join(HERE, cmd[0])] + cmd[1:], env=env)
            if r.returncode:
                sys.exit(r.returncode)
        for mod, src in (("TabShSO3P", "shell_SO3_P.json"), ("TabOpsSO3P", "shellops_SO3_P.json")):
            path = os.path.join(ROOT, "LeanFS", mod + ".lean")
            txt = slice_ops(path) if mod == "TabOpsSO3P" else open(path, encoding="utf-8").read()
            txt = txt.replace(f"from `tables/lf/{src}`", f"from `tools/lsp_lean/{src}` (written by `tools/gen_lsp.py`)")
            with open(path, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(txt)


if __name__ == "__main__":
    main()
