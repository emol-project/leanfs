# The Lean kernel certificates of the tables of operators of a shell (LeanFS/TabOps.lean, and TabOps*.lean written by
# tools/gen_lean_ops.py; hexpr R19 (b)), standard library only.
#  1. For every shell that has a certificate of its creation matrices (TabSh*.lean): all operators of
#     tables/lf/shellops_*.json built from those matrices, with the couplings and the Clebsch-Gordan coefficients, in
#     exact arithmetic as the kernel does it; every matrix element is the Wigner-Eckart form with the number of the
#     table (the checks `chk`, `weOK` of TabOps, done here first).
#  2. The table of Clebsch-Gordan coefficients of the certificates: c |c| rad(m) = D^2 cgSq (Racah's formula) on the
#     box, as `cgAll` (the kernel does it again).
#  3. The Lean modules TabOps*.lean are exactly what the generator writes now, all imported by LeanFSOps.lean.
#  4. Controls: a number of the table with its sign changed fails, a Clebsch-Gordan coefficient with its sign changed
#     fails, and so does a coupling of a product with its sign changed.
# Usage: python3 check_lean_ops.py
import glob
import json
import os
import re
import sys
import tempfile
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LEAN = os.path.join(ROOT, "LeanFS")
LF = os.path.join(ROOT, "tables", "lf")
sys.path.insert(0, os.path.join(ROOT, "tools"))
import gen_lean_tabq as G  # noqa: E402
import gen_lean_ops as O  # noqa: E402

FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""), flush=True)
    if not ok:
        FAIL.append(label)


def fails(f):
    try:
        f()
    except G.Fail:
        return True
    return False


def shells():
    out = []
    for p in sorted(glob.glob(os.path.join(LF, "shellops_*.json"))):
        t = json.load(open(p, encoding="utf-8"))
        if t["kind"] != "shellops":  # the j shells (shellops_j*): check_shellops_j.py
            continue
        g, x = t["shell"]["group"], t["shell"]["orbital"]
        if os.path.exists(os.path.join(LF, f"shell_{g}_{O.fname(x)}.json")):
            out.append((g, x))
    return out


def main():
    print("== the certificates of the tables of operators of a shell (TabOps)")
    tot = 0
    for g, x in shells():
        if g == "O" and x in ("T1", "T2") or g == "Td" and x == "T2":
            if os.environ.get("LEANFS_OPS_ALL") is None:
                continue
        R = O.build(g, x)
        tot += R["nent"]
        report(f"1 {g} {x}: {len(R['ops'])} operators, {sum(1 for o in R['nodes'].values() if o.kind == 'cp')} "
               f"products, the Wigner-Eckart form", True, f"{R['nent']} elements, D = {R['Dc']}, sR = {R['sR']}")
    print(f"  1 {tot} matrix elements (O T1, T2 and Td T2 with LEANFS_OPS_ALL=1)")
    D, tab = O.cg_table()
    bad = 0
    n = 0
    for n1 in range(O.NBOX):
        for n2 in range(O.NBOX):
            for p in range(O.NBOX):
                for a in range(O.NBOX):
                    for b in range(O.NBOX):
                        for q in range(2 * O.NBOX):
                            if not O.in_box(n1, n2, p, a, b, q):
                                continue
                            n += 1
                            if a + b != p + q:
                                continue
                            m, c = tab.get((n1, n2, p, a, b), (0, 0))
                            if Fr(c * abs(c) * O.rad(m)) != D * D * O.cg_sq(n1, n2, p, a, b, q):
                                bad += 1
    report("2 the Clebsch-Gordan table: c |c| rad m = D^2 cgSq on the box", bad == 0, f"{n} arguments, D = {D}")
    # 3: the modules
    mods = sorted(os.path.basename(p)[:-5] for p in glob.glob(os.path.join(LEAN, "TabOps?*.lean"))
                  if not os.path.basename(p).startswith("TabOpsJ")  # the j shells: TabOpsJ, check_shellops_j.py
                  and os.path.basename(p) not in ("TabOpsSO3P.lean", "TabOpsSplit.lean"))  # the p shell: gen_lsp.py, check_lsp.py
    imp = set(re.findall(r"import LeanFS\.(\S+)", open(os.path.join(ROOT, "LeanFSOps.lean"), encoding="utf-8").read()))
    report("3 every TabOps module is imported by LeanFSOps.lean", set(mods) <= imp and bool(mods), f"{mods}")
    with tempfile.TemporaryDirectory() as tmp:
        for mod in mods:
            name = mod[len("TabOps"):]
            gx = next(((g, x) for g, x in shells() if O.GS.lean_name(f"shell_{g}_{O.fname(x)}.json")[0] == name), None)
            if gx is None:
                report(f"3 {mod}: a table for it", False)
                continue
            R = O.build(*gx)
            fn, _ = O.emit(R, tmp, O.after_of(*gx))
            same = open(os.path.join(tmp, fn), encoding="utf-8").read() == open(
                os.path.join(LEAN, fn), encoding="utf-8").read()
            report(f"3 {mod} is what the generator writes now", same)
    # 4: controls, on C_inf_v Pi
    orig_rec, orig_tab, orig_rows = G.rec, O.cg_table, None

    def spoil_value():
        calls = {"n": 0}

        def rec(z):
            v = orig_rec(z)
            calls["n"] += 1
            return -v if calls["n"] == 7 else v
        G.rec = rec
        try:
            O.build("Cinfv", "Pi")
        finally:
            G.rec = orig_rec

    def spoil_cg():
        def tab():
            D, t = orig_tab()
            t = dict(t)
            k = (1, 1, 0, 0, 1)
            m, c = t[k]
            t[k] = (m, -c)
            return D, t
        O.cg_table = tab
        try:
            O.build("Cinfv", "Pi")
        finally:
            O.cg_table = orig_tab

    def spoil_coupling():
        orig = O.G.rmat
        calls = {"n": 0}

        def rmat(M):
            calls["n"] += 1
            A = orig(M)
            return [[-v for v in row] for row in A] if calls["n"] == 3 else A
        O.G.rmat = rmat
        try:
            O.build("Cinfv", "Pi")
        finally:
            O.G.rmat = orig
    del orig_rows
    report("4 control: the build without a change passes", not fails(lambda: O.build("Cinfv", "Pi")))
    report("4 control: a number of the table with its sign changed fails", fails(spoil_value))
    report("4 control: a Clebsch-Gordan coefficient with its sign changed fails", fails(spoil_cg))
    report("4 control: a coupling with its sign changed fails", fails(spoil_coupling))
    print(f"FAILURES {len(FAIL)}")
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.exit(main())
