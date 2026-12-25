# The Lean kernel certificates of the tables of cfp (LeanFS/CfpCar.lean, CfpFock.lean, TabShell.lean, and TabSh*.lean
# written by tools/gen_lean_shell.py), standard library only. A few seconds.
#  1. tables/lf/shell_*.json, spinorshell_*.json: the matrices of the creation operators made from the cfp, the
#     couplings and the spin satisfy the anticommutation relations, exactly in Q(sqrt2, sqrt3, sqrt5, i);
#  2. independently, on determinants: the states built by Psi_(n+1) = 1/(n+1) sum A a+ Psi_n are orthonormal, and the
#     creation operators have the matrix elements A between them (floating point, 1e-9);
#     and the A intertwine the irreps of the labels of the states on elements of the group (which the conjugates of
#     the A, for which the relations hold too, do not if the couplings are complex);
#  3. the shells that are refused are the known ones, their numbers being outside the field;
#  4. the Lean modules are exactly what the generator writes now, all imported by LeanFSTables.lean, no stale module;
#  5. controls: a cfp with its sign changed fails, and so does a coupling with its sign changed.
# Usage: python3 check_lean_shell.py
import glob
import json
import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LEAN = os.path.join(ROOT, "LeanFS")
LF = os.path.join(ROOT, "tables", "lf")
sys.path.insert(0, os.path.join(ROOT, "tools"))
import gen_lean_tabq as G  # noqa: E402
import gen_lean_shell as C  # noqa: E402

OUT = {"shell_I_G", "shell_I_H", "spinorshell_I_I5_2"}
FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""), flush=True)
    if not ok:
        FAIL.append(label)


def fails(f):
    try:
        f()
    except (G.Fail, ValueError):
        return True
    return False


def create(u, st):
    """a+_u on a combination of determinants (bit masks), Jordan-Wigner."""
    o = {}
    for s, x in st.items():
        if not s >> u & 1:
            o[s | 1 << u] = -x if bin(s & ((1 << u) - 1)).count("1") % 2 else x
    return o


def inner(a, b):
    return sum(x.conjugate() * b[s] for s, x in a.items() if s in b)


def determinants(D):
    """The largest deviation of the states on determinants."""
    psi, err, m = [{0: 1.0 + 0j}], 0.0, len(D["us"])
    for n in range(D["top"]):
        up = [[create(u, p) for p in psi] for u in range(m)]
        new = []
        for c in range(len(D["lab"][n + 1])):
            st = {}
            for u in range(m):
                for p, v in D["A"][n][u][c]:
                    v = complex(v.cplx()).conjugate() / (n + 1)
                    for s, x in up[u][p].items():
                        st[s] = st.get(s, 0) + v * x
            new.append(st)
        for i, a in enumerate(new):
            for j, b in enumerate(new):
                err = max(err, abs(inner(a, b) - (i == j)))
        for u in range(m):
            for c, a in enumerate(new):
                row = {p: complex(v.cplx()) for p, v in D["A"][n][u][c]}
                for p in range(len(psi)):
                    err = max(err, abs(inner(a, up[u][p]) - row.get(p, 0)))
        psi = new
    return err


def covariance(D, conj=False):
    """The largest deviation of sum_v rho(v, u) A_v D_n = D_(n+1) A_u for some elements g of the group: rho and D_n the
    matrices of g in the irrep of the orbitals and in those of the states (CfpCar.covariant). The relations hold for the
    conjugates of the A too; this tells which of the two belongs to the labels of the table. conj: with conj(A)."""
    irr = {r["label"]: r["matrices"] for r in D["g"]["irreps"]}
    N, err = len(irr[D["gam"]]), 0.0
    for g in sorted({1, N // 3, N // 2, N - 1}):
        M = {x: [[complex(C.num(v)) for v in row] for row in m[g]] for x, m in irr.items()}
        rho = M[D["gam"]]
        for n in range(D["top"]):
            at = [{b: i for i, b in enumerate(lab)} for lab in D["lab"]]
            for u, (i, sig) in enumerate(D["us"]):
                lhs, rhs = {}, {}
                for v, (i2, sig2) in enumerate(D["us"]):
                    if sig2 != sig or abs(rho[i2][i]) < 1e-12:
                        continue
                    for c, row in enumerate(D["A"][n][v]):
                        for p, x in row:
                            x = x.cplx().conjugate() if conj else x.cplx()
                            *b, k = D["lab"][n][p]
                            for q in range(D["dim"][b[3]]):
                                y = (c, at[n][(*b, q)])
                                lhs[y] = lhs.get(y, 0) + rho[i2][i] * x * M[b[3]][k][q]
                for c, row in enumerate(D["A"][n][u]):
                    *b, k = D["lab"][n + 1][c]
                    for p, x in row:
                        x = x.cplx().conjugate() if conj else x.cplx()
                        for q in range(D["dim"][b[3]]):
                            y = (at[n + 1][(*b, q)], p)
                            rhs[y] = rhs.get(y, 0) + M[b[3]][q][k] * x
                err = max([err] + [abs(lhs.get(y, 0) - rhs.get(y, 0)) for y in set(lhs) | set(rhs)])
    return err


def main():
    paths = sorted(glob.glob(os.path.join(LF, "shell_*.json")) + glob.glob(os.path.join(LF, "spinorshell_*.json")))
    with open(os.path.join(ROOT, "LeanFSTables.lean"), encoding="utf-8") as fh:
        imported = set(re.findall(r"(?m)^import LeanFS\.(\S+)", fh.read()))
    done, refused, worst, bad, stale, made, cov, seen = 0, set(), 0.0, [], [], set(), 0.0, 0
    for path in paths:
        name = os.path.basename(path)[:-5]
        try:
            D = C.build(path)
            C.relations(D)
        except (G.Fail, ValueError):
            refused.add(name)
            continue
        done += 1
        e = determinants(D)
        worst = max(worst, e)
        cov = max(cov, covariance(D))
        seen += covariance(D, conj=True) > 1e-3
        if e > 1e-9:
            bad.append(name)
        with tempfile.TemporaryDirectory() as tmp:
            old = [f for f in glob.glob(os.path.join(LEAN, "TabSh*.lean"))
                   if os.path.basename(f) == f"TabSh{C.lean_name(D['src'])[0]}.lean"]
            txt = open(old[0], encoding="utf-8").read() if old else ""
            m = re.search(r"\(It imports `(\w+)` only", txt)
            for fn, _ in C.emit(D, tmp, m.group(1) if m else None):
                made.add(fn)
                if open(os.path.join(tmp, fn), encoding="utf-8").read() != txt or fn[:-5] not in imported:
                    stale.append(fn)
    report("the anticommutation relations, exactly", done + len(refused) == len(paths), f"{done} shells")
    report("the states on determinants", not bad, f"largest deviation {worst:.1e}")
    report("the states transform by their labels", cov < 1e-9, f"largest deviation {cov:.1e}")
    report("control: the conjugate matrices do not", seen > 0, f"{seen} shells")
    report("the shells outside the field", refused == OUT, ", ".join(sorted(refused)))
    here = {os.path.basename(f) for f in glob.glob(os.path.join(LEAN, "TabSh*.lean"))} - {
        "TabShell.lean", "TabShellJ.lean", "TabShJ32.lean", "TabShJ52.lean", "TabShJ72.lean",   # these four: check_lean_cfpj.py
        "TabShSO3P.lean"}   # the p shell of LS coupling: tools/gen_lsp.py, check_lsp.py
    report("the Lean modules are those of the generator", not stale and here == made,
           f"{len(made)} modules" + (f", {stale[:3]}" if stale else ""))

    def spoil(what):
        with open(os.path.join(LF, "shell_O_T2.json"), encoding="utf-8") as fh:
            t = json.load(fh)
        with open(os.path.join(LF, t["shell"]["table"]), encoding="utf-8") as fh:
            g = json.load(fh)
        if what == "cfp":
            c = next(c for c in t["cfp"] if c["n"] == 3)
            c["value"] = -c["value"]
        elif what == "coupling":
            c = next(c for c in g["couplings"] if c["x"] == "T2" and c["y"] == "T2" and c["z"] == "T1")
            B = c["cg"][0]
            i, j = next((i, j) for i, r in enumerate(B) for j, v in enumerate(r) if abs(C.num(v)) > 1e-9)
            v = B[i][j]
            B[i][j] = [-x for x in v] if isinstance(v, list) else -v
        with tempfile.TemporaryDirectory() as tmp:
            for n, d in (("shell_O_T2.json", t), (t["shell"]["table"], g)):
                with open(os.path.join(tmp, n), "w", encoding="utf-8") as fh:
                    json.dump(d, fh)
            C.relations(C.build(os.path.join(tmp, "shell_O_T2.json")))
    report("control: the copy without a change passes", not fails(lambda: spoil("")))
    report("control: a cfp with its sign changed fails", fails(lambda: spoil("cfp")))
    report("control: a coupling with its sign changed fails", fails(lambda: spoil("coupling")))
    print("FAILURES", len(FAIL))
    sys.exit(1 if FAIL else 0)


if __name__ == "__main__":
    main()
