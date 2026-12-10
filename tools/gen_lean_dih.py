#!/usr/bin/env python3
"""Lean kernel certificates of the tables of the dihedral groups and their double groups, for any n.

    python tools/gen_lean_dih.py tables/lf/D7h_double.json D7hStar [outdir] [--after=<module>]

Standard library only, deterministic. For the groups D_n, C_nv, D_nh (n odd), D_(n/2)d (n/2 even), whose double group is
the dihedral double group of order 4 n (n = 14 for D7h). The matrices of these tables contain cos(pi k/n), in general
(n = 7, 9, ...) no expression in square roots. The certificates (LeanFS/TabDih.lean) avoid them: they are about the group
QuaternionGroup n of Mathlib and irreps given by weights w modulo 2 n, the matrix J of one rotation x by pi about a
perpendicular axis, and the weight basis T; the couplings are checked to respect the weights and to commute with x.
Here the element (U, p) of the table is matched with a k (U = diag(zeta^k, zeta^-k), zeta = exp(i pi/n)) or with
x a^k, x one of the elements of the table, and the matrices of the table are compared with T std(g) T^H for all its
elements (1e-9). The rest is exact arithmetic in Q(sqrt2, sqrt3, sqrt5, i): everything the kernel checks, and the
pentagon. The table of a single group has the irreps with even weights.

Written: Tab<Name>Data.lean (the couplings), Tab<Name>Rep.lean (irreps and couplings), Tab<Name>Six<k>.lean (the
6-Gamma blocks, by tools/gen_lean_tabq.py) and Tab<Name>Pent*.lean (the pentagon, by tools/gen_lean_pent.py).
"""
import cmath
import json
import math
import os
import sys
import tempfile
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_lean_tabq as G  # noqa: E402
import gen_lean_pent as P  # noqa: E402

CGFILE = 250


def num(v):
    return complex(*v) if isinstance(v, list) else complex(v)


def fmat(M):
    return [[num(v) for v in r] for r in M]


def fmm(A, B):
    return [[sum(x * y for x, y in zip(r, c)) for c in zip(*B)] for r in A]


def fadj(A):
    return [[complex(v).conjugate() for v in c] for c in zip(*A)]


def exact(M):
    """The matrix in the field, or None."""
    try:
        E = G.rmat(M)
    except (G.Fail, ValueError):
        return None
    return E if G.close(E, M) else None


def positions(t):
    """n, the double/single flag, and the antidiagonal elements."""
    els = [(fmat(U), p) for U, p in t["group"]["elements"]]
    order, double = t["group"]["order"], t["group"]["double"]
    G.need(order % (4 if double else 2) == 0, "order")
    n = order // (4 if double else 2)
    diag = [abs(U[0][1]) < 1e-9 for U, _ in els]
    anti = [abs(U[0][0]) < 1e-9 for U, _ in els]
    G.need(all(a != b for a, b in zip(diag, anti)) and 2 * sum(diag) == order, "not a dihedral group about the z axis")
    return n, double, els, diag


def locate(n, els, diag, f):
    """For every element (is it x a^k?, k) with x the element f."""
    u = els[f][0][1][0]
    out = []
    for (U, _), dg in zip(els, diag):
        a = U[0][0] if dg else (u.conjugate() * U[1][0])
        k = round(cmath.phase(a) * n / math.pi) % (2 * n)
        G.need(abs(a - cmath.exp(1j * math.pi * k / n)) < 1e-9, "an element is not in the group")
        out.append((not dg, k))
    return out


def irreps(t, n, double, els, diag, f):
    """(weights, J, T) of every irrep with x = the element f, or None."""
    loc = locate(n, els, diag, f)
    res, err = [], 0.0
    for r in t["irreps"]:
        Ms, d = [fmat(M) for M in r["matrices"]], r["dim"]
        cols, ws = [], []
        for w in range(0, 2 * n, 1 if double else 2):
            Pr = [[0j] * d for _ in range(d)]
            for (xa, k), M in zip(loc, Ms):
                if not xa:
                    z = cmath.exp(-1j * math.pi * w * k / n) / sum(diag)
                    for i in range(d):
                        for j in range(d):
                            Pr[i][j] += z * M[i][j]
            G.need(abs(sum(Pr[i][i] for i in range(d)) - round(sum(Pr[i][i] for i in range(d)).real)) < 1e-9, "projector")
            rk = round(sum(Pr[i][i] for i in range(d)).real)
            G.need(rk in (0, 1), "a weight occurs twice")
            if rk:
                j = next(j for j in range(d) if abs(Pr[j][j]) > 1e-6)
                nrm = math.sqrt(Pr[j][j].real)
                cols.append([Pr[i][j] / nrm for i in range(d)])
                ws.append(w)
        G.need(len(ws) == d, f"weights of {r['label']}")
        T = [list(row) for row in zip(*cols)]
        J = fmm(fmm(fadj(T), Ms[f]), T)
        Te, Je = exact(T), exact(J)
        if Te is None or Je is None or any(c.denominator != 1 for row in Je for v in row for c in v.v.values()):
            return None
        Tf, Jf = [[v.cplx() for v in row] for row in Te], [[v.cplx() for v in row] for row in Je]
        for (xa, k), M in zip(loc, Ms):
            D = [[cmath.exp(1j * math.pi * ws[i] * k / n) if i == j else 0 for j in range(d)] for i in range(d)]
            R = fmm(fmm(Tf, fmm(Jf, D) if xa else D), fadj(Tf))
            err = max([err] + [abs(a - b) for p, q in zip(R, M) for a, b in zip(p, q)])
        res.append((ws, Je, Te))
    G.need(err < 1e-9, f"the matrices of the table: {err}")
    return res, err


def build(path, pentagon=True):
    with open(path, encoding="utf-8") as fh:
        t = json.load(fh)
    G.set_field("Q")
    n, double, els, diag = positions(t)
    got = None
    for f in [i for i, dg in enumerate(diag) if not dg]:
        got = irreps(t, n, double, els, diag, f)
        if got:
            break
    G.need(got is not None, "no element x with numbers in the field")
    irr, err = got
    labels, dim = [r["label"] for r in t["irreps"]], [r["dim"] for r in t["irreps"]]
    ix, N = {s: i for i, s in enumerate(labels)}, len(labels)
    G.need(sum(d * d for d in dim) == (4 if double else 2) * n, "sum of dim^2")
    for ws, J, T in irr:
        d = len(ws)
        G.need(G.mm(G.adj(T), T) == G.eye(d) and G.mm(G.adj(J), J) == G.eye(d), "unitary")
        G.need(all(J[p][q].iszero() or (ws[p] + ws[q]) % (2 * n) == 0 for p in range(d) for q in range(d)), "x: weights")
        G.need(G.mm(J, J) == [[G.Q.of((-1) ** ws[p]) if p == q else G.ZERO for q in range(d)] for p in range(d)], "x^2")
    for a in range(N):
        for b in range(a):
            (wa, Ja, _), (wb, Jb, _) = irr[a], irr[b]
            G.need(not set(wa) & set(wb) or (len(wa) == len(wb) == 1 and Ja[0][0] == -Jb[0][0]), f"irreps {a} {b}")
    cg = {}
    for c in t["couplings"]:
        x, y, z = ix[c["x"]], ix[c["y"]], ix[c["z"]]
        Bs = [exact(fmat(B)) for B in c["cg"]]
        G.need(all(B is not None for B in Bs), f"coupling {c['x']} {c['y']} {c['z']}: recognition")
        (wx, Jx, Tx), (wy, Jy, Ty), (wz, Jz, Tz) = irr[x], irr[y], irr[z]
        for B in Bs:
            W = G.mm(G.adj(G.kr(Tx, Ty)), G.mm(B, Tz))
            for p in range(dim[x] * dim[y]):
                for r in range(dim[z]):
                    G.need(W[p][r].iszero() or (wx[p // dim[y]] + wy[p % dim[y]] - wz[r]) % (2 * n) == 0,
                           f"weights {x} {y} {z}")
            G.need(G.mm(G.kr(Jx, Jy), W) == G.mm(W, Jz), f"coupling {x} {y} {z}: x")
        for r, B in enumerate(Bs):
            for s, C in enumerate(Bs):
                G.need(G.mm(G.adj(B), C) == (G.eye(dim[z]) if r == s else G.zeros(dim[z], dim[z])), "isometry")
        cg[(x, y, z)] = Bs
    for x in range(N):
        for y in range(N):
            Q = G.zeros(dim[x] * dim[y], dim[x] * dim[y])
            for z in range(N):
                for B in cg.get((x, y, z), []):
                    Q = G.madd(Q, G.mm(B, G.adj(B)))
            G.need(Q == G.eye(dim[x] * dim[y]), f"completeness {x} {y}")
    six = []
    for s in t["six"]:
        a, b, c, d = (ix[v] for v in s["abcd"])
        left, right = [(ix[e], r, q) for e, r, q in s["left"]], [(ix[f], r, q) for f, r, q in s["right"]]
        Ls = [G.lt(cg[(a, b, e)][r], dim[c], cg[(e, c, d)][q]) for e, r, q in left]
        Rs = [G.rt(dim[a], cg[(b, c, f)][r], cg[(a, f, d)][q]) for f, r, q in right]
        F = [[G.ip(Li, Rj).scale(Fr(1, dim[d])) for Rj in Rs] for Li in Ls]
        G.need(G.close(F, fmat(s["F"])), f"six {s['abcd']}: table value")
        for j, Rj in enumerate(Rs):
            acc = G.zeros(len(Rj), dim[d])
            for i, Li in enumerate(Ls):
                if F[i][j].v:
                    acc = G.madd(acc, [[F[i][j] * v for v in row] for row in Li])
            G.need(acc == Rj, f"six {s['abcd']}: not a recoupling")
        G.need(G.mm(F, G.adj(F)) == G.eye(len(Ls)), f"six {s['abcd']}: not unitary")
        real = all(not k & G.IB for row in F for v in row for k in v.v)
        six.append(dict(abcd=(a, b, c, d), left=left, right=right, F=F, real=real))
    D = dict(t=t, src=os.path.basename(path), labels=labels, dim=dim, irr=irr, x=f, group_n=n, double=double, cg=cg, six=six,
             cgref={}, par=None, err=err, npent=G.pentagon(N, cg, six) if pentagon else 0)
    # for the writers of the other modules: a trivial group, its Data and Rep modules are not used
    D.update(n=1, mul=[[0]], rep=[[G.eye(d)] for d in dim])
    D["S"] = max(G.scale_of(D), scale(irr))
    G.need(D["S"] % G.scale_of(D) == 0, "scale")
    return D


def scale(irr):
    return max(c.denominator for _, _, T in irr for row in T for v in row for c in v.v.values())


def emit(D, name, outdir, after=None):
    labels, dim, cg, irr, n, S = D["labels"], D["dim"], D["cg"], D["irr"], D["group_n"], D["S"]
    N, ns, files = len(labels), f"TabCertQ.{name}", {}
    G.need(G.scale_of(D) == S, "one scale for all modules")
    chain = [f"(It imports `{after}` only so that the tables are built one after another.)"] if after else []
    names = {(x, y, z): [G.cname(x, y, z, r, len(Bs)) for r in range(len(Bs))] for (x, y, z), Bs in cg.items()}
    out = ["import LeanFS.TabDih"] + ([f"import LeanFS.{after}"] if after else []) + [
        "", "/-!", f"# The couplings of the table `{D['src']}` (generated)", "",
        f"Generated by `tools/gen_lean_dih.py` from `tables/lf/{D['src']}`; do not edit. Irreps "
        + ", ".join(f"`{i}` = {s}" for i, s in enumerate(labels)) + ".",
        f"Every matrix is stored times `{S}`; `t m c` as in `TabCertQ`."] + chain + [
        "-/", "", f"namespace {ns}", "", "open TabCertQ", ""]
    for (x, y, z), Bs in sorted(cg.items()):
        for c, B in zip(names[(x, y, z)], Bs):
            out += [f"/-- {labels[x]} ⊗ {labels[y]} → {labels[z]}, times {S}. -/",
                    f"def {c} : MV ({dim[x]} * {dim[y]}) {dim[z]} := {G.wmat(B, S)}"]
    files[f"Tab{name}Data.lean"] = out + ["", f"end {ns}"]
    sub = "" if D["double"] else (
        " The table is that of the single group: its irreps are those with even weights, on which `a n = -1` is trivial.")
    out = [f"import LeanFS.Tab{name}Data", "", "/-!",
           f"# Kernel certificates for the table `{D['src']}`: irreps and couplings (generated)", "",
           "Generated by `tools/gen_lean_dih.py`; do not edit. The group is the dihedral double group `QuaternionGroup "
           f"{n}`", f"of order {4 * n} (`TabDih`)." + sub,
           f"Every matrix is stored times `{S}`, except the `J` of the irreps.", "",
           "* `i<x>` : the irrep `x`: weights modulo " + f"`{2 * n}`, the matrix `J` of a rotation by `π` about a"
           " perpendicular axis, the",
           "  weight basis; **`irr_ok`** : so `(irr x).rep` is a unitary homomorphism (`TabDih.rep_mul`,",
           "  `TabDih.rep_unitary`), irreducible (`irred`); **`inequiv`** : no two of them are equivalent; `dim_sq` : they",
           "  are all of them" + (" of the double group." if D["double"] else " of the single group, of order "
                                  f"{2 * n}."),
           "* `cg_<x>_<y>_<z>` : the coupling commutes with every element of the group and is an isometry (`TabDih.Cpl`);",
           "  `TabDih.Cpl.par` carries it to the product with the inversion.",
           "* `complete_<x>_<y>` : the couplings of `x ⊗ y` add up to the identity.",
           "-/", "", f"namespace {ns}", "", "open TabCertQ TabDih", ""]
    for x in range(N):
        ws, J, T = irr[x]
        out += [f"/-- {labels[x]}. -/",
                f"def i{x} : Irr := ⟨{dim[x]}, ![{', '.join(map(str, ws))}], {G.wmat(J, 1)}, {G.wmat(T, S)}⟩",
                f"theorem ok_{x} : irrOK {n} {S} i{x} = true := by decide +kernel"]
    out += ["", "/-- The irreps of the table. -/",
            f"def irr : Fin {N} → Irr := ![{', '.join(f'i{x}' for x in range(N))}]", "",
            f"theorem irr_ok : ∀ x, irrOK {n} {S} (irr x) = true := by decide +kernel", "",
            "/-- **The irreps are irreducible.** -/",
            f"theorem irred (x : Fin {N}) {{M : Matrix (Fin (irr x).d) (Fin (irr x).d) ℂ}}",
            f"    (hM : ∀ g, (irr x).rep {n} {S} g * M = M * (irr x).rep {n} {S} g) : ∃ t : ℂ, M = t • 1 :=",
            "  rep_schur_eq (by decide) (irr_ok x) hM", "",
            "/-- **The irreps are pairwise inequivalent**: an intertwiner between two of them vanishes. -/",
            f"theorem inequiv {{x y : Fin {N}}} (h : x ≠ y) {{M : Matrix (Fin (irr y).d) (Fin (irr x).d) ℂ}}",
            f"    (hM : ∀ g, (irr y).rep {n} {S} g * M = M * (irr x).rep {n} {S} g) : M = 0 :=",
            f"  rep_schur_ne (by decide) ((by decide +kernel : ∀ x y, x ≠ y → neOK {n} (irr x) (irr y) = true) x y h)",
            "    (irr_ok x) (irr_ok y) hM", "",
            f"theorem dim_sq : {' + '.join(f'{d} ^ 2' for d in dim)} = {(4 if D['double'] else 2) * n} := by norm_num", ""]
    for x, y, z in sorted(cg):
        for c in names[(x, y, z)]:
            out += [f"theorem cg_{c[1:]} : Cpl {n} {S} i{x} i{y} i{z} {c} :=",
                    f"  cpl_of (by decide) ok_{x} ok_{y} ok_{z} (by decide +kernel)"]
    out.append("")
    for x in range(N):
        for y in range(N):
            cs = [c for z in range(N) for c in names.get((x, y, z), [])]
            acc = f"mmW {cs[0]} (adjW {cs[0]})"
            for c in cs[1:]:
                acc = f"addW ({acc}) (mmW {c} (adjW {c}))"
            lhs = " + ".join(f"Mof {c} * adj (Mof {c})" for c in cs)
            out += [f"theorem complete_{x}_{y} : {lhs} = ({S * S} : ℤ) • 1 := by",
                    "  simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using",
                    f"    eqW_sound (A := {acc}) (B := scW {S * S} oneW) (by decide +kernel)"]
    files[f"Tab{name}Rep.lean"] = out + ["", f"end {ns}"]
    written = []
    with tempfile.TemporaryDirectory() as tmp:
        for fn, _ in G.emit(D, name, tmp):
            if fn in files:
                continue
            with open(os.path.join(tmp, fn), encoding="utf-8") as fh:
                files[fn] = fh.read().rstrip("\n").split("\n")
    for fn, ls in files.items():
        txt = "\n".join(ls) + "\n"
        with open(os.path.join(outdir, fn), "w", encoding="utf-8", newline="\n") as fh:
            fh.write(txt)
        written.append((fn, txt.count("\n")))
    return written + P.emit_pent(D, name, outdir, written[-1][0][:-5])


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    after = next((a[len("--after="):] for a in sys.argv[1:] if a.startswith("--after=")), None)
    outdir = args[2] if len(args) > 2 else os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "LeanFS")
    try:
        D = build(args[0])
    except G.Fail as e:
        print("FAIL", e)
        sys.exit(1)
    print(f"{D['src']}: n = {D['group_n']}, {len(D['labels'])} irreps, {sum(map(len, D['cg'].values()))} couplings, "
          f"{len(D['six'])} 6-Gamma blocks, {D['npent']} pentagon equations, scale {D['S']}, distance of the matrices "
          f"{D['err']:.1e}")
    for fn, k in emit(D, args[1], outdir, after):
        print(f"wrote {fn} ({k} lines)")


if __name__ == "__main__":
    main()
