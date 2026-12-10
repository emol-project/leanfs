"""Double-group tables (format `leanfs-table/1`) for hexpr (b): the double point groups G* (spin-orbitals, the spin
inside the group, Omega / spinor labels). Standard library only, deterministic.

The group G* = {(U, p)} (all of SU(2), not modulo U -> -U; tools/gen_groups.py for the generators).
  * The single-valued irreps are those of the single group table tables/lf/<G>.json, pulled back along G* -> G
    (the same matrices, the same labels), so that the two conventions share their spatial irreps.
  * The spinor irreps come from |j m>, j = 1/2, 3/2, ... (m = j..-j, Condon-Shortley), times a parity character
    eps^p (eps = +1 first, then -1 if G has improper elements), with the rules of tools/gen_groups.py (first
    appearance, projections of the source basis in order). The first spinor irrep is E1/2 with the basis
    |1/2 1/2>, |1/2 -1/2> itself (it is irreducible in every non-abelian G*), so the couplings Gamma x E1/2 -> Gamma'
    of this table are the conversion from the spin-adapted convention (a) (spatial irrep times spin 1/2) to the
    double-group convention (b) (LeanFS F5, `ProdOStar`, stage 162-163: the two give the same matrices up to this
    gauge).
  * Labels of the spinor irreps: letter by dimension (A 1, E 2, G 4, I 6) and the j of first appearance:
    E1/2, G3/2, E5/2 for O*; E1/2, G3/2, I5/2, E7/2 for I*; complex pairs (A, fs = 0) get (1), (2); a sign "-"
    marks the parity eps = -1 when needed.
  * Time reversal: on |j m>, T |j m> = (-1)^(j-m) |j -m> (antiunitary); on an irrep with fs != 0 its matrix A is the
    restriction (T = 1 on the real single-valued irreps).
  * Couplings: as in tools/gen_groups.py (projections of candidates), then, when the three irreps have a time
    reversal, put in real form (commuting with T: (A_x (x) A_y) conj(B) = B A_z, LeanFS `D = R`, real 6-Gamma) by
    B + T B, i (B - T B) and Gram-Schmidt in the real inner product; the sign of each copy: its first entry of modulus
    > 1e-8 (first column, row order) has a positive real part (or a positive imaginary part if the real part
    vanishes; only a real sign, which keeps the real form). "real_form" says which couplings are in real form.
  * Groups G x C_i: parity products of the table G* ("parity_product_of"), as for the single groups.
Usage: python tools/gen_double.py [G ...]   (writes tables/lf/<G>_double.json)
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import lftab as L  # noqa: E402
import gen_groups as GG  # noqa: E402

TAB = os.path.join(ROOT, "tables", "lf")
CORES = ["Cinfv", "C2v", "D2", "C3v", "D3", "D3h", "C4v", "D4", "D2d", "C6v", "D6", "T", "Td", "O", "I",
         # the abelian crystallographic groups (2026-12-09): with these the 32 double groups are complete
         "C1", "C2", "Cs", "C3", "C4", "C6", "S4", "C3h",
         # the common non-crystallographic molecular groups (v1.8.0)
         "C5v", "D5", "D5h", "D4d",
         # more of them (v1.11.0)
         "C8v", "D8", "D6d", "C5", "C5h", "S8",
         # the seven-fold groups (v1.12.0)
         "C7v", "D7", "D7h"]
PRODUCTS = {"D2h": "D2", "D3d": "D3", "D4h": "D4", "D6h": "D6", "Th": "T", "Oh": "O", "Ih": "I", "Dinfh": "Cinfv",
            "Ci": "C1", "C2h": "C2", "S6": "C3", "C4h": "C4", "C6h": "C6",
            "D5d": "D5", "D8h": "D8", "D7d": "D7"}
LETTER = {1: "A", 2: "E", 4: "G", 6: "I"}
OMEGA_MAX2 = 15          # linear: spinors Omega <= 15/2 kept
OMEGA_SIX2 = 7           # linear: 6-Gamma among Omega <= 7/2 and Lambda <= 4 (wait: see LIN_SIX)


def time_rev_src(j2):
    """A with T v = A conj(v) on |j m>, m = j..-j: T |j m> = (-1)^(j - m) |j -m>."""
    n = j2 + 1
    A = [[0j] * n for _ in range(n)]
    for k in range(n):          # m = j - k
        A[n - 1 - k][k] = (-1) ** k
    return A


def spinor_rep(els, j2, eps):
    return [[[eps ** p * v for v in row] for row in L.wigner(j2, U)] for U, p in els]


def first_phase(B):
    """The sign (+1 or -1 only: a real-form coupling stays real-form only under real factors) that makes the first
    entry of modulus > 1e-8 have a positive real part, or a positive imaginary part if its real part vanishes."""
    for col in range(len(B[0])):
        for row in B:
            v = complex(row[col])
            if abs(v) > 1e-8:
                if abs(v.real) > 1e-8:
                    return 1 if v.real > 0 else -1
                return 1 if v.imag > 0 else -1
    return 1


def real_form(Bs, Ax, Ay, Az):
    """Orthonormal T-commuting basis of the span of the copies Bs (or None if impossible)."""
    Axy = L.kron(Ax, Ay)
    Azi = L.dag(Az)          # unitary
    cands = []
    for B in Bs:
        TB = L.mm(L.mm(Axy, L.conjm(B)), Azi)
        cands.append([[b + t for b, t in zip(r1, r2)] for r1, r2 in zip(B, TB)])
        cands.append([[1j * (b - t) for b, t in zip(r1, r2)] for r1, r2 in zip(B, TB)])
    dz = len(Bs[0][0])
    ip = lambda P, Q: sum((complex(p).conjugate() * q).real for r1, r2 in zip(P, Q) for p, q in zip(r1, r2)) / dz
    out = []
    for C in cands:
        for U in out:
            c = ip(U, C)
            C = [[b - c * a for a, b in zip(r1, r2)] for r1, r2 in zip(U, C)]
        nn = math.sqrt(max(ip(C, C), 0))
        if nn > 1e-6 and len(out) < len(Bs):
            out.append([[a / nn for a in r] for r in C])
    if len(out) != len(Bs):
        return None
    res = []
    for B in out:
        ph = first_phase(B)
        res.append([[v / ph for v in row] for row in B])
    return res


def make_double(name):
    gens, order1, lmax, kind = GG.SINGLE[name]
    single = L.load(os.path.join(TAB, f"{name}.json"))
    els_keep = None

    def keep(E, chi):
        if kind != "linear":
            return True
        # spinor irreps of the linear group: Omega from the character of the rotation by 2 pi / N
        Cn = E.find(GG.rot3(GG.Z, 2 * math.pi / GG.NLIN))
        d = round(chi[0].real)
        om = math.acos(max(-1, min(1, chi[Cn].real / d))) * GG.NLIN / (2 * math.pi)
        return round(2 * om) <= OMEGA_MAX2

    E = GG.Engine(name + "*", gens, 2 * order1, double=True, keep=keep)
    idx = {L.ukey(U, p, True): i for i, (U, p) in enumerate(single["group"]["elements"])}
    for r in single["irreps"]:
        mats = [r["matrices"][idx[L.ukey(U, p, True)]] for U, p in E.els]
        E.irreps.append({"dim": r["dim"], "matrices": mats, "chi": [L.trace(M) for M in mats], "label": r["label"],
                         "source": "the single group", "basis": "as in " + name + ".json", "fs": r["fs"],
                         "partner": r["partner"], "real": r["real"], "A": r["T"], "single": True,
                         "basis_vectors": r.get("basis_vectors"), "source_names": r.get("source_names")})
    improper = any(p == 1 for U, p in E.els)
    n_single = len(E.irreps)
    target_spin = None
    if kind == "linear":
        target_spin = (OMEGA_MAX2 + 1) // 2
    def done():
        nsp = len(E.irreps) - n_single
        return (target_spin is None and E.complete()) or (target_spin is not None and nsp >= target_spin)

    for eps in ((1, -1) if improper else (1,)):
        j2 = 1
        while not done() and j2 <= 41:
            before = len(E.irreps)
            E.add_from(spinor_rep(E.els, j2, eps), [f"|{j2}/2,{(j2 - 2 * k)}/2>" for k in range(j2 + 1)],
                       f"j = {j2}/2" + ("" if eps == 1 else ", parity -1"))
            Asrc = time_rev_src(j2)
            for r in E.irreps[before:]:
                r["j2"], r["eps"], r["single"] = j2, eps, False
                Bm = [list(x) for x in zip(*r["B"])]
                A = L.mm(L.mm(L.dag(Bm), Asrc), L.conjm(Bm))
                r["A"] = A if L.is_unitary(A) else None
            j2 += 2
            if eps == 1 and j2 > 15 and target_spin is None:
                break
        if done():
            break
    if not done():
        raise RuntimeError(f"{name}: spinor irreps not found")
    # labels and indicators of the spinor irreps
    for r in E.irreps[n_single:]:
        r["fs"] = GG.fs_of(E, r)
        r["real"] = all(abs(complex(v).imag) < 1e-13 for M in r["matrices"] for row in M for v in row)
        if kind == "linear":
            Cn = E.find(GG.rot3(GG.Z, 2 * math.pi / GG.NLIN))
            om2 = round(2 * math.acos(max(-1, min(1, r["chi"][Cn].real / 2))) * GG.NLIN / (2 * math.pi))
            r["label"] = f"E{om2}/2"
            r["omega2"] = om2
            continue
        base = f"{LETTER.get(r['dim'], 'D' + str(r['dim']))}{r['j2']}/2"
        r["label"] = base + ("" if r["eps"] == 1 else "-")
    # complex pairs and collisions
    seen = {}
    for r in E.irreps[n_single:]:
        seen.setdefault(r["label"], []).append(r)
    for lab, rs in seen.items():
        if len(rs) > 1:
            if all(x["fs"] == 0 for x in rs) and len(rs) == 2:
                ref = next(k for k in range(E.n) if abs(rs[0]["chi"][k].imag) > 1e-6)
                for x in rs:
                    x["label"] = lab + ("(1)" if x["chi"][ref].imag > 0 else "(2)")
            else:
                for i, x in enumerate(rs):
                    x["label"] = lab + "abcdefgh"[i]
    for r in E.irreps[n_single:]:
        r["partner"] = None
        if r["fs"] == 0:
            r["A"] = None
            for s in E.irreps:
                if s is not r and max(abs(a.conjugate() - b) for a, b in zip(r["chi"], s["chi"])) < 1e-6:
                    r["partner"] = s["label"]
    labels = [r["label"] for r in E.irreps]
    assert len(set(labels)) == len(labels), labels
    if kind == "linear":
        E.irreps = E.irreps[:n_single] + sorted(E.irreps[n_single:], key=lambda r: r["omega2"])
    # couplings
    irr = E.irreps
    cps = []
    for x in irr:
        for y in irr:
            Ds = None
            for z in irr:
                m = GG.mult_of(E, x, y, z)
                if not m:
                    continue
                if Ds is None:
                    Ds = [L.kron(A, B) for A, B in zip(x["matrices"], y["matrices"])]
                dx, dy = x["dim"], y["dim"]
                N = dx * dy
                unit = lambda i, j: [1.0 if k == i * dy + j else 0.0 for k in range(N)]
                r2 = 1 / math.sqrt(2)
                if x is y:
                    cands = [((i, j, +1), [r2 * (a + b) if i != j else a for a, b in zip(unit(i, j), unit(j, i))])
                             for i in range(dx) for j in range(i, dx)]
                    cands += [((i, j, -1), [r2 * (a - b) for a, b in zip(unit(i, j), unit(j, i))])
                              for i in range(dx) for j in range(i + 1, dx)]
                else:
                    cands = [((i, j), unit(i, j)) for i in range(dx) for j in range(dy)]
                Bs, how = GG.copies(E, Ds, z, cands, m)
                rf = False
                syms = [h[2] for h in how] if x is y else None
                if x["A"] is not None and y["A"] is not None and z["A"] is not None:
                    Ax, Ay, Az = (L.mat(q["A"]) if isinstance(q["A"][0][0], list) else q["A"] for q in (x, y, z))
                    if x is y:
                        out = []
                        for sg in (1, -1):
                            part = [B for B, s in zip(Bs, syms) if s == sg]
                            if part:
                                rfp = real_form(part, Ax, Ay, Az)
                                out.append(rfp)
                        if all(o is not None for o in out):
                            Bs = [B for o in out for B in o]
                            syms = sorted(syms, reverse=True)
                            rf = True
                    else:
                        rfp = real_form(Bs, Ax, Ay, Az)
                        if rfp is not None:
                            Bs, rf = rfp, True
                Bs = [GG.clean(B) for B in Bs]
                c = {"x": x["label"], "y": y["label"], "z": z["label"], "mult": m, "sym": syms,
                     "real_form": rf, "cg": [L.enc_mat(B) for B in Bs]}
                ex = [L.ssq_mat(B) for B in Bs]
                if all(e is not None for e in ex):
                    c["cg_ssq"] = ex
                cps.append(c)
    cgd = {(c["x"], c["y"], c["z"]): [L.mat(B) for B in c["cg"]] for c in cps}
    dim = {r["label"]: r["dim"] for r in irr}
    if kind == "linear":
        subset = [r["label"] for r in irr if (r.get("single") and r["label"] in
                                              [s["label"] for s in single["irreps"]][:6]) or
                  (not r.get("single") and r["omega2"] <= OMEGA_SIX2)]
    else:
        subset = labels
    six = GG.six_all(E, cgd, labels, dim, subset)
    # subduction of the spinors |j m> (j <= 7/2) into the spinor irreps
    sub = []
    for j2 in (1, 3, 5, 7):
        for eps in ((1, -1) if improper else (1,)):
            Ds = spinor_rep(E.els, j2, eps)
            for z in irr[n_single:]:
                m = round((sum(L.trace(D) * complex(c).conjugate() for D, c in zip(Ds, z["chi"])) / E.n).real)
                if not m:
                    continue
                cands = [(f"|{j2}/2,{j2 - 2 * i}/2>", [1.0 if k == i else 0.0 for k in range(j2 + 1)])
                         for i in range(j2 + 1)]
                Bs, how = GG.copies(E, Ds, z, cands, m)
                for c, (B, h) in enumerate(zip(Bs, how)):
                    sub.append({"from": f"j={j2}/2" + ("" if eps == 1 else ",-"), "to": z["label"], "copy": c,
                                "seed": h, "C": L.enc_mat(GG.clean(B))})
    irreps = []
    for r in irr:
        A = r["A"]
        if A is not None and isinstance(A[0][0], list):
            A = L.mat(A)
        irreps.append({"label": r["label"], "dim": r["dim"], "fs": r["fs"], "spinor": not r.get("single"),
                       "parity": None, "real": r["real"], "partner": r["partner"],
                       "matrices": [L.enc_mat(M) for M in r["matrices"]],
                       "T": None if A is None else L.enc_mat(GG.clean(A)),
                       "basis": (f"as in {name}.json" if r.get("single") else
                                 f"first found in {r['source']}: {r['basis']}")})
    inv = any(p == 1 and L.maxdiff(GG.space_op((U, p)), [[-1 if i == j else 0 for j in range(3)] for i in range(3)])
              < 1e-9 for U, p in E.els)
    t = {"format": L.FORMAT, "kind": "group", "name": name + "*",
         "description": f"the double group {name}* (spin-orbitals; hexpr convention (b)); single-valued irreps as in "
                        f"{name}.json, spinor irreps from |j m>" +
                        (f"; linear: spinors Omega <= {OMEGA_MAX2}/2, 6-Gamma for Lambda <= 4, Omega <= "
                         f"{OMEGA_SIX2}/2" if kind == "linear" else ""),
         "convention": __doc__.split("Usage:")[0].strip(),
         "generator": "tools/gen_double.py",
         "lean": ["SpinRestrict", "OStar", "IStar", "DicCh", "DicCoup", "DicOdd", "TStar", "ProdCorep", "ProdOStar",
                  "Kramers", "TimeConj", "CNine", "ParNine", "PullSys"],
         "group": {"order": E.n, "elements": [[L.enc_mat(U), p] for U, p in E.els], "double": True,
                   "inversion": inv, "abelian": all(E.mul[i][j] == E.mul[j][i] for i in range(E.n)
                                                   for j in range(E.n)),
                   "parity_product_of": None, "truncated": kind == "linear",
                   "operations": [L.enc_mat(GG.space_op(g)) for g in E.els]},
         "irreps": irreps, "couplings": cps, "six": six, "subduction": sub}
    return t


def make_product(name, base_name):
    base = L.load(os.path.join(TAB, f"{base_name}_double.json"))
    t = GG.make_product(name, base)
    t["name"] = name + "*"
    t["group"]["double"] = True
    t["group"]["parity_product_of"] = base_name + "_double"
    t["description"] = (f"{name}* = {base_name}* x C_i, the parity product of {base_name}_double.json (the inversion "
                        f"does not act on the spin)")
    t["generator"] = "tools/gen_double.py"
    # spinor subductions with parity (the j of an orbital l +- 1/2 has the parity (-1)^l): recompute
    E = GG.Engine.__new__(GG.Engine)
    E.els = [(U, p) for U, p in t["group"]["elements"]]
    E.els = [(L.mat(U), p) for U, p in E.els]
    E.n, E.double, E.name = len(E.els), True, name
    E.irreps = [{"label": r["label"], "dim": r["dim"], "matrices": [L.mat(M) for M in r["matrices"]]}
                for r in t["irreps"]]
    for r in E.irreps:
        r["chi"] = [L.trace(M) for M in r["matrices"]]
    sub = []
    for j2 in (1, 3, 5, 7):
        for eps in (1, -1):
            Ds = spinor_rep(E.els, j2, eps)
            for z in E.irreps:
                m = round((sum(L.trace(D) * complex(c).conjugate() for D, c in zip(Ds, z["chi"])) / E.n).real)
                if not m:
                    continue
                cands = [(f"|{j2}/2,{j2 - 2 * i}/2>", [1.0 if k == i else 0.0 for k in range(j2 + 1)])
                         for i in range(j2 + 1)]
                Bs, how = GG.copies(E, Ds, z, cands, m)
                for c, (B, h) in enumerate(zip(Bs, how)):
                    sub.append({"from": f"j={j2}/2" + ("" if eps == 1 else ",-"), "to": z["label"], "copy": c,
                                "seed": h, "C": L.enc_mat(GG.clean(B))})
    t["subduction"] = [s for s in t["subduction"] if s["from"].startswith("l=")] + sub
    return t


def main(names):
    todo = names or CORES + list(PRODUCTS)
    for name in todo:
        if name in PRODUCTS:
            t = make_product(name, PRODUCTS[name])
        else:
            t = make_double(name)
        path = os.path.join(TAB, f"{name}_double.json")
        L.dump(t, path)
        print(f"{name}*: |G| = {t['group']['order']}, irreps "
              + " ".join(f"{r['label']}({r['dim']})" for r in t["irreps"])
              + f"; {len(t['couplings'])} couplings ({sum(c.get('real_form', False) for c in t['couplings'])} real"
                f" form), {len(t['six'])} 6-Gamma, {len(t['subduction'])} subductions")


if __name__ == "__main__":
    main(sys.argv[1:])
