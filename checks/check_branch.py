#!/usr/bin/env python3
"""The branching tables tables/lf/branch_*.json (tools/gen_branch.py), standard library only.

 1. every table, from the file alone and the two group tables: the embedding is a homomorphism and is the stated turn of
    the axes; every C is an intertwiner for every element; the C of one irrep are a unitary matrix; real form under the
    time reversal; the characters give the number of copies.
 2. the factors: (C_a^+ x C_b^+) B_r C_c = sum_s f_s B^H_s entry by entry (so the list is complete, zeros included), and
    for every pair x, y with all its z in the table the matrix (a, b, s) against (z, r, c), one for every irrep of H, is
    unitary: it is the gauge between two complete sets of couplings of X (x) Y.
 3. chains G > H > K: the product of the C intertwines for K in the composed frame, and the factors computed from that
    product are the sums of products of the two tables, f(G > K) = sum f(G > H) f(H > K) (Racah's factorization), for
    SU(2) > O* > D4* > D2* > C2*, SU(2) > Td* > D2d* > C2v* > Cs*, SU(2) > I* > T* > D2*, O* > D3* > C3*, D4h* > D2h* > C2v*.
 4. the parity products (Oh > D4h, ...): the branches of the cores intertwine for the product tables, both parities.
 5. known correlations: D_inf_h > D2h (linear molecules in a D2h program), Oh > D4h for the d orbitals, SU(2) > O for
    l = 0..4, j = 1/2..7/2.
 Controls: a sign of one C changed; one factor changed; the branches of D3 in O with the axes not turned.
Last line: FAILURES n.
"""
import glob
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lftab as L  # noqa: E402
import gen_branch as B  # noqa: E402

TAB = os.path.join(ROOT, "tables", "lf")
FAILS = 0


def report(msg, ok):
    global FAILS
    FAILS += not ok
    print(("ok   " if ok else "FAIL ") + msg)


_G = {}


def grp(file):
    """The group object of a table name such as O_double."""
    if file not in _G:
        dbl = file.endswith("_double")
        _G[file] = B.Grp(file[:-7] if dbl else file, dbl)
    return _G[file]


def sphere(H):
    key = any(p for _, p in H.els)
    if key not in _G:
        _G[key] = B.Sphere(key)
    return _G[key]


def get(path):
    t = L.load(path)
    H = grp(t["subgroup"][:-5])
    G = sphere(H) if t["group"] == "SU2" else grp(t["group"][:-5])
    br = {}
    for e in t.get("branches", []):
        br.setdefault(e["from"], []).append((e["to"], e["copy"], L.mat(e["C"])))
    fac = {(f["x"], f["y"], f["z"], f["r"]): {(a, b, c, s): complex(*v) if isinstance(v, list) else complex(v)
                                             for a, b, c, s, v in f["f"]} for f in t.get("factors", [])}
    return t, G, H, br, fac


def hcat(Cs):
    return [[v for C in Cs for v in C[i]] for i in range(len(Cs[0]))]


def check_branches(G, H, br, u, emb):
    """Part 1; a list of complaints."""
    bad = []
    im = [B.turned(u, h) for h in H.els]
    if emb is not None:
        for g, i in zip(im, emb):
            if L.ukey(g[0], g[1], not G.double) != L.ukey(*G.els[i], not G.double):
                bad.append("embedding")
        mg, mh = G.t["_mul"], H.t["_mul"]
        if any(emb[mh[i][j]] != mg[emb[i]][emb[j]] for i in range(len(emb)) for j in range(len(emb))):
            bad.append("not a homomorphism")
    for x, lst in br.items():
        Cs = [C for _, _, C in lst]
        if not L.is_unitary(hcat(Cs)) or len(hcat(Cs)) != len(hcat(Cs)[0]):
            bad.append(f"{x} unitary")
        Ds = [G.rep(x, g) for g in im]
        if any(D is None for D in Ds):
            return bad + ["element not in G"]
        for y, c, C in lst:
            for D, M in zip(Ds, H.r[y]["matrices"]):
                if L.maxdiff(L.mm(D, C), L.mm(C, M)) > 1e-8:
                    bad.append(f"{x} > {y} intertwining")
                    break
            AX, AY = G.r[x].get("T"), H.r[y].get("T")
            if AX is not None and AY is not None and L.maxdiff(L.mm(AX, L.conjm(C)), L.mm(C, AY)) > 1e-8:
                bad.append(f"{x} > {y} real form")
    return bad


def check_factors(G, H, br, fac):
    """Part 2; (complaints, number of entries, number of unitary matrices)."""
    bad, n, nu = [], 0, 0
    for (x, y, z, r), f in fac.items():
        Bg = G.cg[(x, y, z)][r]
        for c, (zc, _, Cc) in enumerate(br[z]):
            BC = L.mm(Bg, Cc)
            for a, (xa, _, Ca) in enumerate(br[x]):
                for b, (yb, _, Cb) in enumerate(br[y]):
                    K = L.mm(L.dag(L.kron(Ca, Cb)), BC)
                    for s, Bh in enumerate(H.cg.get((xa, yb, zc), [])):
                        v = f.get((a, b, c, s), 0)
                        n += 1
                        if v:
                            K = [[p - v * q for p, q in zip(r1, r2)] for r1, r2 in zip(K, Bh)]
                    if max(abs(v) for row in K for v in row) > 1e-8:
                        bad.append(f"{x} {y} {z}: {a} {b} {c}")
    want = {(x, y, z, r) for (x, y, z), Bs in G.cg.items() if x in br and y in br and z in br for r in range(len(Bs))}
    if want != set(fac):
        bad.append("couplings missing")
    for x in br:
        for y in br:
            zs = [(z, r) for (p, q, z, r) in fac if (p, q) == (x, y)]
            if sum(G.dim[z] for z, _ in zs) != G.dim[x] * G.dim[y]:
                continue                                   # truncated
            for g in H.labels:
                rows = [(a, b, s) for a, (xa, _, _) in enumerate(br[x]) for b, (yb, _, _) in enumerate(br[y])
                        for s in range(len(H.cg.get((xa, yb, g), [])))]
                cols = [(z, r, c) for z, r in zs for c, (zc, _, _) in enumerate(br[z]) if zc == g]
                if not rows and not cols:
                    continue
                M = [[fac[(x, y, z, r)].get((a, b, c, s), 0) for z, r, c in cols] for a, b, s in rows]
                nu += 1
                if len(rows) != len(cols) or not L.is_unitary(M):
                    bad.append(f"{x} {y} > {g}: not unitary")
    return bad, n, nu


files = sorted(glob.glob(os.path.join(TAB, "branch_*.json")))
tabs = {os.path.basename(p)[7:-5]: get(p) for p in files}
core = {k: v for k, v in tabs.items() if "parity_product_of" not in v[0]}
prods = {k: v for k, v in tabs.items() if k not in core}

bad1, bad2, nb, nf, nu = [], [], 0, 0, 0
for k, (t, G, H, br, fac) in core.items():
    u = L.mat(t["frame"][0])
    e = check_branches(G, H, br, u, t["embedding"])
    bad1 += [k + ": " + m for m in e]
    nb += len(t["branches"])
    e, n, m = check_factors(G, H, br, fac)
    bad2 += [k + ": " + m for m in e]
    nf, nu = nf + n, nu + m
report(f"1. {len(core)} tables, {nb} branches: homomorphism, intertwiners, unitary, real form {bad1[:3]}",
       not bad1 and len(core) >= 80)
report(f"2. the factors give the couplings of G in those of H ({nf} entries), {nu} unitary gauge matrices {bad2[:3]}",
       not bad2 and nu > 5000)


def parity_expand(t):
    """A product table as branches for the product groups."""
    tc = core[t["parity_product_of"][7:]]
    return {L.parity_label(x, p): [(L.parity_label(y, p), c, C) for y, c, C in lst]
            for x, lst in tc[3].items() for p in "gu"}, L.mat(tc[0]["frame"][0])


def chain(names):
    """Part 3 for a chain of table names."""
    bad, cnt, cplx = [], 0, False
    t, G, H, br, fac = tabs[names[0]]
    if "parity_product_of" in t:
        br, u = parity_expand(t)
        fac = None
    else:
        u = L.mat(t["frame"][0])
    for nm in names[1:]:
        t2, H2, K, br2, _ = tabs[nm]
        assert H2 is H, names
        fac2 = tabs[nm][4]
        if fac is None:
            fac = {k: {(a, b, c, s): v for a, b, c, s, v in e} for k, e in B.factors(G, H, br).items()}
        u2 = L.mat(t2["frame"][0])
        new, where = {}, {}
        for x, lst in br.items():
            cop = {}
            new[x] = []
            for a, (y, _, C) in enumerate(lst):
                for a2, (z, _, C2) in enumerate(br2[y]):
                    cop[z] = cop.get(z, -1) + 1
                    where[(x, a, a2)] = len(new[x])
                    new[x].append((z, cop[z], L.mm(C, C2)))
        u = B.GG.mul2(u, u2)
        # through a complex pair (E(1), E(2) of T) the copies are unitary combinations, not in real form
        cplx = cplx or any(H.r[y].get("T") is None for lst in br.values() for y, _, _ in lst)
        bad += [m for m in check_branches(G, K, new, u, None) if not (cplx and "real form" in m)]
        direct = B.factors(G, K, new)
        comp = {}
        by = {}
        for (x, y, z, r), f in fac2.items():
            for (a, b, c, s), v in f.items():
                by.setdefault((x, y, z, r), []).append((a, b, c, s, v))
        for (x, y, z, r), f in fac.items():
            out = {}
            for (a, b, c, s), v in f.items():
                for a2, b2, c2, s2, w in by.get((br[x][a][0], br[y][b][0], br[z][c][0], s), []):
                    key = (where[(x, a, a2)], where[(y, b, b2)], where[(z, c, c2)], s2)
                    out[key] = out.get(key, 0) + v * w
            comp[(x, y, z, r)] = out
        for k, e in direct.items():
            d = {(a, b, c, s): v for a, b, c, s, v in e}
            for q in set(d) | set(comp[k]):
                cnt += 1
                if abs(d.get(q, 0) - comp[k].get(q, 0)) > 1e-8:
                    bad.append(f"{names}: factor {k} {q}")
        H, br, fac = K, new, comp
    return bad, cnt


bad3, n3 = [], 0
CH = [["SU2_O_double", "O_D4_double", "D4_D2_double", "D2_C2_double"],
      ["SU2_Td_double", "Td_D2d_double", "D2d_C2v_double", "C2v_Cs_double"],
      ["SU2_I_double", "I_T_double", "T_D2_double"], ["O_D3_double", "D3_C3_double"], ["O_D3", "D3_C3"],
      ["D4h_D2h_double", "D2h_C2v_double"], ["Cinfv_C4v_double", "C4v_C2v_double"]]
for c in CH:
    e, n = chain(c)
    bad3 += e
    n3 += n
report(f"3. {len(CH)} chains: composed intertwiners, factors of the composition = sums of products ({n3} numbers)"
       f" {bad3[:2]}", not bad3 and n3 > 10000)

bad4 = []
for k, (t, G, H, _, _) in prods.items():
    br, u = parity_expand(t)
    bad4 += [k + ": " + m for m in check_branches(G, H, br, u, None)]
report(f"4. {len(prods)} parity products: the branches of the cores, both parities {bad4[:3]}",
       not bad4 and len(prods) == 26)


def corr(name, x):
    t = tabs[name]
    br = t[3] if t[3] else parity_expand(t[0])[0]
    return " ".join(sorted(y for y, _, _ in br[x]))


known = [("Dinfh_D2h", {"Sigmag+": "Ag", "Sigmag-": "B1g", "Piu": "B2u B3u", "Pig": "B2g B3g", "Deltag": "Ag B1g",
                        "Sigmau+": "B1u", "Sigmau-": "Au", "Deltau": "Au B1u", "Phiu": "B2u B3u"}),
         ("Oh_D4h", {"Eg": "A1g B1g", "T2g": "B2g Eg", "T1u": "A2u Eu", "T2u": "B2u Eu", "A2g": "B1g"}),
         ("Cinfv_C2v", {"Sigma+": "A1", "Sigma-": "A2", "Pi": "B1 B2", "Delta": "A1 A2"}),
         ("SU2_O_double", {"l=0": "A1", "l=1": "T1", "l=2": "E T2", "l=3": "A2 T1 T2", "l=4": "A1 E T1 T2",
                           "j=1/2": "E1/2", "j=3/2": "G3/2", "j=5/2": "E5/2 G3/2", "j=7/2": "E1/2 E5/2 G3/2"}),
         ("O_D4_double", {"E1/2": "E1/2", "E5/2": "E3/2", "G3/2": "E1/2 E3/2"}),
         ("Td_D2d", {"T2": "B2 E", "E": "A1 B1", "T1": "A2 E"})]
w = [(n, x, corr(n, x), y) for n, d in known for x, y in d.items() if corr(n, x) != y]
report(f"5. known correlations ({sum(len(d) for _, d in known)}) {w}", not w)

# controls
t, G, H, br, fac = core["O_D3"]
u = L.mat(t["frame"][0])
br2 = {x: [(y, c, [row[:] for row in C]) for y, c, C in lst] for x, lst in br.items()}
C = br2["T1"][0][2]
i = next(i for i in range(3) if abs(C[i][0]) > 0.1)
C[i][0] = -C[i][0]
c1 = check_branches(G, H, br2, u, None)
f2 = {k: dict(v) for k, v in fac.items()}
k = ("T1", "T2", "E", 0)
q = next(iter(f2[k]))
f2[k][q] = -f2[k][q]
c2 = check_factors(G, H, br, f2)[0]
c3 = check_branches(G, H, br, [[1, 0], [0, 1]], None)
report(f"controls: a sign in C ({len(c1)} complaints), a sign in the factors ({len(c2)}), axes not turned ({c3[:1]})",
       bool(c1) and bool(c2) and bool(c3))
print(f"FAILURES {FAILS}")
sys.exit(1 if FAILS else 0)
