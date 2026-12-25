"""Branching tables (format `leanfs-table/1`, kind "branching"): a point group G (or its double group) restricted to a
subgroup H, between the conventions of two group tables. Standard library only, deterministic.

Contents of tables/lf/branch_<G>_<H>.json (and ..._double.json):
  * "frame" [U, 0], U in SU(2): H is turned into G by h = (V, p) -> (U V U^+, p). It is the identity when the axes of the
    two tables agree; otherwise the axes of H lie along other axes of G (D3 in O: its z is [1 1 1]).
  * "embedding": for every element of the table of H the number of its image in the table of G.
  * "branches": for every irrep X of G the irreps Y of H in it, copy by copy, with the matrix C (dim X rows, dim Y
    columns), an isometric intertwiner:   rho_X(image of h) C = C rho_Y(h).   All the C of one X side by side are a unitary
    matrix: the columns are the H-adapted basis of X.
    Rule: as in tools/gen_groups.py, projections of the basis vectors of X in order, orthogonalized; if X and Y have a
    time reversal, C is put in real form (A_X conj(C) = C A_Y), with the sign rule of tools/gen_double.py. So for real
    irreps C is real, and only a sign is left for a branch that occurs once (LeanFS `OrbShell.linear_realType`).
  * "factors": the couplings of G in terms of those of H (isoscalar factors, "3jm factors" of the chain): for the coupling
    B_r : Z -> X (x) Y of G and branches a in X, b in Y, c in Z,
        (C_a^+ (x) C_b^+) B_r C_c = sum_s f_s B^H_s,   f_s = tr(B^H_s^+ (C_a^+ (x) C_b^+) B_r C_c) / dim c,
    listed as [a, b, c, s, f] with a, b, c the numbers of the branches in "branches" of x, y, z. This is the gauge matrix
    of LeanFS (`Corep.Decomp`, `gaugeMat`) between the two bases of X (x) Y made of the couplings of G and of H. They are
    orthogonal: for fixed x, y, (a, b, s, c's irrep) against (z, r, copy c) the matrix is unitary.
  * A product G x C_i in a product H x C_i is written "parity_product_of": the same numbers with the parities multiplied.
Linear groups: every Lambda is an irrep of the infinite group (tools/lflinear.py), so any point group on the axis can be
H although the table of C_inf_v is stored on C25v; Lambda <= 4, Omega <= 7/2.
  * tables/lf/branch_SU2_<G>_double.json: the same from the sphere, SU(2) > G* (O(3)* > G* if G has improper elements):
    the first step of every chain, from the atom to the molecule. The irreps are "l=0" .. "l=4" (the real harmonics in the
    order of the group tables, parity (-1)^l) and "j=1/2" .. "j=7/2" (|j m>, m = j..-j, parity +); for improper G also
    "l=1,ax", ... (parity -(-1)^l, e.g. the rotations = the orbital angular momentum) and "j=1/2,-", ... (parity -). The
    couplings are the Clebsch-Gordan coefficients of Condon and Shortley in these bases, times i^(l - l1 - l2) (l, l1, l2
    the integer ones among the three; half-integer ones count 0), which makes them real between real harmonics and puts
    them in real form in general.
Usage: python tools/gen_branch.py [G:H ...] [--single | --double]
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import lftab as L  # noqa: E402
import gen_groups as GG  # noqa: E402
import gen_double as GD  # noqa: E402
import lflinear as LL  # noqa: E402

TAB = os.path.join(ROOT, "tables", "lf")
# products: both G x C_i and H x C_i, from the pair of cores
PRODUCTS = [("Oh", "D4h", "O", "D4"), ("Oh", "Th", "O", "T"), ("Oh", "D3d", "O", "D3"), ("D4h", "D2h", "D4", "D2"),
            ("Th", "D2h", "T", "D2"), ("D6h", "D3d", "D6", "D3"), ("D6h", "D2h", "D6", "D2"),
            ("Ih", "D5d", "I", "D5"), ("Ih", "D3d", "I", "D3"), ("Ih", "Th", "I", "T"),
            ("D4h", "C4h", "D4", "C4"), ("D2h", "C2h", "D2", "C2"), ("D3d", "S6", "D3", "C3")]
PAIRS = [("O", "D4"), ("O", "T"), ("O", "D3"), ("D4", "D2"), ("T", "D2"), ("D6", "D3"), ("D6", "D2"),
         ("I", "D5"), ("I", "D3"), ("I", "T"), ("D4", "C4"), ("D2", "C2"), ("D3", "C3"),
         ("Oh", "Td"), ("Oh", "O"), ("Td", "D2d"), ("Td", "C3v"), ("Td", "T"), ("D2d", "C2v"), ("D2d", "D2"),
         ("D4h", "C4v"), ("D4h", "D2d"), ("D2h", "C2v"), ("D6h", "C6v"), ("D6h", "D3h"),
         ("D3h", "C3v"), ("D3h", "C2v"), ("C4v", "C2v"), ("C6v", "C3v"), ("C6v", "C2v"), ("C3v", "Cs"), ("C2v", "Cs"),
         ("Cinfv", "C2v"), ("Cinfv", "C3v"), ("Cinfv", "C4v"), ("Cinfv", "C6v"),
         ("Dinfh", "D2h"), ("Dinfh", "D4h"), ("Dinfh", "D6h")]
SPHERE = ["O", "Td", "T", "I", "D4", "D2d", "C4v", "D3", "C3v", "D3h", "D6", "C6v", "D2", "C2v", "Cinfv"]
LAM, OM2 = 4, 7


def cgc(j1, m1, j2, m2, J, M):
    """<j1 m1 j2 m2|J M>, doubled values, Condon-Shortley."""
    f = math.factorial
    if m1 + m2 != M or (j1 + j2 + J) % 2 or not abs(j1 - j2) <= J <= j1 + j2 or max(abs(m1) - j1, abs(m2) - j2,
                                                                                  abs(M) - J) > 0:
        return 0.0
    pre = (J + 1) * f((j1 + j2 - J) // 2) * f((j1 - j2 + J) // 2) * f((J - j1 + j2) // 2) / f((j1 + j2 + J) // 2 + 1)
    pre *= (f((j1 + m1) // 2) * f((j1 - m1) // 2) * f((j2 + m2) // 2) * f((j2 - m2) // 2) * f((J + M) // 2) *
            f((J - M) // 2))
    s = 0.0
    for k in range((j1 + j2 + J) // 2 + 1):
        d = [k, (j1 + j2 - J) // 2 - k, (j1 - m1) // 2 - k, (j2 + m2) // 2 - k, (J - j2 + m1) // 2 + k,
             (J - j1 - m2) // 2 + k]
        if min(d) >= 0:
            s += (-1) ** k / math.prod(f(x) for x in d)
    return math.sqrt(pre) * s


class Sphere:
    """SU(2), or O(3)* if improper: an object like Grp with the irreps l = 0..4, j = 1/2..7/2."""

    def __init__(self, improper):
        self.name = self.file = "SU2"
        self.double, self.linear, self.improper = True, False, improper
        self.J = {}                                       # label -> (2j, sign of the improper elements)
        for l in range(5):
            self.J[f"l={l}"] = (2 * l, (-1) ** l)
            if improper:
                self.J[f"l={l},ax"] = (2 * l, -(-1) ** l)
        for j2 in (1, 3, 5, 7):
            self.J[f"j={j2}/2"] = (j2, 1)
            if improper:
                self.J[f"j={j2}/2,-"] = (j2, -1)
        self.labels = list(self.J)
        self.dim = {a: v[0] + 1 for a, v in self.J.items()}
        self.r = {a: {"T": L.ident(v[0] + 1) if v[0] % 2 == 0 else GD.time_rev_src(v[0])} for a, v in self.J.items()}
        self.C = {a: L.real_C(v[0] // 2) if v[0] % 2 == 0 else L.ident(v[0] + 1) for a, v in self.J.items()}
        self.cg = {}
        for x, (a, p) in self.J.items():
            for y, (b, q) in self.J.items():
                for z, (c, r) in self.J.items():
                    if (a + b + c) % 2 or not abs(a - b) <= c <= a + b or (improper and p * q != r):
                        continue
                    B = [[cgc(a, a - 2 * i, b, b - 2 * j, c, c - 2 * k) for k in range(c + 1)]
                         for i in range(a + 1) for j in range(b + 1)]
                    B = L.mm(L.mm(L.dag(L.kron(self.C[x], self.C[y])), B), self.C[z])
                    e = sum(s * (v // 2) for s, v in ((1, c), (-1, a), (-1, b)) if v % 2 == 0)
                    ph = (1, 1j, -1, -1j)[e % 4]
                    self.cg[(x, y, z)] = [[[ph * v for v in row] for row in B]]

    def rep(self, a, g):
        j2, sg = self.J[a]
        s = sg if g[1] else 1
        M = L.mm(L.mm(L.dag(self.C[a]), L.wigner(j2, g[0])), self.C[a])
        return [[s * v for v in row] for row in M]


def dag2(U):
    return [[complex(U[j][i]).conjugate() for j in range(2)] for i in range(2)]


class Grp:
    """A table with its couplings (parities expanded)."""

    def __init__(self, name, double):
        self.name, self.double = name, double
        self.file = name + ("_double" if double else "")
        t = L.load(os.path.join(TAB, self.file + ".json"))
        self.t, self.els = t, t["group"]["elements"]
        self.linear = name in ("Cinfv", "Dinfh")
        self.labels = [r["label"] for r in t["irreps"]]
        self.r = {r["label"]: r for r in t["irreps"]}
        self.dim = {a: self.r[a]["dim"] for a in self.labels}
        par = t["group"].get("parity_product_of")
        if par:
            base = L.load(os.path.join(TAB, par + ".json"))
            self.cg = {k: v for k, v in L.expand_parity(t, base)[0].items() if all(x in self.r for x in k)}
        else:
            self.cg = t["_cg"]
        self.idx = {L.ukey(U, p, not double): i for i, (U, p) in enumerate(self.els)}
        if self.linear:
            self.lin = LL.Linear(name == "Dinfh")
            self.labels = [a for a in self.labels if self.small(a)]
            self.check_linear()

    def small(self, a):
        return int(a[1:a.index("/")]) <= OM2 if "/" in a else self.lin.lam(a) <= LAM

    def rep(self, a, g):
        """The matrix of the operation g = (U, p) on the irrep a."""
        if not self.linear:
            i = self.idx.get(L.ukey(g[0], g[1], not self.double))
            return None if i is None else self.r[a]["matrices"][i]
        return self.linear_rep(a, g)

    def linear_rep(self, a, g):
        U, p = g
        sgn = 1
        if self.name == "Dinfh":
            par = a[5] if a.startswith("Sigma") else a.replace("/2", "").rstrip("-")[-1]
            on_axis = abs(U[0][1]) < 1e-9
            # D_inf_h = C_inf_v x C_i: C_inf_v has the rotations about z (p = 0) and the planes (p = 1)
            if (p == 0) != on_axis:
                if par == "u":
                    sgn = -1
                p = 1 - p
        if "/" in a:
            om2 = int(a[1:a.index("/")])
            D = L.wigner(om2, U)
            M = [[D[i][j] for j in (0, om2)] for i in (0, om2)]
        elif p == 0:
            al = 2 * math.atan2(complex(U[1][1]).imag, complex(U[1][1]).real)
            M = self.lin.rep(a, al, False)
        else:
            # a plane through z: R = -(C2 about n), n = (cos t, sin t, 0); the plane is sigma_xz turned by t - pi/2,
            # R = Rot(2 (t - pi/2)) sigma_xz = sigma_xz Rot(-2 (t - pi/2))
            t = math.atan2((-complex(U[0][1])).real, -complex(U[0][1]).imag)
            M = self.lin.rep(a, -2 * (t - math.pi / 2), True)
        return [[sgn * v for v in row] for row in M]

    def check_linear(self):
        for a in self.labels:
            for i, g in enumerate(self.els):
                assert L.maxdiff(self.linear_rep(a, g), self.r[a]["matrices"][i]) < 1e-9, (self.name, a, i)


def frames(G, H):
    """Candidates for the frame: the identity, then the turns that bring z and x of H onto axes of G."""
    yield [[1 + 0j, 0j], [0j, 1 + 0j]]
    yield GG.su2((0, 0, 1), math.pi / 4)
    yield GG.su2((0, 0, 1), math.pi / 2)
    phi = GG.PHI
    zs = [(1, 1, 1), (0, 1, phi), (1, 0, 0), (0, 1, 0), (1, 1, 0)]
    perp = [(1, -1, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (0, phi, -1), (1, phi - 1, -phi),
            (1, -phi, phi - 1)]
    for z in zs:
        nz = math.sqrt(sum(v * v for v in z))
        z = [v / nz for v in z]
        for w in perp:
            c = sum(a * b for a, b in zip(z, w))
            if abs(c) > 1e-9:
                continue
            nw = math.sqrt(sum(v * v for v in w))
            w = [v / nw for v in w]
            y = [z[1] * w[2] - z[2] * w[1], z[2] * w[0] - z[0] * w[2], z[0] * w[1] - z[1] * w[0]]
            for x, yy in ((w, y), (y, [-v for v in w])):
                R = [[x[i], yy[i], z[i]] for i in range(3)]
                yield su2_of(R)


def su2_of(R):
    """The lift of the rotation R with a positive trace (or first positive component of the axis)."""
    q0 = math.sqrt(max(0.0, 1 + R[0][0] + R[1][1] + R[2][2])) / 2
    if q0 > 1e-6:
        q = [q0, (R[2][1] - R[1][2]) / (4 * q0), (R[0][2] - R[2][0]) / (4 * q0), (R[1][0] - R[0][1]) / (4 * q0)]
    else:
        k = max(range(3), key=lambda i: R[i][i])
        v = [0.0, 0.0, 0.0]
        v[k] = math.sqrt(max(0.0, (1 + R[k][k]) / 2))
        for j in range(3):
            if j != k:
                v[j] = R[j][k] / (2 * v[k])
        q = [0.0] + v
    a, b, c, d = q
    return [[complex(a, -d), complex(-c, -b)], [complex(c, -b), complex(a, d)]]


def turned(u, g):
    return (GG.mul2(GG.mul2(u, g[0]), dag2(u)), g[1])


def find_frame(G, H):
    for u in frames(G, H):
        im = [turned(u, h) for h in H.els]
        if G.linear:
            ok = all(abs(g[0][0][1]) < 1e-9 or abs(g[0][0][0]) < 1e-9 for g in im)
            if G.name == "Cinfv":
                ok = ok and all((g[1] == 0) == (abs(g[0][0][1]) < 1e-9) for g in im)
        else:
            ok = all(L.ukey(g[0], g[1], not G.double) in G.idx for g in im)
        if ok:
            return u, im
    raise RuntimeError(f"no frame for {H.name} in {G.name}")


def branches(G, H, im):
    E = type("E", (), {})()
    E.n, E.name = len(H.els), f"{G.name}:{H.name}"
    out = {}
    for x in G.labels:
        d = G.dim[x]
        Ds = [G.rep(x, g) for g in im]
        lst = []
        for y in H.labels:
            rz = H.r[y]
            chi = [L.trace(M) for M in rz["matrices"]]
            m = round((sum(L.trace(D) * complex(c).conjugate() for D, c in zip(Ds, chi)) / E.n).real)
            if not m:
                continue
            cands = [(i, [1.0 if k == i else 0.0 for k in range(d)]) for i in range(d)]
            Bs, _ = GG.copies(E, Ds, rz, cands, m)
            AX, AY = G.r[x].get("T"), rz.get("T")
            if AX is not None and AY is not None:
                rf = GD.real_form(Bs, AX, [[1.0]], AY)
                assert rf is not None, (E.name, x, y)
                Bs = rf
            for c, B in enumerate(Bs):
                lst.append((y, c, GG.clean(B)))
        assert sum(H.dim[y] for y, _, _ in lst) == d, (E.name, x)
        out[x] = lst
    return out


def factors(G, H, br):
    """{(x, y, z, r): [[a, b, c, s, f], ...]}"""
    out = {}
    for (x, y, z), Bs in G.cg.items():
        if not (x in br and y in br and z in br):
            continue
        for r, B in enumerate(Bs):
            ent = []
            for c, (zc, _, Cc) in enumerate(br[z]):
                BC = L.mm(B, Cc)
                for a, (xa, _, Ca) in enumerate(br[x]):
                    for b, (yb, _, Cb) in enumerate(br[y]):
                        hs = H.cg.get((xa, yb, zc))
                        if not hs:
                            continue
                        K = L.mm(L.dag(L.kron(Ca, Cb)), BC)
                        for s, Bh in enumerate(hs):
                            f = L.trace(L.mm(L.dag(Bh), K)) / H.dim[zc]
                            if abs(f) > 1e-10:
                                ent.append([a, b, c, s, f])
            out[(x, y, z, r)] = ent
    return out


def make(gname, hname, double):
    H = Grp(hname, double)
    if gname == "SU2":
        G = Sphere(any(p for _, p in H.els))
        u, im = [[1 + 0j, 0j], [0j, 1 + 0j]], H.els
    else:
        G = Grp(gname, double)
        u, im = find_frame(G, H)
    br = branches(G, H, im)
    fac = factors(G, H, br)
    ident = L.maxdiff(u, [[1, 0], [0, 1]]) < 1e-12
    t = {"format": L.FORMAT, "kind": "branching", "name": f"{G.file} > {H.file}",
         "group": G.file + (".json" if gname != "SU2" else ""), "subgroup": H.file + ".json", "double": double,
         "frame": [L.enc_mat(u), 0], "same_axes": ident,
         "embedding": None if G.linear or gname == "SU2" else [G.idx[L.ukey(g[0], g[1], not double)] for g in im],
         "branches": [], "factors": []}
    for x in G.labels:
        for y, c, C in br[x]:
            e = {"from": x, "to": y, "copy": c, "C": L.enc_mat(C)}
            ex = L.ssq_mat(C)
            if ex is not None:
                e["C_ssq"] = ex
            t["branches"].append(e)
    for (x, y, z, r), ent in fac.items():
        t["factors"].append({"x": x, "y": y, "z": z, "r": r, "f": [[a, b, c, s, L.enc_num(f)] for a, b, c, s, f in ent]})
    t["convention"] = ("rho_G(image of h) C = C rho_H(h); (C_a^+ x C_b^+) B_r C_c = sum_s f_s B^H_s; see "
                       "tools/gen_branch.py")
    return t


def main(argv):
    args = [a for a in argv if not a.startswith("--")]
    kinds = [False, True]
    if "--single" in argv:
        kinds = [False]
    if "--double" in argv:
        kinds = [True]
    prod = {(g, h): (a, b) for g, h, a, b in PRODUCTS}
    todo = [tuple(a.split(":")) for a in args] if args else PAIRS + list(prod) + [("SU2", h) for h in SPHERE]
    for g, h in todo:
        for dbl in (kinds if g != "SU2" else [True]):
            suf = "_double" if dbl else ""
            out = os.path.join(TAB, f"branch_{g}_{h}{suf}.json")
            if (g, h) in prod:
                a, b = prod[(g, h)]
                t = {"format": L.FORMAT, "kind": "branching", "name": f"{g}{suf} > {h}{suf}", "group": f"{g}{suf}.json",
                     "subgroup": f"{h}{suf}.json", "double": dbl, "parity_product_of": f"branch_{a}_{b}{suf}",
                     "convention": "the branch X -> Y of the cores for (X, g) -> (Y, g) and (X, u) -> (Y, u)"}
            else:
                t = make(g, h, dbl)
            L.dump(t, out)
            print(t["name"], "" if "branches" not in t else
                  f"frame {'identity' if t['same_axes'] else 'turned'}, {len(t['branches'])} branches, "
                  f"{sum(len(f['f']) for f in t['factors'])} factors, {os.path.getsize(out) // 1024} kB", flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
