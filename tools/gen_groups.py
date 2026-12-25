"""Group tables in the format `leanfs-table/1` (`tools/lftab.py`) for the point groups used by hexpr, generated from
the generators. Standard library only, deterministic (seeded).

Groups. A point group is given by generators (U, p), U in SU(2), p the parity (as in checks/check_point_groups.py):
the operation in space is R(U) for p = 0 and -R(U) (inversion times R(U)) for p = 1. A single (spatial) group keeps
one lift of each operation (products modulo U -> -U). The linear groups are represented by C_Nv with N = 25: its
irreps Sigma+, Sigma-, E_L (L <= 12) are those of C_inf_v restricted, and the table keeps L <= 8 (couplings) and
L <= 4 (6-Gamma), where no product reaches L >= 13 ("truncated": true). Groups G x C_i are written as the parity
product of the table of G ("parity_product_of"): the irrep (X, g/u) is X times the parity character, its couplings and
6-Gamma are those of G (LeanFS `ParNine`, `Sys.par`), so they are not repeated.

Conventions (hexpr (a), LS coupling: spatial orbitals are real functions, the spin is carried separately).
  * Sources of representations, in this order: the real spherical harmonics Y_lm, l = 0, 1, ..., ordered
    m = 0, 1, -1, 2, -2, ... (Y_l,m>0 = ((-1)^m Y_lm + Y_l,-m)/sqrt 2, Y_l,-m = i (Y_l,-m - (-1)^m Y_lm)/sqrt 2 from
    the Condon-Shortley Y_lm; for l = 1 the order is z, x, y), with the parity (-1)^l; then tensor products of the
    irreps found so far, in the order found, with the basis e_i (x) e_j (lexicographic).
  * Each irrep is taken at its first appearance. If it appears once in that source, its basis is: project the source
    basis vectors in order onto the irrep's subspace, Gram-Schmidt, keep the first dim independent ones (each has a
    positive overlap with the source vector it came from). If it appears several times there, a copy is chosen by a
    seeded random element of the commutant (the file then says so in "basis").
  * The time reversal is complex conjugation of the real functions: for an irrep with a real basis T = 1 (A = 1).
  * Couplings x (x) y -> z: the copies r = 0, 1, ... are made from candidate vectors of X_x (x) X_y, for x = y first the
    symmetric ones (e_i e_j + e_j e_i)/sqrt 2 (i <= j), then the antisymmetric ones (e_i e_j - e_j e_i)/sqrt 2 (i < j),
    for x != y the e_i e_j; in lexicographic order. A copy: w = P^z_00 c for the first candidate c whose projection is
    independent of the previous copies (orthogonalized, normalized; so <c, w> > 0), and the columns P^z_k0 w
    (P^z_kl = (d_z/|G|) sum_g conj(rho_z(g)_kl) rho_x(g) (x) rho_y(g)). For x = y the field "sym" gives the exchange
    sign of each copy.
  * Subduction: the copies of each irrep inside the real harmonics of each l <= lsub, by the same rule with the
    candidates Y_lm in the order above.
Usage: python tools/gen_groups.py [name ...]   (no name: all groups; writes tables/lf/<name>.json)
"""
import cmath
import math
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import lftab as L  # noqa: E402

EPS = 1e-8


# ---------------------------------------------------------------- SU(2) and SO(3)
def su2(axis, angle):
    x, y, z = axis
    nrm = math.sqrt(x * x + y * y + z * z)
    x, y, z = x / nrm, y / nrm, z / nrm
    c, s = math.cos(angle / 2), math.sin(angle / 2)
    return [[complex(c, -s * z), complex(-s * y, -s * x)], [complex(s * y, -s * x), complex(c, s * z)]]


def mul2(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def rot(axis, n):
    return (su2(axis, 2 * math.pi / n), 0)


def inv_(g):
    return (g[0], 1 - g[1])


def sigma(normal):
    return inv_(rot(normal, 2))


def gmul(g, h):
    return (mul2(g[0], h[0]), g[1] ^ h[1])


PAULI = [[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]]


def so3(U):
    Ud = [[U[j][i].conjugate() for j in range(2)] for i in range(2)]
    return [[(0.5 * L.trace(mul2(mul2(mul2(PAULI[i], U), PAULI[j]), Ud))).real for j in range(3)] for i in range(3)]


def space_op(g):
    R = so3(g[0])
    return R if g[1] == 0 else [[-v for v in row] for row in R]


def rot3(axis, angle):
    x, y, z = axis
    nrm = math.sqrt(x * x + y * y + z * z)
    x, y, z = x / nrm, y / nrm, z / nrm
    c, s = math.cos(angle), math.sin(angle)
    return [[c + x * x * (1 - c), x * y * (1 - c) - z * s, x * z * (1 - c) + y * s],
            [y * x * (1 - c) + z * s, c + y * y * (1 - c), y * z * (1 - c) - x * s],
            [z * x * (1 - c) - y * s, z * y * (1 - c) + x * s, c + z * z * (1 - c)]]


def closure(gens, double):
    one = ([[1 + 0j, 0j], [0j, 1 + 0j]], 0)
    els = {L.ukey(*one, not double): one}
    frontier = [one]
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                x = gmul(g, h)
                k = L.ukey(*x, not double)
                if k not in els:
                    els[k] = x
                    new.append(x)
        frontier = new
        if len(els) > 2000:
            raise RuntimeError("group too large")
    return list(els.values())


# ---------------------------------------------------------------- representations
wigner, real_order, real_C = L.wigner, L.real_order, L.real_C
harmonic_rep, harmonic_names = L.harmonic_rep, L.harmonic_names


# ---------------------------------------------------------------- linear algebra helpers
def jacobi_sym(A):
    """Eigen-decomposition of a real symmetric matrix: (values, vectors as columns)."""
    n = len(A)
    A = [row[:] for row in A]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for sweep in range(100):
        off = sum(A[i][j] ** 2 for i in range(n) for j in range(n) if i != j)
        if off < 1e-24:
            break
        for p in range(n):
            for q in range(p + 1, n):
                if abs(A[p][q]) < 1e-30:
                    continue
                theta = (A[q][q] - A[p][p]) / (2 * A[p][q])
                t = (1 if theta >= 0 else -1) / (abs(theta) + math.sqrt(theta * theta + 1))
                c = 1 / math.sqrt(t * t + 1)
                s = t * c
                for k in range(n):
                    akp, akq = A[k][p], A[k][q]
                    A[k][p], A[k][q] = c * akp - s * akq, s * akp + c * akq
                for k in range(n):
                    apk, aqk = A[p][k], A[q][k]
                    A[p][k], A[q][k] = c * apk - s * aqk, s * apk + c * aqk
                for k in range(n):
                    vkp, vkq = V[k][p], V[k][q]
                    V[k][p], V[k][q] = c * vkp - s * vkq, s * vkp + c * vkq
    return [A[i][i] for i in range(n)], V


def herm_eig_spaces(H):
    """Eigenspaces of a Hermitian matrix (complex orthonormal columns), via the real form [[Re,-Im],[Im,Re]]."""
    n = len(H)
    Rm = [[H[i][j].real if j < n else -H[i][j - n].imag for j in range(2 * n)] for i in range(n)] + \
         [[H[i][j].imag if j < n else H[i][j - n].real for j in range(2 * n)] for i in range(n)]
    vals, V = jacobi_sym(Rm)
    order = sorted(range(2 * n), key=lambda k: vals[k])
    clusters, cur = [], [order[0]]
    for k in order[1:]:
        if abs(vals[k] - vals[cur[-1]]) < 1e-6:
            cur.append(k)
        else:
            clusters.append(cur)
            cur = [k]
    clusters.append(cur)
    spaces = []
    for cl in clusters:
        vecs = [[complex(V[i][k], V[i + n][k]) for i in range(n)] for k in cl]
        basis = gram_schmidt(vecs)
        spaces.append(basis)
    return spaces


def ip(u, v):
    return sum(a.conjugate() * b for a, b in zip(u, v))


def gram_schmidt(vecs, start=None, tol=1e-7):
    out = list(start or [])
    k0 = len(out)
    for v in vecs:
        w = list(v)
        for u in out:
            c = ip(u, w)
            w = [b - c * a for a, b in zip(u, w)]
        nv = math.sqrt(sum(abs(a) ** 2 for a in w))
        if nv > tol:
            out.append([a / nv for a in w])
    return out[k0:]


def apply(M, v):
    return [sum(a * b for a, b in zip(row, v)) for row in M]


def clean(M):
    return [[complex(round(v.real, 15), round(v.imag, 15)) if abs(v.imag) > 1e-13 else complex(v.real, 0.0)
             for v in row] for row in M]


# ---------------------------------------------------------------- the engine
class Engine:
    def __init__(self, name, gens, order, double=False, seed=7, keep=None):
        self.name = name
        self.els = closure(gens, double)
        assert len(self.els) == order, (name, len(self.els), order)
        self.n = order
        self.double = double
        self.mul = L.mul_table(self.els, double)
        self.inv = [row.index(0) for row in self.mul]
        self.rng = random.Random(seed)
        self.keep = keep
        self.irreps = []       # dicts: label (later), dim, matrices, chi, basis text, source

    # projector onto the isotypic component of a known irrep in a source rep
    def iso_proj(self, Ds, chi, d):
        N = len(Ds[0])
        P = [[0j] * N for _ in range(N)]
        for g in range(self.n):
            c = d * complex(chi[g]).conjugate() / self.n
            if c != 0:
                for i in range(N):
                    for j in range(N):
                        P[i][j] += c * Ds[g][i][j]
        return P

    def known(self, chi):
        for r in self.irreps:
            if max(abs(a - b) for a, b in zip(r["chi"], chi)) < 1e-6:
                return True
        return False

    def add_from(self, Ds, names, src):
        """Find the new irreps in the source rep Ds (matrices over the elements), in the canonical way."""
        N = len(Ds[0])
        Pk = [[0j] * N for _ in range(N)]
        for r in self.irreps:
            P = self.iso_proj(Ds, r["chi"], r["dim"])
            Pk = [[a + b for a, b in zip(r1, r2)] for r1, r2 in zip(Pk, P)]
        comp = [[(1 if i == j else 0) - Pk[i][j] for j in range(N)] for i in range(N)]
        Q = gram_schmidt([list(col) for col in zip(*comp)])
        if not Q:
            return
        # a seeded Hermitian element of the commutant, restricted to the complement
        H0 = [[0j] * N for _ in range(N)]
        for i in range(N):
            for j in range(i, N):
                v = complex(self.rng.gauss(0, 1), self.rng.gauss(0, 1) if i != j else 0)
                H0[i][j] = v
                H0[j][i] = v.conjugate()
        Hb = [[0j] * N for _ in range(N)]
        for D in Ds:
            T = L.mm(L.mm(D, H0), L.dag(D))
            Hb = [[a + b / self.n for a, b in zip(r1, r2)] for r1, r2 in zip(Hb, T)]
        Qm = [list(r) for r in zip(*Q)]        # N x q
        Hq = L.mm(L.mm(L.dag(Qm), Hb), Qm)
        spaces = herm_eig_spaces(Hq)
        found = []
        for sp in spaces:
            W = [apply(Qm, v) for v in sp]     # vectors in the source
            d = len(W)
            Wm = [list(r) for r in zip(*W)]
            chi = [L.trace(L.mm(L.mm(L.dag(Wm), D), Wm)) for D in Ds]
            if self.known(chi) or any(max(abs(a - b) for a, b in zip(c, chi)) < 1e-6 for c, _, _ in found):
                continue
            if self.keep is not None and not self.keep(self, chi):
                continue
            found.append((chi, d, W))

        def first_index(item):
            chi, d, W = item
            P = self.iso_proj(Ds, chi, d)
            return min(k for k in range(N) if max(abs(P[i][k]) for i in range(N)) > 1e-7)
        found.sort(key=first_index)
        for chi, d, W in found:
            P = self.iso_proj(Ds, chi, d)
            mult = round(L.trace(P).real / d)
            if mult == 1:
                proj = P
                how = f"projections of the {src} basis vectors in order"
            else:
                Wm = [list(r) for r in zip(*W)]
                proj = L.mm(Wm, L.dag(Wm))
                how = f"one of {mult} copies in {src} (seeded commutant element), projections of its basis in order"
            vecs = [apply(proj, [1 if i == k else 0 for i in range(N)]) for k in range(N)]
            B = gram_schmidt(vecs)[:d]
            assert len(B) == d
            Bm = [list(r) for r in zip(*B)]
            mats = [clean(L.mm(L.mm(L.dag(Bm), D), Bm)) for D in Ds]
            used = []
            for v in B:
                k = max(range(N), key=lambda i: abs(v[i]))
                used.append(names[k])
            self.irreps.append({"dim": d, "matrices": mats, "chi": chi, "source": src,
                                "basis": how, "B": B, "mult_in_source": mult, "basis_vectors": [[L.enc_num(x) for x in v] for v in B],
                                "source_names": names})

    def complete(self):
        return sum(r["dim"] ** 2 for r in self.irreps) == self.n

    def build(self, lmax, target=None):
        for l in range(lmax + 1):
            self.add_from(harmonic_rep(self.els, l), harmonic_names(l), f"l = {l} (real harmonics)")
            if self.complete() or (target and len(self.irreps) >= target):
                return
        k = 0
        while not (self.complete() or (target and len(self.irreps) >= target)):
            pairs = [(i, j) for i in range(len(self.irreps)) for j in range(i, len(self.irreps))]
            progress = False
            for i, j in pairs:
                if self.complete() or (target and len(self.irreps) >= target):
                    break
                a, b = self.irreps[i], self.irreps[j]
                Ds = [L.kron(A, B) for A, B in zip(a["matrices"], b["matrices"])]
                names = [f"{i}.{p}*{j}.{q}" for p in range(a["dim"]) for q in range(b["dim"])]
                before = len(self.irreps)
                self.add_from(Ds, names, f"product of irreps #{i} and #{j}")
                progress |= len(self.irreps) > before
            k += 1
            if not progress or k > 5:
                break
        assert self.complete() or (target and len(self.irreps) >= target), (self.name, len(self.irreps))

    # ------------------------------------------------------------ geometry for the labels
    def find(self, M3):
        for i, g in enumerate(self.els):
            if L.maxdiff(space_op(g), M3) < 1e-6:
                return i
        return None

    def chi_at(self, r, i):
        return None if i is None else r["chi"][i]


# ---------------------------------------------------------------- labels (Mulliken, ASCII)
LIN = ["Sigma", "Pi", "Delta", "Phi", "Gamma", "H", "I", "K", "L"]
LETTER = {1: "A", 2: "E", 3: "T", 4: "G", 5: "H"}


def fs_of(E, r):
    return round((sum(r["chi"][E.mul[i][i]] for i in range(E.n)) / E.n).real)


def label_all(E, kind):
    Z = (0, 0, 1)
    I3 = [[-1 if i == j else 0 for j in range(3)] for i in range(3)]
    i_inv = E.find(I3)
    sh = E.find([[1, 0, 0], [0, 1, 0], [0, 0, -1]])
    nz = max(n for n in range(1, 65) if E.find(rot3(Z, 2 * math.pi / n)) is not None)
    Cn = E.find(rot3(Z, 2 * math.pi / nz))
    sz = [m for m in range(2, 129, 2) if E.find(L.mm([[1, 0, 0], [0, 1, 0], [0, 0, -1]],
                                                    rot3(Z, 2 * math.pi / m))) is not None]
    mz = max(sz) if sz else 0
    if i_inv is not None or sh is not None or mz <= nz:
        R0, n0 = Cn, nz
    else:
        R0, n0 = E.find(L.mm([[1, 0, 0], [0, 1, 0], [0, 0, -1]], rot3(Z, 2 * math.pi / mz))), mz
    cubic = E.find(rot3((1, 1, 1), 2 * math.pi / 3)) is not None
    if cubic:
        ref2 = E.find(rot3((1, 1, 0), math.pi))
        if ref2 is None:
            ref2 = E.find(L.mm(I3, rot3((1, -1, 0), math.pi)))
    else:
        ref2 = E.find(rot3((1, 0, 0), math.pi))
        if ref2 is None:
            ref2 = E.find([[1, 0, 0], [0, -1, 0], [0, 0, 1]])
    C4 = E.find(rot3(Z, math.pi / 2))
    S4 = E.find(L.mm([[1, 0, 0], [0, 1, 0], [0, 0, -1]], rot3(Z, math.pi / 2)))
    phi = (1 + 5 ** 0.5) / 2
    C5 = E.find(rot3((0, 1, phi), 2 * math.pi / 5))
    C3d = E.find(rot3((1, 1, 1), 2 * math.pi / 3))
    C2x, C2y = E.find(rot3((1, 0, 0), math.pi)), E.find(rot3((0, 1, 0), math.pi))
    d2type = (not cubic) and nz == 2 and n0 == 2 and C2x is not None and C2y is not None

    base = []
    for r in E.irreps:
        d = r["dim"]
        r["fs"] = fs_of(E, r)
        par = ""
        if i_inv is not None:
            par = "g" if r["chi"][i_inv].real > 0 else "u"
        prime = ""
        if i_inv is None and sh is not None:
            prime = "'" if r["chi"][sh].real > 0 else '"'
        if kind == "linear":
            c = r["chi"][Cn].real
            lam = round(math.acos(max(-1, min(1, c / d))) * nz / (2 * math.pi)) if d == 2 else 0
            if d == 1:
                s = "Sigma+" if r["chi"][ref2].real > 0 else "Sigma-"
            else:
                s = LIN[lam] if lam < len(LIN) else f"L{lam}"
            r["lam"] = lam
            base.append([s, "", par, prime])
            continue
        if d == 1 and r["fs"] == 0:
            ref = C3d if cubic else R0
            z = r["chi"][ref]
            base.append(["E", "", par, prime, "(1)" if z.imag > 0 else "(2)"])
            continue
        if d == 1 and (cubic or C5 is not None):
            letter = "A"
        elif d == 1 and d2type:
            letter = "A" if all(abs(r["chi"][k] - 1) < 1e-6 for k in (Cn, C2x, C2y)) else "B"
        elif d == 1:
            letter = "A" if abs(r["chi"][R0] - 1) < 1e-6 else "B"
        else:
            letter = LETTER.get(d, f"D{d}")
        base.append([letter, "", par, prime])
    # subscripts where needed
    keyf = lambda b: (b[0], b[2], b[3])
    groups = {}
    for k, b in enumerate(base):
        groups.setdefault(keyf(b), []).append(k)
    for key, ks in groups.items():
        if len(ks) > 2 and kind != "linear" and len(base[ks[0]]) == 5:
            # several complex pairs (C6: E1, E2): the subscript k of chi(R0) = exp(+-2 pi i k / n0)
            for k in ks:
                z = E.irreps[k]["chi"][R0]
                base[k][1] = str(round(abs(cmath.phase(z)) * n0 / (2 * math.pi)))
            continue
        if len(ks) < 2 or kind == "linear" or len(base[ks[0]]) == 5:
            continue
        letter = key[0]
        if letter in ("A", "B"):
            if letter == "B" and d2type:   # D2-type: B1, B2, B3 symmetric under C2(z), C2(y), C2(x)
                for k in ks:
                    r = E.irreps[k]
                    if abs(r["chi"][Cn] - 1) < 1e-6:
                        base[k][1] = "1"
                    elif abs(r["chi"][C2y] - 1) < 1e-6:
                        base[k][1] = "2"
                    else:
                        base[k][1] = "3"
                continue
            for k in ks:
                base[k][1] = "1" if E.irreps[k]["chi"][ref2].real > 0 else "2"
        elif letter == "E":
            for k in ks:
                c = E.irreps[k]["chi"][R0].real / 2
                base[k][1] = str(round(math.acos(max(-1, min(1, c))) * n0 / (2 * math.pi)))
        elif letter == "T":
            if C5 is not None:
                for k in ks:
                    base[k][1] = "1" if E.irreps[k]["chi"][C5].real > 0 else "2"
            else:
                ref4 = C4 if C4 is not None else S4
                for k in ks:
                    base[k][1] = "1" if E.irreps[k]["chi"][ref4].real > 0 else "2"
    labels = []
    for b in base:
        if kind == "linear":
            s, _, par, prime = b
            if par and s.startswith("Sigma"):
                labels.append(s[:-1] + par + s[-1])
            else:
                labels.append(s + par)
        else:
            labels.append("".join(b[:2]) + b[2] + b[3] + (b[4] if len(b) == 5 else ""))
    assert len(set(labels)) == len(labels), (E.name, labels)
    for r, lab in zip(E.irreps, labels):
        r["label"] = lab
    # partners of the complex pairs
    for r in E.irreps:
        r["partner"] = None
        if r["fs"] == 0:
            for s in E.irreps:
                if s is not r and max(abs(a.conjugate() - b) for a, b in zip(r["chi"], s["chi"])) < 1e-6:
                    r["partner"] = s["label"]


# ---------------------------------------------------------------- couplings, 6-Gamma, subduction
def proj_cols(E, Ds, rz, w, dz):
    """[P^z_k0 w for k], w a vector of the source."""
    out = []
    for k in range(dz):
        acc = [0j] * len(w)
        for g in range(E.n):
            c = complex(rz["matrices"][g][k][0]).conjugate()
            if c != 0:
                v = apply(Ds[g], w)
                acc = [a + c * b for a, b in zip(acc, v)]
        out.append([dz * a / E.n for a in acc])
    return out


def copies(E, Ds, rz, cands, mult):
    dz = rz["dim"]
    firsts, out, how = [], [], []
    for name, c in cands:
        if len(out) == mult:
            break
        w = proj_cols(E, Ds, rz, c, 1)[0]
        g = gram_schmidt([w], firsts)
        if g:
            w = g[0]
            firsts.append(w)
            cols = proj_cols(E, Ds, rz, w, dz)
            out.append([list(r) for r in zip(*cols)])
            how.append(name)
    assert len(out) == mult, (E.name, rz["label"], len(out), mult)
    return out, how


def mult_of(E, x, y, z):
    return round((sum(a * b * complex(c).conjugate() for a, b, c in zip(x["chi"], y["chi"], z["chi"])) / E.n).real)


def couplings(E, labels_keep=None):
    out = []
    irr = E.irreps
    for x in irr:
        for y in irr:
            if labels_keep and not (x["label"] in labels_keep and y["label"] in labels_keep):
                continue
            Ds = None
            for z in irr:
                m = mult_of(E, x, y, z)
                if not m:
                    continue
                if Ds is None:
                    Ds = [L.kron(A, B) for A, B in zip(x["matrices"], y["matrices"])]
                dx, dy = x["dim"], y["dim"]
                N = dx * dy
                unit = lambda i, j: [1.0 if k == i * dy + j else 0.0 for k in range(N)]
                if x is y:
                    r2 = 1 / math.sqrt(2)
                    cands = [((i, j, +1), [r2 * (a + b) if i != j else a for a, b in zip(unit(i, j), unit(j, i))])
                             for i in range(dx) for j in range(i, dx)]
                    cands += [((i, j, -1), [r2 * (a - b) for a, b in zip(unit(i, j), unit(j, i))])
                              for i in range(dx) for j in range(i + 1, dx)]
                else:
                    cands = [((i, j), unit(i, j)) for i in range(dx) for j in range(dy)]
                Bs, how = copies(E, Ds, z, cands, m)
                Bs = [clean(B) for B in Bs]
                c = {"x": x["label"], "y": y["label"], "z": z["label"], "mult": m,
                     "sym": [h[2] for h in how] if x is y else None, "cg": [L.enc_mat(B) for B in Bs]}
                ex = [L.ssq_mat(B) for B in Bs]
                if all(e is not None for e in ex):
                    c["cg_ssq"] = ex
                out.append(c)
    return out


def subduction(E, lsub):
    out = []
    for l in range(lsub + 1):
        Ds = harmonic_rep(E.els, l)
        N = 2 * l + 1
        for z in E.irreps:
            m = round((sum(L.trace(D) * complex(c).conjugate() for D, c in zip(Ds, z["chi"])) / E.n).real)
            if not m:
                continue
            cands = [(nm, [1.0 if k == i else 0.0 for k in range(N)]) for i, nm in enumerate(harmonic_names(l))]
            Bs, how = copies(E, Ds, z, cands, m)
            for c, (B, h) in enumerate(zip(Bs, how)):
                out.append({"from": f"l={l}", "to": z["label"], "copy": c, "seed": h,
                            "C": L.enc_mat(clean(B))})
    return out


def six_all(E, cgd, labels, dim, subset):
    out = []
    for a in subset:
        for b in subset:
            for c in subset:
                for d in subset:
                    left, right, F = L.six_block(dim, labels, cgd, a, b, c, d)
                    if left:
                        assert len(left) == len(right), (a, b, c, d, len(left), len(right))
                        out.append({"abcd": [a, b, c, d], "left": left, "right": right, "F": L.enc_mat(clean(F))})
    return out


# ---------------------------------------------------------------- the groups
Z, X, Y = (0, 0, 1), (1, 0, 0), (0, 1, 0)
PHI = (1 + 5 ** 0.5) / 2


def S(k):
    return gmul(sigma(Z), rot(Z, k))


NLIN = 25
SINGLE = {
    "C1": ([rot(Z, 1)], 1, 0, "point"),
    "Cs": ([sigma(Z)], 2, 1, "point"),
    "C2": ([rot(Z, 2)], 2, 2, "point"),
    "C2v": ([rot(Z, 2), sigma(Y)], 4, 2, "point"),
    "D2": ([rot(Z, 2), rot(X, 2)], 4, 2, "point"),
    "C3v": ([rot(Z, 3), sigma(Y)], 6, 4, "point"),
    "D3": ([rot(Z, 3), rot(X, 2)], 6, 4, "point"),
    "D3h": ([rot(Z, 3), rot(X, 2), sigma(Z)], 12, 4, "point"),
    "C4v": ([rot(Z, 4), sigma(Y)], 8, 4, "point"),
    "D4": ([rot(Z, 4), rot(X, 2)], 8, 4, "point"),
    "D2d": ([S(4), rot(X, 2)], 8, 4, "point"),
    "C6v": ([rot(Z, 6), sigma(Y)], 12, 6, "point"),
    "D6": ([rot(Z, 6), rot(X, 2)], 12, 6, "point"),
    "T": ([rot((1, 1, 1), 3), rot(Z, 2)], 12, 4, "point"),
    "Td": ([rot((1, 1, 1), 3), S(4)], 24, 4, "point"),
    "O": ([rot((1, 1, 1), 3), rot(Z, 4)], 24, 4, "point"),
    "I": ([rot((0, 1, PHI), 5), rot((1, 1, 1), 3)], 60, 6, "point"),
    # the cyclic crystallographic groups (2026-12-09): with these the 32 crystallographic point groups are complete
    "C3": ([rot(Z, 3)], 3, 4, "point"),
    "C4": ([rot(Z, 4)], 4, 4, "point"),
    "C6": ([rot(Z, 6)], 6, 6, "point"),
    "S4": ([S(4)], 4, 4, "point"),
    "C3h": ([rot(Z, 3), sigma(Z)], 6, 6, "point"),
    # the common non-crystallographic molecular groups (v1.8.0): their numbers need cos 72 deg, sin 72 deg
    # (C5v, D5, D5h, and D5d = D5 x Ci) and cos 22.5 deg (the double group of D4d)
    "C5v": ([rot(Z, 5), sigma(Y)], 10, 6, "point"),
    "D5": ([rot(Z, 5), rot(X, 2)], 10, 6, "point"),
    "D5h": ([rot(Z, 5), rot(X, 2), sigma(Z)], 20, 6, "point"),
    "D4d": ([S(8), rot(X, 2)], 16, 6, "point"),
    # more of them (v1.11.0): the eight-fold groups (uranocene is D8h = D8 x Ci; D8* needs cos 22.5 deg), D6d, and
    # the cyclic C5, C5h, S8
    "C8v": ([rot(Z, 8), sigma(Y)], 16, 8, "point"),
    "D8": ([rot(Z, 8), rot(X, 2)], 16, 8, "point"),
    "D6d": ([S(12), rot(X, 2)], 24, 8, "point"),
    "C5": ([rot(Z, 5)], 5, 6, "point"),
    "C5h": ([rot(Z, 5), sigma(Z)], 10, 6, "point"),
    "S8": ([S(8)], 8, 6, "point"),
    # the seven-fold groups (v1.12.0): cos 2 pi/7 is no expression in square roots
    "C7v": ([rot(Z, 7), sigma(Y)], 14, 8, "point"),
    "D7": ([rot(Z, 7), rot(X, 2)], 14, 8, "point"),
    "D7h": ([rot(Z, 7), rot(X, 2), sigma(Z)], 28, 8, "point"),
    "Cinfv": ([rot(Z, NLIN), sigma(Y)], 2 * NLIN, 8, "linear"),
}
PRODUCTS = {"Ci": "C1", "C2h": "C2", "D2h": "D2", "D3d": "D3", "D4h": "D4", "D6h": "D6", "Th": "T", "Oh": "O",
            "Ih": "I", "Dinfh": "Cinfv", "S6": "C3", "C4h": "C4", "C6h": "C6",
            "D5d": "D5", "D8h": "D8", "D7d": "D7"}
LSUB = 4
LIN_KEEP, LIN_SIX = 8, 4


def lin_keep(E, chi):
    d = round(chi[0].real)
    if d == 1:
        return True
    Cn = E.find(rot3(Z, 2 * math.pi / NLIN))
    lam = round(math.acos(max(-1, min(1, chi[Cn].real / 2))) * NLIN / (2 * math.pi))
    return lam <= LIN_KEEP


def make_single(name):
    gens, order, lmax, kind = SINGLE[name]
    if kind == "linear":
        E = Engine(name, gens, order, keep=lin_keep)
        E.build(LIN_KEEP, target=LIN_KEEP + 2)
    else:
        E = Engine(name, gens, order)
        E.build(lmax)
    label_all(E, kind)
    if kind == "linear":
        E.irreps.sort(key=lambda r: (r["lam"], r["label"]))
    labels = [r["label"] for r in E.irreps]
    dim = {r["label"]: r["dim"] for r in E.irreps}
    cps = couplings(E)
    cgd = {(c["x"], c["y"], c["z"]): [L.mat(B) for B in c["cg"]] for c in cps}
    if kind == "linear":
        subset = [r["label"] for r in E.irreps if r["lam"] <= LIN_SIX]
    else:
        subset = labels
    six = six_all(E, cgd, labels, dim, subset)
    sub = subduction(E, LSUB if kind != "linear" else LIN_SIX)
    irreps = []
    for r in E.irreps:
        real = all(abs(complex(v).imag) < 1e-13 for M in r["matrices"] for row in M for v in row)
        irreps.append({"label": r["label"], "dim": r["dim"], "fs": r["fs"], "spinor": False,
                       "parity": None, "real": real, "partner": r["partner"],
                       "matrices": [L.enc_mat(M) for M in r["matrices"]],
                       "T": L.enc_mat(L.ident(r["dim"])) if real else None,
                       "basis": f"first found in {r['source']}: {r['basis']}",
                       "basis_vectors": r["basis_vectors"], "source_names": r["source_names"]})
    inv = any(p == 1 and L.maxdiff(space_op((U, p)), [[-1 if i == j else 0 for j in range(3)] for i in range(3)])
              < 1e-9 for U, p in E.els)
    t = {"format": L.FORMAT, "kind": "group", "name": name,
         "description": (f"the point group {name} (single group, spatial orbitals; spin carried separately)"
                         if kind != "linear" else
                         f"the linear group C_inf_v, represented by C_{NLIN}v: irreps Sigma+, Sigma-, E_L (L <= "
                         f"{LIN_KEEP}) with their couplings; 6-Gamma for L <= {LIN_SIX}"),
         "convention": __doc__.split("Conventions")[1].split("Usage:")[0].strip(),
         "generator": "tools/gen_groups.py",
         "lean": {"point": ["PointGroups", "Sys / MSys / CMSys", "PullSys", "ParNine", "CParNine", "Covariance",
                            "CorepSixJ", "CatSixJ", "SixJBlock"],
                  "linear": ["LinGroup", "LinCoupling", "LinSys", "LinSix", "LinPi", "ParNine"]}[kind],
         "group": {"order": order, "elements": [[L.enc_mat(U), p] for U, p in E.els], "double": False,
                   "inversion": inv, "abelian": all(E.mul[i][j] == E.mul[j][i] for i in range(order)
                                                   for j in range(order)),
                   "parity_product_of": None, "truncated": kind == "linear",
                   "operations": [L.enc_mat(space_op(g)) for g in E.els]},
         "irreps": irreps, "couplings": cps, "six": six, "subduction": sub}
    return t


def make_product(name, base):
    """G x C_i from the table of G: elements (U, p) and (U, 1 - p); the irrep (X, g/u) is X times (+-1)^p."""
    els = [(U, p) for U, p in base["group"]["elements"]]
    new_els = els + [(U, 1 - p) for U, p in els]
    n = len(new_els)
    irreps, raw = [], []
    for par, sgn in (("g", 1), ("u", -1)):
        for r in base["irreps"]:
            mats = r["matrices"] + [[[sgn * v for v in row] for row in M] for M in r["matrices"]]
            raw.append(mats)
            lab = r["label"]
            if lab.startswith("Sigma"):
                lab2 = lab[:-1] + par + lab[-1]
            elif lab.endswith(")"):
                lab2 = lab[:-3] + par + lab[-3:]
            else:
                lab2 = lab + par
            irreps.append({**{k: v for k, v in r.items() if k not in ("matrices", "label", "partner", "T")},
                           "label": lab2, "parity": par,
                           "T": None if r.get("T") is None else L.enc_mat(r["T"]),
                           "partner": None if r["partner"] is None else
                           (r["partner"][:-3] + par + r["partner"][-3:] if r["partner"].endswith(")") else
                            r["partner"] + par),
                           "matrices": [L.enc_mat(M) for M in mats]})
    # subduction of the harmonics with the parity (-1)^l
    E = Engine.__new__(Engine)
    E.els, E.n, E.double = new_els, n, False
    E.irreps = [{"label": r["label"], "dim": r["dim"], "matrices": mats,
                 "chi": [L.trace(M) for M in mats]} for r, mats in zip(irreps, raw)]
    E.name = name
    lsub = LIN_SIX if base["group"].get("truncated") else LSUB
    sub = subduction(E, lsub)
    t = {"format": L.FORMAT, "kind": "group", "name": name,
         "description": f"{name} = {base['name']} x C_i, the parity product of the table {base['name']}.json: "
                        f"the irrep (X, g/u) is X times (+-1)^parity; its couplings are those of {base['name']} "
                        f"(the product of the parities must match) and its 6-Gamma are those of {base['name']}",
         "convention": base["convention"], "generator": "tools/gen_groups.py",
         "lean": ["ParNine (Sys.par, MSys.par)", "CParNine"] + base["lean"],
         "group": {"order": n, "elements": [[L.enc_mat(U), p] for U, p in new_els], "double": False,
                   "inversion": True, "abelian": base["group"]["abelian"], "parity_product_of": base["name"],
                   "truncated": base["group"].get("truncated", False),
                   "operations": [L.enc_mat(space_op(g)) for g in new_els]},
         "irreps": irreps, "couplings": [], "six": [], "subduction": sub}
    return t


# ---------------------------------------------------------------- the axial vector and the tensors of rank 2 (R31)
XYZ_FROM_ZXY = (2, 0, 1)        # the Cartesian index (x 0, y 1, z 2) of the harmonic index (z 0, x 1, y 2)
_R2, _R6 = 1 / math.sqrt(2), 1 / math.sqrt(6)
# The traceless symmetric 3 x 3 tensors of the real harmonics of degree 2 in the order m = 0, 1, -1, 2, -2 (as
# tools/lfrank.py CART2): (2zz - xx - yy)/sqrt 6, (xz + zx)/sqrt 2, (yz + zy)/sqrt 2, (xx - yy)/sqrt 2, (xy + yx)/sqrt 2.
CART2 = [
    [[-_R6, 0, 0], [0, -_R6, 0], [0, 0, 2 * _R6]],
    [[0, 0, _R2], [0, 0, 0], [_R2, 0, 0]],
    [[0, 0, 0], [0, 0, _R2], [0, _R2, 0]],
    [[_R2, 0, 0], [0, -_R2, 0], [0, 0, 0]],
    [[0, _R2, 0], [_R2, 0, 0], [0, 0, 0]],
]


def _real(v):
    if isinstance(v, list):
        assert abs(v[1]) < 1e-12
        return float(v[0])
    return float(v)


def _from_ssq(s):
    s = s.strip()
    neg = s.startswith("-")
    if neg:
        s = s[1:]
    p, _, q = s.partition("/")
    v = math.sqrt(int(p) / int(q or "1"))
    return -v if neg else v


def rank_fields(t):
    """The fields "axial" and "tensor2" (hexpr R31; SE 19.3, 19.5 (b)), for a table with couplings.

    axial: the pseudoscalar irrep P (the one-dimensional irrep whose character is (-1)^parity), and for each copy of
    the polar vector in "subduction" (l = 1, the order z, x, y) the irrep kappa of gamma (x) P and the components
    e^kappa_q = sum_r B^(gamma P -> kappa)[(r, 0), q] C^gamma_r of (R_x, R_y, R_z), as 3-vectors (x, y, z); B with the
    exact values of "cg_ssq". tensor2: for each copy of l = 2 in "subduction" (in its order) the 3 x 3 matrices
    T^kappa_q = sum_h C[h][q] E_h over (x, y, z), E_h of CART2. These fields are the convention itself; the
    arithmetic is the one of hexpr's tools/lf2hx.py (write_axial, write_tensor2), so the numbers agree to the bit.
    Groups with complex irreps get neither field."""
    if not all(r["real"] for r in t["irreps"]):
        return t                # complex irreps (C3, T, ...): not in the range of SE 19.3, 19.5 (b)
    els = t["group"]["elements"]
    P = None
    for r in t["irreps"]:
        if r["dim"] == 1 and all(abs(_real(M[0][0]) - (-1) ** p) < 1e-9 for M, (U, p) in zip(r["matrices"], els)):
            P = r["label"]
            break
    assert P is not None, t["name"]
    dim = {i["label"]: i["dim"] for i in t["irreps"]}
    cg = {}
    for c in t["couplings"]:
        S = c["cg_ssq"][0] if "cg_ssq" in c else None
        cg[(c["x"], c["y"], c["z"])] = [[(_from_ssq(S[r][q]) if S else _real(v)) for q, v in enumerate(row)]
                                        for r, row in enumerate(c["cg"][0])]
    ax = []
    for sub in t["subduction"]:
        if sub["from"] != "l=1":
            continue
        gam, C = sub["to"], sub["C"]
        kaps = [z for (x, y, z) in cg if x == gam and y == P]
        assert len(kaps) == 1, (t["name"], gam)
        kap = kaps[0]
        B = cg[(gam, P, kap)]
        e = []
        for q in range(dim[kap]):
            v = [0.0, 0.0, 0.0]
            for r in range(dim[gam]):
                for h in range(3):
                    v[XYZ_FROM_ZXY[h]] += B[r][q] * _real(C[h][r])
            e.append(v)
        ax.append({"irrep": kap, "polar": gam, "polar_copy": sub["copy"], "e": e})
    t2 = []
    for sub in t["subduction"]:
        if sub["from"] != "l=2":
            continue
        C = sub["C"]
        T = []
        for q in range(dim[sub["to"]]):
            M = [sum(_real(C[h][q]) * CART2[h][a][b] for h in range(5)) for a in range(3) for b in range(3)]
            T.append([M[0:3], M[3:6], M[6:9]])
        t2.append({"irrep": sub["to"], "copy": sub["copy"], "T": T})
    assert sum(len(x["T"]) for x in t2) == 5, t["name"]
    t["axial"] = {"pseudoscalar": P, "components": ax}
    t["tensor2"] = t2
    return t


def main(names):
    out_dir = os.path.join(ROOT, "tables", "lf")
    os.makedirs(out_dir, exist_ok=True)
    todo = names or list(SINGLE) + list(PRODUCTS)
    made = {}
    for name in todo:
        if name in SINGLE:
            t = rank_fields(make_single(name))
        else:
            bname = PRODUCTS[name]
            path_b = os.path.join(out_dir, f"{bname}.json")
            if not os.path.exists(path_b):
                L.dump(rank_fields(make_single(bname)), path_b)
            t = make_product(name, L.load(path_b))
        made[name] = True
        path = os.path.join(out_dir, f"{name}.json")
        L.dump(t, path)
        print(f"{name}: |G| = {t['group']['order']}, irreps "
              + " ".join(f"{r['label']}({r['dim']})" for r in t["irreps"])
              + f"; {len(t['couplings'])} couplings, {len(t['six'])} 6-Gamma, {len(t['subduction'])} subductions")


if __name__ == "__main__":
    main(sys.argv[1:])
