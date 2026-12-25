"""Shells, CSFs and tensor operators on determinants, in the convention of the tables `tables/lf/`.
Standard library only. This is the direct (second-quantized) side of the checks of docs/SHELL_ENGINE.md:
nothing here uses a recoupling formula; reduced elements are read off matrix elements between determinants.

Convention L ("operator on the left, new shell on the left"; the form of LeanFS `TensorOp`, `OrbStep`, `Sys.csf`):

  * Space. Shells 1..N, shell s a real irrep gamma_s of the group table (dimension d_s, real orbitals) times
    spin 1/2. Spin-orbitals (s, i, sigma), sigma = 0 (up), 1 (down). They are ordered with the HIGHEST shell
    first, inside a shell the up orbitals before the down ones, each ascending in i. A determinant is
    a+_(p1) a+_(p2) ... |0> with p1 < p2 < ... in that order (inside one shell this is the determinant of
    tools/gen_shells.py).
  * Multiplet. A family |Gamma g, S M> (g = 0..dim Gamma - 1 in the basis of the table, M = S, S-1, .., -S,
    Condon-Shortley: S-|S M> = sqrt((S+M)(S-M+1)) |S M-1>).
  * Coupling of two multiplets, X on the left of Y:
      |(X Y) Gamma g, S M> = sum B^(GX GY -> Gamma)[(i, j), g] <SX mX SY mY | S M> X+_(i mX) |Y j mY>,
    X+ the polynomial of creation operators with X = X+ |0>, B the coupling of the group table (row i * dim GY + j),
    <..|..> the Condon-Shortley coefficient.
  * Tensor operator T^(kappa k)_(q mu). Coupled product, A on the left:
      (A B)^(kappa k)_(q mu) = sum B^(kA kB -> kappa)[(qa, qb), q] <kA muA kB muB | k mu> A_(qa muA) B_(qb muB).
  * Reduced element (Wigner-Eckart with the operator on the left):
      <Gamma g, S M| T_(q mu) |Gamma' g', S' M'> = B^(kappa Gamma' -> Gamma)[(q, g'), g] <k mu S' M' | S M> R
    (sum over the copies r of the coupling when there is multiplicity; the B are real for the real irreps).
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import lftab as L  # noqa: E402
import gen_shells as GS  # noqa: E402

EPS = 1e-13


def load_group(name):
    t = L.load(os.path.join(ROOT, "tables", "lf", f"{name}.json"))
    if t["group"].get("parity_product_of"):
        base = L.load(os.path.join(ROOT, "tables", "lf", t["group"]["parity_product_of"] + ".json"))
        cg, _ = L.expand_parity(t, base)
        t["_cg"] = {k: v for k, v in cg.items() if all(x in t["_irrep"] for x in k)}
    return t


# ---------------------------------------------------------------- SU(2)
def cg(j1, m1, j2, m2, j, m):
    """Condon-Shortley <j1 m1 j2 m2 | j m>; all arguments doubled (integers)."""
    if m1 + m2 != m or j < abs(j1 - j2) or j > j1 + j2 or (j1 + j2 + j) % 2:
        return 0.0
    if abs(m1) > j1 or abs(m2) > j2 or abs(m) > j or (j1 + m1) % 2 or (j2 + m2) % 2:
        return 0.0
    f = math.factorial
    h = lambda x: x // 2
    pre = (j + 1) * f(h(j1 + j2 - j)) * f(h(j1 - j2 + j)) * f(h(-j1 + j2 + j)) / f(h(j1 + j2 + j) + 1)
    pre *= f(h(j1 + m1)) * f(h(j1 - m1)) * f(h(j2 + m2)) * f(h(j2 - m2)) * f(h(j + m)) * f(h(j - m))
    s = 0.0
    for z in range(0, h(j1 + j2 + j) + 2):
        ds = [z, h(j1 + j2 - j) - z, h(j1 - m1) - z, h(j2 + m2) - z, h(j - j2 + m1) + z, h(j - j1 - m2) + z]
        if min(ds) < 0:
            continue
        s += (-1) ** z / math.prod(f(x) for x in ds)
    return math.sqrt(pre) * s


def ms(j):
    """The projections of the spin j (doubled), from the top: index 0 is m = j."""
    return list(range(j, -j - 1, -2))


def cg_matrix(j1, j2, j):
    """The isometry X_j -> X_j1 (x) X_j2 as a (dim1 * dim2) x dim matrix (rows i * dim2 + k), like a table coupling."""
    return [[cg(j1, m1, j2, m2, j, m) for m in ms(j)] for m1 in ms(j1) for m2 in ms(j2)]


class SU2:
    """SU(2) as a `table`: labels are doubled spins, couplings the Condon-Shortley coefficients."""

    def __init__(self):
        self._c = {}

    def dim(self, j):
        return j + 1

    def cgs(self, x, y, z):
        key = (x, y, z)
        if key not in self._c:
            ok = abs(x - y) <= z <= x + y and (x + y + z) % 2 == 0
            self._c[key] = [cg_matrix(x, y, z)] if ok else []
        return self._c[key]

    def products(self, x, y):
        return list(range(abs(x - y), x + y + 1, 2))


class Grp:
    """A group table as a `table`."""

    def __init__(self, t):
        self.t = t
        self.labels = [r["label"] for r in t["irreps"]]
        self._dim = {r["label"]: r["dim"] for r in t["irreps"]}
        self._c = {k: [[[complex(v).real for v in row] for row in B] for B in Bs] for k, Bs in t["_cg"].items()}
        for r in t["irreps"]:
            if r["label"] == t["irreps"][0]["label"]:
                self.unit = r["label"]

    def dim(self, x):
        return self._dim[x]

    def cgs(self, x, y, z):
        return self._c.get((x, y, z), [])

    def products(self, x, y):
        return [z for z in self.labels if self._c.get((x, y, z))]


def nine_entry(tab, a, b, c, d, g, e, f, h, k, r=(0, 0, 0), s=(0, 0, 0)):
    """The entry [(e f), (h k)] of the 9-Gamma of ((a b)e (c d)f)g against ((a c)h (b d)k)g:
    tr(L^T P R) / dim g, L = (B^(ab e) (x) B^(cd f)) B^(ef g), R = (B^(ac h) (x) B^(bd k)) B^(hk g),
    P the exchange of the two middle factors: for complex couplings with conj(R), the number N of the step of a chain
    (LeanFS `nineC`), the complex conjugate of the entry of `lftab.nine_block`; for real tables the same."""
    da, db, dc, dd, dg = tab.dim(a), tab.dim(b), tab.dim(c), tab.dim(d), tab.dim(g)
    de, df, dh, dk = tab.dim(e), tab.dim(f), tab.dim(h), tab.dim(k)
    try:
        Bab, Bcd, Bef = tab.cgs(a, b, e)[r[0]], tab.cgs(c, d, f)[r[1]], tab.cgs(e, f, g)[r[2]]
        Bac, Bbd, Bhk = tab.cgs(a, c, h)[s[0]], tab.cgs(b, d, k)[s[1]], tab.cgs(h, k, g)[s[2]]
    except IndexError:
        return 0.0
    Bac, Bbd, Bhk = ([[v.conjugate() for v in row] for row in B] for B in (Bac, Bbd, Bhk))
    # L[(ia ib ic id), ig] = sum_(ie if) Bab[ia ib, ie] Bcd[ic id, if] Bef[ie if, ig]
    tot = 0.0
    # contract in steps: U[ia ib, if, ig] = sum_ie Bab[.., ie] Bef[ie if, ig]
    for ig in range(dg):
        U = [[sum(Bab[x][ie] * Bef[ie * df + jf][ig] for ie in range(de)) for jf in range(df)] for x in range(da * db)]
        V = [[sum(Bac[x][ih] * Bhk[ih * dk + jk][ig] for ih in range(dh)) for jk in range(dk)] for x in range(da * dc)]
        for ia in range(da):
            for ib in range(db):
                u = U[ia * db + ib]
                for ic in range(dc):
                    v = V[ia * dc + ic]
                    for id_ in range(dd):
                        lv = sum(u[jf] * Bcd[ic * dd + id_][jf] for jf in range(df))
                        if lv == 0.0:
                            continue
                        rv = sum(v[jk] * Bbd[ib * dd + id_][jk] for jk in range(dk))
                        tot += lv * rv
    return tot / dg


def six_entry(tab, a, b, c, d, e, f):
    """The entry [e, f] of the 6-Gamma of ((a b)e c)d against (a (b c)f)d (`lftab.six_block`), multiplicity free."""
    da, db, dc, dd = tab.dim(a), tab.dim(b), tab.dim(c), tab.dim(d)
    de, df = tab.dim(e), tab.dim(f)
    try:
        Bab, Bec, Bbc, Baf = tab.cgs(a, b, e)[0], tab.cgs(e, c, d)[0], tab.cgs(b, c, f)[0], tab.cgs(a, f, d)[0]
    except IndexError:
        return 0.0
    tot = 0.0
    for ia in range(da):
        for ib in range(db):
            for ic in range(dc):
                for idd in range(dd):
                    lv = sum(Bab[ia * db + ib][ie] * Bec[ie * dc + ic][idd] for ie in range(de))
                    if lv == 0.0:
                        continue
                    rv = sum(Bbc[ib * dc + ic][jf] * Baf[ia * df + jf][idd] for jf in range(df))
                    tot += lv * rv
    return tot / dd


def swap_sign(tab, x, y, z):
    """s with B^(y x -> z)[(j, i), k] = s B^(x y -> z)[(i, j), k] (multiplicity free, real; +-1)."""
    A, B = tab.cgs(x, y, z)[0], tab.cgs(y, x, z)[0]
    dx, dy = tab.dim(x), tab.dim(y)
    s = sum(A[i * dy + j][k] * B[j * dx + i][k] for i in range(dx) for j in range(dy) for k in range(tab.dim(z)))
    s /= tab.dim(z)
    assert abs(abs(s) - 1) < 1e-9, (x, y, z, s)
    return 1 if s > 0 else -1


SPIN = SU2()


# ---------------------------------------------------------------- Fock space
def popcount(x):
    return bin(x).count("1")


class Space:
    def __init__(self, t, gammas):
        """t: a loaded group table; gammas: the irreps of the shells 1..N (index 0 = shell 1, the lowest)."""
        self.t, self.G = t, Grp(t)
        self.gam = list(gammas)
        self.N = len(self.gam)
        self.d = [self.G.dim(x) for x in self.gam]
        self.off = [0] * self.N
        o = 0
        for s in range(self.N - 1, -1, -1):
            self.off[s] = o
            o += 2 * self.d[s]
        self.nso = o

    def so(self, s, i, sigma):
        return self.off[s] + sigma * self.d[s] + i

    def where(self, p):
        for s in range(self.N):
            if self.off[s] <= p < self.off[s] + 2 * self.d[s]:
                q = p - self.off[s]
                return s, q % self.d[s], q // self.d[s]

    # --- elementary operators on vectors {mask: coef}
    @staticmethod
    def apply_string(ops, mask):
        """ops: tuple of (kind, p), applied right to left to the determinant; (sign, mask) or None."""
        sign = 1
        for kind, p in reversed(ops):
            bit = 1 << p
            if kind == "c":
                if mask & bit:
                    return None
            elif not mask & bit:
                return None
            if popcount(mask & (bit - 1)) & 1:
                sign = -sign
            mask ^= bit
        return sign, mask


class Op:
    """A polynomial in creation ('c', p) and annihilation ('a', p) operators: {string: coef}."""

    def __init__(self, terms=None):
        self.terms = {k: v for k, v in (terms or {}).items() if abs(v) > EPS}

    @staticmethod
    def one():
        return Op({(): 1.0})

    @staticmethod
    def c(p):
        return Op({(("c", p),): 1.0})

    @staticmethod
    def a(p):
        return Op({(("a", p),): 1.0})

    def __mul__(self, o):
        if not isinstance(o, Op):
            return Op({k: v * o for k, v in self.terms.items()})
        out = {}
        for k1, v1 in self.terms.items():
            for k2, v2 in o.terms.items():
                out[k1 + k2] = out.get(k1 + k2, 0.0) + v1 * v2
        return Op(out)

    __rmul__ = lambda self, x: self * x

    def __add__(self, o):
        out = dict(self.terms)
        for k, v in o.terms.items():
            out[k] = out.get(k, 0.0) + v
        return Op(out)

    def __sub__(self, o):
        return self + o * (-1.0)

    def apply(self, vec):
        out = {}
        for ops, c in self.terms.items():
            for mask, v in vec.items():
                r = Space.apply_string(ops, mask)
                if r is not None:
                    out[r[1]] = out.get(r[1], 0.0) + c * v * r[0]
        return {k: v for k, v in out.items() if abs(v) > EPS}

    def parity(self):
        ps = {len(k) % 2 for k in self.terms}
        assert len(ps) <= 1
        return ps.pop() if ps else 0

    def dagger(self):
        return Op({tuple(("a" if k == "c" else "c", p) for k, p in reversed(s)): v for s, v in self.terms.items()})


def dot(a, b):
    if len(a) > len(b):
        a, b = b, a
    return sum(v * b.get(k, 0.0) for k, v in a.items())


def axpy(y, a, x):
    out = dict(y)
    for k, v in x.items():
        out[k] = out.get(k, 0.0) + a * v
    return {k: v for k, v in out.items() if abs(v) > EPS}


def vec_op(vec):
    """The polynomial X+ of creation operators with X+ |0> = vec."""
    out = {}
    for mask, v in vec.items():
        ps = [p for p in range(mask.bit_length()) if mask >> p & 1]
        out[tuple(("c", p) for p in ps)] = v
    return Op(out)


# ---------------------------------------------------------------- multiplets and tensor operators
class Mult:
    """|Gamma g, S M>: comps[(g, m2)] = vector."""

    def __init__(self, Gam, S2, comps, n, label=None):
        self.Gam, self.S2, self.comps, self.n, self.label = Gam, S2, comps, n, label


class TOp:
    """T^(kappa k)_(q mu): comps[(q, m2)] = Op; k2 the doubled spin rank; p the parity of the number of operators."""

    def __init__(self, kap, k2, comps, label=None):
        self.kap, self.k2, self.comps, self.label = kap, k2, comps, label
        ps = {o.parity() for o in comps.values() if o.terms}
        assert len(ps) <= 1
        self.p = ps.pop() if ps else 0

    def is_zero(self):
        return not any(o.terms for o in self.comps.values())


def lower_all(sp, top, S2):
    """From the components at M = S ({g: vec}) all components {(g, m2): vec} by S-."""
    Sm = Op()
    for s in range(sp.N):
        for i in range(sp.d[s]):
            Sm = Sm + Op.c(sp.so(s, i, 1)) * Op.a(sp.so(s, i, 0))
    comps = {}
    cur = dict(top)
    for m2 in ms(S2):
        for g, v in cur.items():
            comps[(g, m2)] = v
        if m2 > -S2:
            S, M = S2 / 2, m2 / 2
            c = math.sqrt((S + M) * (S - M + 1))
            cur = {g: {k: x / c for k, x in Sm.apply(v).items()} for g, v in cur.items()}
    return comps


_shell_cache = {}


def shell_states(sp, s):
    """The states of the shell s (0-based) of the space: {n: [Mult]} with the labels (n, v, 2S, Gamma, tau) of
    tools/gen_shells.py (works for dim 1 as well)."""
    group = sp.t["name"] if "name" in sp.t else None
    key = (id(sp.t), sp.gam[s])
    if key not in _shell_cache:
        _shell_cache[key] = build_shell(sp.t, sp.gam[s])
    raw = _shell_cache[key]
    d = sp.d[s]
    out = {}
    for n, lst in raw.items():
        out[n] = []
        for lab, comps in lst:
            top = {}
            for g, vec in comps.items():
                w = {}
                for (u, dn), c in vec.items():
                    mask = 0
                    for i in u:
                        mask |= 1 << sp.so(s, i, 0)
                    for i in dn:
                        mask |= 1 << sp.so(s, i, 1)
                    w[mask] = c
                top[g] = w
            out[n].append(Mult(lab[2], lab[1], lower_all(sp, top, lab[1]), n, label=(n,) + tuple(lab)))
    return out


def build_shell(t, gamma):
    """gen_shells.build on an already loaded table: {n: [(label, {g: {det: coef}})]}."""
    sh = GS.Shell.__new__(GS.Shell)
    saved = GS.L.load
    GS.L.load = lambda path: t
    try:
        tt, sh, states = GS.build("?", gamma, with_states=True)
    finally:
        GS.L.load = saved
    return {n: [(lab, comps) for lab, comps, _ in lst] for n, lst in states.items()}


def couple(sp, X, Y, Gam, S2, r=0):
    """(X Y) -> (Gam, S2), X on the left (see the module docstring); None if there is no coupling."""
    Bs = sp.G.cgs(X.Gam, Y.Gam, Gam)
    if len(Bs) <= r or not (abs(X.S2 - Y.S2) <= S2 <= X.S2 + Y.S2) or (X.S2 + Y.S2 + S2) % 2:
        return None
    B = Bs[r]
    dX, dY, dG = sp.G.dim(X.Gam), sp.G.dim(Y.Gam), sp.G.dim(Gam)
    xop = {key: vec_op(v) for key, v in X.comps.items()}
    comps = {}
    for g in range(dG):
        for m2 in ms(S2):
            acc = {}
            for i in range(dX):
                for j in range(dY):
                    b = B[i * dY + j][g]
                    if abs(b) < EPS:
                        continue
                    for mx in ms(X.S2):
                        my = m2 - mx
                        if abs(my) > Y.S2:
                            continue
                        c = cg(X.S2, mx, Y.S2, my, S2, m2)
                        if abs(c) < EPS:
                            continue
                        acc = axpy(acc, b * c, xop[(i, mx)].apply(Y.comps[(j, my)]))
            comps[(g, m2)] = acc
    return Mult(Gam, S2, comps, X.n + Y.n, label=("cpl", X.label, Y.label, Gam, S2))


def cprod(sp, A, Bo, kap, k2, r=0):
    """(A B)^(kap k), A on the left."""
    Bs = sp.G.cgs(A.kap, Bo.kap, kap)
    if len(Bs) <= r or not (abs(A.k2 - Bo.k2) <= k2 <= A.k2 + Bo.k2) or (A.k2 + Bo.k2 + k2) % 2:
        return None
    B = Bs[r]
    dA, dB, dK = sp.G.dim(A.kap), sp.G.dim(Bo.kap), sp.G.dim(kap)
    comps = {}
    for q in range(dK):
        for m2 in ms(k2):
            acc = Op()
            for i in range(dA):
                for j in range(dB):
                    b = B[i * dB + j][q]
                    if abs(b) < EPS:
                        continue
                    for ma in ms(A.k2):
                        mb = m2 - ma
                        if abs(mb) > Bo.k2:
                            continue
                        c = cg(A.k2, ma, Bo.k2, mb, k2, m2)
                        if abs(c) < EPS:
                            continue
                        acc = acc + (A.comps[(i, ma)] * Bo.comps[(j, mb)]) * (b * c)
            comps[(q, m2)] = acc
    return TOp(kap, k2, comps, label=("cprod", A.label, Bo.label, kap, k2))


def reduced(sp, bra, T, ket):
    """The reduced elements R_r (list over the copies of kappa (x) Gamma' -> Gamma) and the largest deviation of
    the matrix elements from the Wigner-Eckart form. [] if the coupling does not exist."""
    Bs = sp.G.cgs(T.kap, ket.Gam, bra.Gam)
    if not Bs or not (abs(T.k2 - ket.S2) <= bra.S2 <= T.k2 + ket.S2) or (T.k2 + ket.S2 + bra.S2) % 2:
        return [], 0.0
    dK, dKet, dBra = sp.G.dim(T.kap), sp.G.dim(ket.Gam), sp.G.dim(bra.Gam)
    me = {}
    for q in range(dK):
        for mu in ms(T.k2):
            op = T.comps[(q, mu)]
            for gp in range(dKet):
                for mp in ms(ket.S2):
                    m = mu + mp
                    if abs(m) > bra.S2:
                        continue
                    img = op.apply(ket.comps[(gp, mp)])
                    for g in range(dBra):
                        me[(g, m, q, mu, gp, mp)] = dot(bra.comps[(g, m)], img)
    Rs = []
    for B in Bs:
        s = sum(B[q * dKet + gp][g] * cg(T.k2, mu, ket.S2, mp, bra.S2, m) * v
                for (g, m, q, mu, gp, mp), v in me.items())
        Rs.append(s / (dBra * (bra.S2 + 1)))
    worst = 0.0
    for (g, m, q, mu, gp, mp), v in me.items():
        rec = cg(T.k2, mu, ket.S2, mp, bra.S2, m) * sum(B[q * dKet + gp][g] * R for B, R in zip(Bs, Rs))
        worst = max(worst, abs(rec - v))
    return Rs, worst


def nonzero_outside(sp, bra, T, ket):
    """The largest matrix element of T between the multiplets (to see that a forbidden block vanishes)."""
    worst = 0.0
    for (q, mu), op in T.comps.items():
        for kc in ket.comps.values():
            img = op.apply(kc)
            for bc in bra.comps.values():
                worst = max(worst, abs(dot(bc, img)))
    return worst


# ---------------------------------------------------------------- the elementary tensors of a shell
def create_op(sp, s):
    """a+ of the shell s: the tensor (gamma_s, 1/2), components a+_(i sigma)."""
    return TOp(sp.gam[s], 1, {(i, 1 - 2 * sg): Op.c(sp.so(s, i, sg)) for i in range(sp.d[s]) for sg in (0, 1)},
               label=("C", s))


def ann_op(sp, s):
    """a~ of the shell s: the tensor (gamma_s, 1/2) with a~_(i, +1/2) = a_(i down), a~_(i, -1/2) = -a_(i up)
    (a~_m = (-1)^(1/2 - m) a_(-m); the orbitals are real, so no change of the component i)."""
    comps = {}
    for i in range(sp.d[s]):
        comps[(i, 1)] = Op.a(sp.so(s, i, 1))
        comps[(i, -1)] = Op.a(sp.so(s, i, 0)) * (-1.0)
    return TOp(sp.gam[s], 1, comps, label=("A", s))


def unit_op(sp):
    return TOp(sp.G.unit, 0, {(0, 0): Op.one()}, label=("I",))


# ---------------------------------------------------------------- coupling trees
# A tree is a leaf (an int: the position of a factor) or a node (left, right, label). For a `table` (Grp or SPIN)
# and the labels of the leaves, `tree_tensor` is the isometry X_label -> (x) X_leaf with the factors in the planar
# order of the tree, as {multi-index over the leaves in the order of their positions: [row over the components]}.
def tree_leaves(tree):
    if isinstance(tree, int):
        return [tree]
    return tree_leaves(tree[0]) + tree_leaves(tree[1])


def tree_label(tree, leaf):
    return leaf[tree] if isinstance(tree, int) else tree[2]


def _tree_mat(tab, tree, leaf):
    """(leaves in planar order, dims, matrix rows = flat multi-index, columns = components)."""
    if isinstance(tree, int):
        d = tab.dim(leaf[tree])
        return [tree], [d], [[1.0 if i == j else 0.0 for j in range(d)] for i in range(d)]
    lv1, d1, M1 = _tree_mat(tab, tree[0], leaf)
    lv2, d2, M2 = _tree_mat(tab, tree[1], leaf)
    x, y, z = tree_label(tree[0], leaf), tree_label(tree[1], leaf), tree[2]
    Bs = tab.cgs(x, y, z)
    if not Bs or M1 is None or M2 is None:
        return lv1 + lv2, d1 + d2, None
    B = Bs[0]
    dx, dy, dz = tab.dim(x), tab.dim(y), tab.dim(z)
    M = []
    for r1 in M1:
        for r2 in M2:
            M.append([sum(r1[i] * r2[j] * B[i * dy + j][q] for i in range(dx) if r1[i] for j in range(dy) if r2[j])
                      for q in range(dz)])
    return lv1 + lv2, d1 + d2, M


def tree_tensor(tab, tree, leaf):
    lv, dims, M = _tree_mat(tab, tree, leaf)
    if M is None:
        return None
    out = {}
    n = len(lv)
    pos = sorted(range(n), key=lambda k: lv[k])
    idx = [0] * n
    for flat, row in enumerate(M):
        f = flat
        for k in range(n - 1, -1, -1):
            idx[k] = f % dims[k]
            f //= dims[k]
        if any(abs(v) > EPS for v in row):
            out[tuple(idx[k] for k in pos)] = row
    return out


def tree_overlap(tab, t1, t2, leaf):
    """<t1 | t2> / dim: the recoupling coefficient between two coupling trees of the same factors (same root label).
    A product coupled by t2 is the sum over the labels of t1 of this number times the product coupled by t1."""
    A, B = tree_tensor(tab, t1, leaf), tree_tensor(tab, t2, leaf)
    if A is None or B is None:
        return 0.0
    dz = tab.dim(tree_label(t1, leaf))
    return sum(sum(a * b for a, b in zip(row, B[key])) for key, row in A.items() if key in B) / dz


def tree_labelings(tab, shape, leaf, root=None):
    """All trees of a shape (nested pairs of leaf positions) with the internal labels allowed by the products;
    the root label fixed if given."""
    if isinstance(shape, int):
        return [shape]
    out = []
    for L1 in tree_labelings(tab, shape[0], leaf):
        for L2 in tree_labelings(tab, shape[1], leaf):
            for z in tab.products(tree_label(L1, leaf), tree_label(L2, leaf)):
                if root is None or z == root:
                    out.append((L1, L2, z))
    return out


def tree_operator(sp, tree_g, tree_s, ops, order=None):
    """The product of the tensor operators ops[0..] taken in the given order of positions (default 0, 1, 2, ...),
    coupled in space by tree_g and in spin by tree_s (trees over the positions)."""
    n = len(ops)
    order = list(range(n)) if order is None else order
    cg_g = tree_tensor(sp.G, tree_g, [o.kap for o in ops])
    cg_s = tree_tensor(SPIN, tree_s, [o.k2 for o in ops])
    kap, k2 = tree_label(tree_g, [o.kap for o in ops]), tree_label(tree_s, [o.k2 for o in ops])
    comps = {(q, m): Op() for q in range(sp.G.dim(kap)) for m in ms(k2)}
    if cg_g is None or cg_s is None:
        return TOp(kap, k2, comps)
    acc = {key: {} for key in comps}
    for gi, grow in cg_g.items():
        for si, srow in cg_s.items():
            prod = Op.one()
            for pos in order:
                prod = prod * ops[pos].comps[(gi[pos], ms(ops[pos].k2)[si[pos]])]
            for q, gv in enumerate(grow):
                if abs(gv) < EPS:
                    continue
                for im, sv in enumerate(srow):
                    if abs(sv) < EPS:
                        continue
                    a = acc[(q, ms(k2)[im])]
                    for s_, v in prod.terms.items():
                        a[s_] = a.get(s_, 0.0) + gv * sv * v
    return TOp(kap, k2, {key: Op(v) for key, v in acc.items()})


def perm_sign(seq):
    """The sign of the permutation that sorts seq (stable)."""
    s = 1
    seq = list(seq)
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            if seq[i] > seq[j]:
                s = -s
    return s


def same_op(A, B, vecs):
    """The largest difference of two tensor operators (component by component) on the given vectors."""
    worst = 0.0
    for key in A.comps:
        for v in vecs:
            x, y = A.comps[key].apply(v), B.comps[key].apply(v)
            for k in set(x) | set(y):
                worst = max(worst, abs(x.get(k, 0.0) - y.get(k, 0.0)))
    return worst


def all_dets(sp, n):
    import itertools
    return [{sum(1 << p for p in c): 1.0} for c in itertools.combinations(range(sp.nso), n)]
