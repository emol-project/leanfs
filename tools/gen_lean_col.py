"""Lean kernel certificate of the recouplings and the pentagon of a coupling table, at the first columns.

    python tools/gen_lean_col.py tables/lf/I_double.json IStar [outdir] --exact
    python tools/gen_lean_col.py tables/lf/O_double.json OStar [outdir] [--after=Module]

With --exact the table is rebuilt by tools/exact_double.py (couplings c0 / sqrt(nu) with c0 in K, for a table
whose numbers leave K = Q(sqrt2, sqrt3, sqrt5, i), as I*), and the modules Tab<Name>Data.lean, Tab<Name>Rep.lean
of tools/gen_lean_tabq.py are written first (couplings c0 made primitive integral, then times the scale of the
irreps; no isometry). The Lean table then has the couplings c0, their partners c0 / nu and the blocks
G0 = F0 / mu (the coefficients of the unnormalized conjugate trees), the last two times one integer s.
Without --exact the table is read as tools/gen_lean_tabq.py does (with all its exact checks). It writes

  LeanFS/Tab<Name>ColSix<k>.lean the 6-Gamma blocks on the positions `TabPent.Tab.posL`, `posR`, one def per
                                first irrep, split into files by size
  LeanFS/Tab<Name>ColData.lean  the table as a `TabCol.TabC`: dimensions, multiplicities, the couplings
                                `c<x>_<y>_<z>` of `Tab<Name>Data.lean` and their partners, the matrices of the
                                generators, and for every irrep words in the generators from e0 with a right
                                inverse; the kernel checks that the partners are orthogonal to the couplings
                                (`orth_<x>`), the couplings intertwine the generators (`gen_<x>`), and the words span
                                (`cyc_<x>`)
  LeanFS/Tab<Name>Col<k>.lean   the kernel checks that the blocks (a b c d) recouple the first columns of the
                                conjugate trees, one declaration `col_<a>_<b>_<c>` per a b c (per a b c d for the
                                triples above MAXWORK), split into files by the work
  LeanFS/Tab<Name>Col.lean      the recouplings and the pentagon equation (`isSix`, `pentagon`, from `TabCol.TabC.isSix`, `pentagon`)

With --exact the checks `gen_<x>` are split by generator and irrep (LeanFS/TabColGen.lean), to bound the memory.

With --mod (I*, whose numbers are dense in K) the kernel checks every identity by its residue modulo one large prime
and a bound on its size (LeanFS/TabMod.lean, TabModW.lean; `to_mod`); the theorems are the same.

With --mod --parity-of=IStar (I_h*) the theorems on the irreps go to Tab<Name>Rows<k> (`split_rows`).

With --exact --parity-of=I (I_h) only Tab<Name>Data, Tab<Name>Rep and Tab<Name>Cg<k> (the intertwining theorems, CGFILE
of them per file) are written: the recouplings are those of the base.

Each file imports the one before (and `Tab<Name>ColData` imports `--after`), so that lake builds them one at a
time. Standard library only.
"""
import math
import os
import random
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_lean_tabq as G  # noqa: E402
import gen_lean_pent as P  # noqa: E402

MAXWORK = int(os.environ.get("MAXWORK", 200000))


# ---------------------------------------------------------------- exact linear algebra over K
def gal(x, f):
    """The automorphism of Q(sqrt2, sqrt3, sqrt5, i) that flips the signs of the generators in the mask f."""
    return G.Q({k: (-c if bin(k & f).count("1") % 2 else c) for k, c in x.v.items()})


def det(A):
    """Determinant by expansion with memo over column subsets."""
    n = len(A)
    memo = {}

    def rec2(r, cols):
        """the minor of rows r.. and the columns not in cols (the sign of a column: the free ones before it)"""
        if r == n:
            return G.ONE
        key = (r, cols)
        if key in memo:
            return memo[key]
        acc = G.ZERO
        k = 0
        for c in range(n):
            if cols >> c & 1:
                continue
            if not A[r][c].iszero():
                t = A[r][c] * rec2(r + 1, cols | 1 << c)
                acc = acc + t if k % 2 == 0 else acc - t
            k += 1
        memo[key] = acc
        return acc
    return rec2(0, 0)


def minor(A, i, j):
    return [[A[r][c] for c in range(len(A)) if c != j] for r in range(len(A)) if r != i]


def adjugate(A):
    n = len(A)
    if n == 1:
        return [[G.ONE]]
    return [[(det(minor(A, j, i)) if (i + j) % 2 == 0 else -det(minor(A, j, i))) for j in range(n)]
            for i in range(n)]


def norm_cofactor(x):
    """c with x c rational: the product of the other conjugates of x."""
    orbit = []
    for f in range(16):
        y = gal(x, f)
        if y not in orbit:
            orbit.append(y)
    c = G.ONE
    for y in orbit[1:]:
        c = c * y
    r = x * c
    G.need(set(r.v) <= {0}, "norm not rational")
    return c, r.v.get(0, Fr(0))


def rank(vecs):
    """numerical rank of complex vectors (Gaussian elimination)."""
    rows = [[complex(v) for v in vec] for vec in vecs]
    r = 0
    m = len(rows[0]) if rows else 0
    for c in range(m):
        piv = max(range(r, len(rows)), key=lambda i: abs(rows[i][c]), default=None)
        if piv is None or abs(rows[piv][c]) < 1e-9:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r:
                f = rows[i][c] / rows[r][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def words_of(gens, d):
    """Words from e0 in the matrices gens (exact, over K) spanning K^d: [(parent, generator, vector)]."""
    e0 = [G.ONE if q == 0 else G.ZERO for q in range(d)]
    out = [(0, 0, e0)]
    i = 0
    while len(out) < d:
        G.need(i < len(out), "the words do not span")
        v = out[i][2]
        for k, M in enumerate(gens):
            w = [sum((M[q][q2] * v[q2] for q2 in range(d)), G.ZERO) for q in range(d)]
            if rank([[x.cplx() for x in u[2]] for u in out] + [[x.cplx() for x in w]]) > len(out):
                out.append((i, k, w))
                if len(out) == d:
                    break
        i += 1
    return out


def right_inverse(cols, d):
    """Q integral and t integer with P Q = t 1, P the matrix of the columns."""
    Pm = [[cols[l][q] for l in range(d)] for q in range(d)]
    D = det(Pm)
    G.need(not D.iszero(), "words dependent")
    c, N = norm_cofactor(D)
    A = adjugate(Pm)
    Qm = [[A[l][q] * c for q in range(d)] for l in range(d)]
    den = N.denominator
    for row in Qm:
        for v in row:
            for x in v.v.values():
                den = den * x.denominator // G.math.gcd(den, x.denominator)
    Qm = [[v.scale(den) for v in row] for row in Qm]
    t = N * den
    G.need(t.denominator == 1, "t not integral")
    for p in range(d):
        for q in range(d):
            s = sum((Pm[p][l] * Qm[l][q] for l in range(d)), G.ZERO)
            G.need(s == (G.Q.of(t) if p == q else G.ZERO), "right inverse")
    return Qm, int(t)


def lit(v):
    """A V literal of an element with integral coordinates."""
    for c in v.v.values():
        G.need(c.denominator == 1, "not integral")
    return G.wlit(v, 1)


# ---------------------------------------------------------------- the data to write
def dens(v):
    out = 1
    for c in v.v.values():
        out = out * c.denominator // math.gcd(out, c.denominator)
    return out


def lcm(a, b):
    return a * b // math.gcd(a, b)


def mfun(cg):
    return lambda x, y, z: len(cg.get((x, y, z), []))


def positions(n, m):
    def posL(a, b, c, d, e, k1, k2):
        return sum(m(a, b, e2) * m(e2, c, d) for e2 in range(e)) + k1 * m(e, c, d) + k2

    def posR(a, b, c, d, f, k3, k4):
        return sum(m(b, c, f2) * m(a, f2, d) for f2 in range(f)) + k3 * m(a, f, d) + k4
    return posL, posR


def prepare_norm(D):
    """A table read by gen_lean_tabq.build (unitary couplings in K): everything times its scale S."""
    S = G.scale_of(D)
    blocks, m, _ = P.layout(D)
    return dict(src=D["src"], labels=D["labels"], dim=D["dim"], m=m, mul=D["mul"], rep=D["rep"], S=S, s=S,
                cpd=None, blocks={k: [[v.scale(S) for v in row] for row in M] for k, M in blocks.items()},
                note="")


def prepare_exact(X):
    """A table of tools/exact_double.py: the couplings c0 made primitive integral (times kappa), then times the
    scale S of the irreps (as gen_lean_tabq.emit writes them); the blocks G0 = F0 / mu (the coefficients of the
    unnormalized conjugate trees) and the partners c / nu, both times one integer s."""
    dim, cg, rep = X["dim"], X["cg"], X["rep"]
    n = len(dim)
    S = 1
    for mats in rep:
        for M in mats:
            for row in M:
                for v in row:
                    S = lcm(S, dens(v))
    C, nuC, kap = {}, {}, {}
    for key, Bs in cg.items():
        C[key], nuC[key], kap[key] = [], [], []
        for B0, nu in Bs:
            dd, g = 1, 0
            for row in B0:
                for v in row:
                    dd = lcm(dd, dens(v))
            for row in B0:
                for v in row:
                    for c in v.v.values():
                        g = math.gcd(g, (c * dd).numerator)
            k = Fr(dd, g)
            C[key].append([[v.scale(k * S) for v in row] for row in B0])
            nuC[key].append(nu.scale((k * S) ** 2))
            kap[key].append(k * S)
    m = mfun(cg)
    posL, posR = positions(n, m)
    G0 = {}
    s_ = 1
    inv_mu = {}
    for blk in X["six"]:
        a, b, c, d = blk["abcd"]
        kl = [kap[(a, b, e)][r] * kap[(e, c, d)][q] for e, r, q in blk["left"]]
        kr = [kap[(b, c, f)][r] * kap[(a, f, d)][q] for f, r, q in blk["right"]]
        nL = len(blk["left"])
        M = [[G.ZERO] * nL for _ in range(nL)]
        for jj, (f, k3, k4) in enumerate(blk["right"]):
            key = (blk["mu"][jj].scale(kr[jj] ** 2))
            iv = X_inv(key, inv_mu)
            for ii, (e, k1, k2) in enumerate(blk["left"]):
                v = blk["F0"][ii][jj].scale(kl[ii] * kr[jj]) * iv
                M[posL(a, b, c, d, e, k1, k2)][posR(a, b, c, d, f, k3, k4)] = v
                s_ = lcm(s_, dens(v))
        G0[(a, b, c, d)] = M
    part = {}
    for key in C:
        for r, (Cm, nu) in enumerate(zip(C[key], nuC[key])):
            iv = X_inv(nu, inv_mu)
            Dm = [[v * iv for v in row] for row in Cm]
            part[(key, r)] = Dm
            for row in Dm:
                for v in row:
                    s_ = lcm(s_, dens(v))
    cpd = {k: [[v.scale(s_ * s_) for v in row] for row in Dm] for k, Dm in part.items()}
    blocks = {k: [[v.scale(s_) for v in row] for row in M] for k, M in G0.items()}
    return dict(src=X["src"], labels=X["labels"], dim=dim, m=m, mul=X["mul"], rep=rep, S=S, s=s_, cpd=cpd,
                blocks=blocks, C=C, note=" (the couplings unnormalized, `tools/exact_double.py`)")


def X_inv(v, cache):
    k = frozenset(v.v.items())
    if k not in cache:
        import exact_double as XD
        cache[k] = XD.inv(v)
    return cache[k]


# ---------------------------------------------------------------- Lean output
MAXCHARS = 1500000


def emit_col(D, name, outdir, after=None):
    """D from prepare_norm or prepare_exact."""
    labels, dim, m, rep, S, s6 = D["labels"], D["dim"], D["m"], D["rep"], D["S"], D["s"]
    n = len(labels)
    blocks = D["blocks"]
    # the work at the first column only
    workc, workd = {}, {}
    for a in range(n):
        for b in range(n):
            for c in range(n):
                w = 0
                for d in range(n):
                    Ls = [(e, k1, k2) for e in range(n) for k1 in range(m(a, b, e)) for k2 in range(m(e, c, d))]
                    Rs = [(f, k3, k4) for f in range(n) for k3 in range(m(b, c, f)) for k4 in range(m(a, f, d))]
                    Nn = dim[a] * dim[b] * dim[c]
                    workd[(a, b, c, d)] = sum(Nn * (dim[e] + sum(dim[f] for f, _, _ in Rs)) for e, _, _ in Ls)
                    w += workd[(a, b, c, d)]
                workc[(a, b, c)] = w
    E, GS, _, _, _ = G.words(D["mul"])
    ng = len(GS)
    # the conjugate generator matrices times S, and the words
    gm = [[[[v.scale(S).conj() for v in row] for row in rep[x][g]] for x in range(n)] for g in GS]
    W = []
    for x in range(n):
        ws = words_of([gm[k][x] for k in range(ng)], dim[x])
        Qm, t = right_inverse([w[2] for w in ws], dim[x])
        W.append((ws, Qm, t))
    mm = max(1, max(m(x, y, z) for x in range(n) for y in range(n) for z in range(n)))
    ns = f"TabCertQ.{name}"
    head = "Generated by `tools/gen_lean_col.py`; do not edit."
    files = {}
    mult = [m(x, y, z) for x in range(n) for y in range(n) for z in range(n)]
    keys = []
    for c in range(n ** 3 * mm):
        k, xyz = c % mm, c // mm
        x, y, z = xyz // (n * n), xyz // n % n, xyz % n
        keys.append((x, y, z, k) if k < m(x, y, z) else None)
    cpl = [None if q is None else G.cname(q[0], q[1], q[2], q[3], m(q[0], q[1], q[2])) for q in keys]

    def blk(M):
        if M is None:
            return "BT.lf (BT.lf V.z)"
        return G.bt(M, lambda row: G.bt(row, lit, 0), 0)
    gens = [f"getW (r{x} ⟨{GS[k]}, by decide⟩)" for k in range(ng) for x in range(n)]
    wm = max(dim)
    wpar = [W[x][0][l][0] if l < dim[x] else 0 for x in range(n) for l in range(wm)]
    wgen = [W[x][0][l][1] if l < dim[x] else 0 for x in range(n) for l in range(wm)]

    def vecs(x):
        return G.bt([G.bt([lit(v) for v in W[x][0][l][2]], str, 0) for l in range(dim[x])], str, 0)

    def qs(x):
        return G.bt([G.bt([lit(v) for v in W[x][1][l]], str, 0) for l in range(dim[x])], str, 0)

    def module_head(prev, title, doc):
        return [f"import LeanFS.{prev}", "", "/-!", f"# The table `{D['src']}`: {title} (stage B4, first columns, "
                "generated)", "", head + " " + doc,
                f"(It imports `{prev}` only so that the modules are built one at a time.)", "-/", "",
                f"namespace {ns}", "", "open TabCertQ TabPent TabCol", ""]
    # the blocks, one def per first irrep a, split into files by size
    prev = f"Tab{name}Rep" if D["cpd"] is not None else f"Tab{name}Data"
    first = True
    sixdefs, cur, size, k6 = [], [], 0, 0

    def flush(cur, k6, prev, first):
        fn = f"Tab{name}ColSix{k6}"
        lines = module_head(prev, f"the 6-Γ blocks `({', '.join(labels[a] for a, _ in cur)} b c d)`",
                            f"`Col.six<a>`: the blocks `(a b c d)` at `(b {n} + c) {n} + d`, on the positions "
                            f"`TabPent.Tab.posL`, `posR`, times `{s6}`{D['note']}.")
        if first:
            lines = ["import LeanFS.TabCol"] + lines
            if after:
                lines = [f"import LeanFS.{after}"] + lines
        lines += ["namespace Col", ""]
        for a, txt in cur:
            lines += [f"def six{a} : BT (BT (BT V)) :=", txt, ""]
        lines += ["end Col", "", f"end {ns}"]
        files[fn + ".lean"] = lines
        return fn
    for a in range(n):
        codes = [blocks.get((a, code // n ** 2, code // n % n, code % n)) for code in range(n ** 3)]
        txt = G.bt(codes, blk, 1)
        if cur and size + len(txt) > MAXCHARS:
            prev = flush(cur, k6, prev, first)
            first, cur, size, k6 = False, [], 0, k6 + 1
        cur.append((a, txt))
        size += len(txt)
    prev = flush(cur, k6, prev, first)
    data = [f"import LeanFS.{prev}"]
    if D["cpd"] is not None:
        data.append(f"import LeanFS.Tab{name}Rep")
        data.append("import LeanFS.TabColGen")
    else:
        data.append(f"import LeanFS.Tab{name}Data")
    data += [
        "",
        "/-!",
        f"# The table `{D['src']}` with generators and words (stage B4, first columns, generated)",
        "",
        head + " `tabc` is the table as a `TabCol.TabC`: the couplings `c<x>_<y>_<z>` of",
        f"`Tab{name}Data`" + (" (their own partners)" if D["cpd"] is None else
                               f" with partners `d<x>_<y>_<z>` (the couplings over their norms, times `{s6}²`)")
        + ", the 6-Γ blocks `Col.six<a>`, the",
        f"matrices of the generators `{', '.join(map(str, GS))}` (times `{S}`), and the words of every irrep.",
        "`orth_<x>`: the partners are orthogonal to the couplings out of `x`; `gen_<x>`: the couplings out of `x`",
        "intertwine the generators; `cyc_<x>`: the words of `x` span.",
        "-/",
        "",
        f"namespace {ns}",
        "",
        "open TabCertQ TabPent TabCol",
        "",
        "namespace Col",
        "",
    ]
    if D["cpd"] is not None:
        for q in keys:
            if q is None:
                continue
            x, y, z, k = q
            data.append(f"def {G.cname(x, y, z, k, m(x, y, z)).replace('c', 'd', 1)} : MV ({dim[x]} * {dim[y]}) "
                        f"{dim[z]} := " + "![" + ", ".join("![" + ", ".join(lit(v) for v in row) + "]"
                                                             for row in D["cpd"][((x, y, z), k)]) + "]")
        data.append("")
    data += [
        f"def dimT : BT ℕ := {G.bt(dim, str, 0)}",
        "",
        "def multT : BT ℕ :=",
        "  " + G.bt(mult, str, 0),
        "",
        "def cplT : BT (ℕ → ℕ → V) :=",
        G.bt(cpl, lambda c: "fun _ _ => V.z" if c is None else f"getW {c}", 1),
        "",
    ]
    if D["cpd"] is not None:
        data += ["def cpdT : BT (ℕ → ℕ → V) :=",
                 G.bt(cpl, lambda c: "fun _ _ => V.z" if c is None else f"getW {c.replace('c', 'd', 1)}", 1), ""]
    data += [
        f"def sixA : BT (BT (BT (BT V))) := {G.bt([f'six{a}' for a in range(n)], str, 0)}",
        "",
        f"/-- The generators, at `k * {n} + x`. -/",
        "def genT : BT (ℕ → ℕ → V) :=",
        G.bt(gens, lambda s: s, 1),
        "",
        f"/-- The words, at `x * {wm} + l`. -/",
        f"def wparT : BT ℕ := {G.bt(wpar, str, 0)}",
        "",
        f"def wgenT : BT ℕ := {G.bt(wgen, str, 0)}",
        "",
        "def wvecT : BT (BT (BT V)) :=",
        G.bt([vecs(x) for x in range(n)], lambda s: s, 1),
        "",
        "def cqT : BT (BT (BT V)) :=",
        G.bt([qs(x) for x in range(n)], lambda s: s, 1),
        "",
        f"def ctT : BT ℤ := {G.bt([W[x][2] for x in range(n)], lambda t: f'({t})', 0)}",
        "",
        "end Col",
        "",
        "/-- The table with generators and words. -/",
        "def tabc : TabC where",
        f"  n := {n}",
        "  dim x := Col.dimT.get x",
        f"  mult x y z := Col.multT.get ((x * {n} + y) * {n} + z)",
        f"  cpl x y z k := Col.cplT.get (((x * {n} + y) * {n} + z) * {mm} + k)",
        f"  six a b c d i j := (((Col.sixA.get a).get ((b * {n} + c) * {n} + d)).get i).get j",
        f"  cpd x y z k := Col.{'cpdT' if D['cpd'] is not None else 'cplT'}.get (((x * {n} + y) * {n} + z) * {mm} + k)",
        f"  ng := {ng}",
        f"  gen k x := Col.genT.get (k * {n} + x)",
        "  nw x := Col.dimT.get x",
        f"  wpar x l := Col.wparT.get (x * {wm} + l)",
        f"  wgen x l := Col.wgenT.get (x * {wm} + l)",
        "  wvec x l q := ((Col.wvecT.get x).get l).get q",
        "  cq x l q := ((Col.cqT.get x).get l).get q",
        "  ct x := Col.ctT.get x",
        "",
    ]
    for x in range(n):
        data.append(f"theorem orth_{x} : tabc.orthX {s6} ⟨{x}, by decide⟩ = true := by decide +kernel")
    data.append("")
    for x in range(n):
        if D["cpd"] is None:
            data.append(f"theorem gen_{x} : tabc.genX {S} ⟨{x}, by decide⟩ = true := by decide +kernel")
            continue
        # an unnormalized table (tools/exact_double.py): one declaration per generator and irrep y
        # (LeanFS/TabColGen.lean), since one genX of I (irrep H) needs about 12 GB in the kernel
        pieces = []
        for k in range(ng):
            for y in range(n):
                data.append(f"theorem gen_{x}_{k}_{y} : tabc.genKY {S} ⟨{x}, by decide⟩ ⟨{k}, by decide⟩ "
                            f"⟨{y}, by decide⟩ = true := by decide +kernel")
                pieces.append(f"gen_{x}_{k}_{y}")
        data += [f"theorem gen_{x} : tabc.genX {S} ⟨{x}, by decide⟩ = true :=",
                 "  TabC.genX_of_pieces fun k y => by",
                 "    obtain ⟨k, hk⟩ := k",
                 "    obtain ⟨y, hy⟩ := y",
                 f"    change k < {ng} at hk",
                 f"    change y < {n} at hy",
                 "    interval_cases k <;> interval_cases y"]
        line = "    exacts ["
        for i, p in enumerate(pieces):
            piece = p + (", " if i < len(pieces) - 1 else "]")
            if len(line) + len(piece) > 118:
                data.append(line.rstrip())
                line = "      "
            line += piece
        data.append(line)
    data.append("")
    for x in range(n):
        data.append(f"theorem cyc_{x} : tabc.cycX ⟨{x}, by decide⟩ = true := by decide +kernel")
    data += ["", f"end {ns}"]
    files[f"Tab{name}ColData.lean"] = data
    Sg, S = S, s6
    triples = [(a, b, c) for a in range(n) for b in range(n) for c in range(n)]
    # the units of the kernel checks: a triple, or (a triple above MAXWORK) one block (a b c d)
    units = []
    for t in triples:
        if workc[t] > MAXWORK:
            units += [(t + (d,), workd[t + (d,)]) for d in range(n)]
        else:
            units.append((t, workc[t]))
    parts, cur, wk = [], [], 0
    for u, w in units:
        if cur and wk + w > MAXWORK:
            parts.append(cur)
            cur, wk = [], 0
        cur.append(u)
        wk += w
    parts.append(cur)
    split = [t for t in triples if workc[t] > MAXWORK]
    prev = f"Tab{name}ColData"
    for k, part in enumerate(parts):
        f6 = [
            f"import LeanFS.{prev}",
            "",
            "/-!",
            f"# The table `{D['src']}`: the first columns recouple, `{'_'.join(map(str, part[0]))}` to "
            f"`{'_'.join(map(str, part[-1]))}` (stage B4, generated)",
            "",
            head + " `col_<a>_<b>_<c>`: the blocks `(a b c d)` recouple the first columns of the",
            f"conjugate trees (`TabCol.TabC.colABC`). (It imports `{prev}` only so that the modules are built one at a",
            "time.)",
            "-/",
            "",
            f"namespace {ns}",
            "",
            "open TabCertQ TabPent TabCol",
            "",
        ]
        for u in part:
            args = " ".join(f"⟨{v}, by decide⟩" for v in u)
            what = "colABC" if len(u) == 3 else "colD"
            f6.append(f"theorem col_{'_'.join(map(str, u))} : tabc.{what} {S} {args} = true := by decide +kernel")
        f6 += ["", f"end {ns}"]
        files[f"Tab{name}Col{k}.lean"] = f6
        prev = f"Tab{name}Col{k}"

    def cases(stmt, nm, idx, names):
        out = [f"theorem {nm} {stmt} := by"]
        for v in idx:
            out.append(f"  obtain ⟨{v}, h{v}⟩ := {v}")
        for v in idx:
            out.append(f"  change {v} < {n} at h{v}")
        out.append("  " + " <;> ".join(f"interval_cases {v}" for v in idx))
        line = "  exacts ["
        for i, s in enumerate(names):
            piece = s + (", " if i < len(names) - 1 else "]")
            if len(line) + len(piece) > 118:
                out.append(line.rstrip())
                line = "    "
            line += piece
        out.append(line)
        return out
    fin = [
        f"import LeanFS.{prev}",
        "",
        "/-!",
        f"# The recouplings and the pentagon of the table `{D['src']}` (stage B4, first columns, generated)",
        "",
        head + " From `orth_<x>`, `gen_<x>`, `cyc_<x>` and the `col_<a>_<b>_<c>`,",
        "`TabCol.TabC.isSix` gives the recouplings of all blocks and `TabCol.TabC.pentagon` the pentagon equation.",
        "-/",
        "",
        f"namespace {ns}",
        "",
        "open TabCertQ TabPent TabCol",
        "",
    ]
    fin += cases(f"(x : tabc.L) : tabc.orthX {S} x = true", "orth_ok", ["x"], [f"orth_{x}" for x in range(n)])
    fin.append("")
    fin += cases(f"(x : tabc.L) : tabc.genX {Sg} x = true", "gen_ok", ["x"], [f"gen_{x}" for x in range(n)])
    fin.append("")
    fin += cases("(x : tabc.L) : tabc.cycX x = true", "cyc_ok", ["x"], [f"cyc_{x}" for x in range(n)])
    fin.append("")
    for a, b, c in split:
        fin += [f"theorem col_{a}_{b}_{c} : tabc.colABC {S} ⟨{a}, by decide⟩ ⟨{b}, by decide⟩ ⟨{c}, by decide⟩ = "
                "true :="]
        body = cases("X", "X", ["d"], [f"col_{a}_{b}_{c}_{d}" for d in range(n)])[1:]
        fin += ["  allF_of_forall fun d => by"] + ["  " + ln for ln in body]
        fin.append("")
    fin += cases(f"(a b c : tabc.L) : tabc.colABC {S} a b c = true", "col_ok", ["a", "b", "c"],
                 [f"col_{a}_{b}_{c}" for a, b, c in triples])
    fin += [
        "",
        "theorem col_dim (x : tabc.L) : 0 < tabc.dim x :=",
        f"  (by decide : ∀ x < {n}, 0 < tabc.dim x) x.val x.isLt",
        "",
        f"/-- **The blocks of the table `{D['src']}` recouple** (all columns, from the first). -/",
        f"theorem isSix : PentMat.IsSix tabc.B (({S} : ℤ) : Zq) tabc.G :=",
        "  TabC.isSix (by decide) col_dim gen_ok cyc_ok col_ok",
        "",
        f"/-- **The pentagon equation of the table `{D['src']}`**, for all labels. -/",
        f"theorem pentagon : tabc.Pent {S} :=",
        "  TabC.pentagon (by decide) (by decide) col_dim orth_ok gen_ok cyc_ok col_ok",
        "",
        f"end {ns}",
    ]
    files[f"Tab{name}Col.lean"] = fin
    written = []
    for fn, lines in files.items():
        txt = "\n".join(lines) + "\n"
        with open(os.path.join(outdir, fn), "w", encoding="utf-8", newline="\n") as fh:
            fh.write(txt)
        written.append((fn, txt.count("\n")))
    return written


# ---------------------------------------------------------------- the checks by one residue (LeanFS/TabMod*.lean)
HBITS = 256          # both sides of every identity have size below 2^HBITS (checked in the kernel)


def mr(n,k=24):
    d,s=n-1,0
    while d%2==0: d//=2; s+=1
    for _ in range(k):
        a=random.randrange(2,n-1); x=pow(a,d,n)
        if x in(1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
def residue(hbits):
    """(M, [r2, r3, r5, ri]): the least prime M = 1 mod 120 above 2^(16 hbits), with roots."""
    random.seed(1)
    k=(1<<(16*hbits))//120+1
    while any((120*k+1)%q==0 for q in (7,11,13,17,19,23,29,31,37,41,43)) or not mr(120*k+1,1) or not mr(120*k+1): k+=1
    p=120*k+1
    def sq(a):
        a%=p; q,s=p-1,0
        while q%2==0: q//=2; s+=1
        z=2
        while pow(z,(p-1)//2,p)!=p-1: z+=1
        m,c,t,r=s,pow(z,q,p),pow(a,q,p),pow(a,(q+1)//2,p)
        while t!=1:
            i,u=0,t
            while u!=1: u=u*u%p; i+=1
            b=pow(c,1<<(m-i-1),p); m,c=i,b*b%p; t=t*c%p; r=r*b%p
        return min(r,p-r)
    R=[sq(a) for a in (2,3,5,-1)]
    assert all(r*r%p==a%p for r,a in zip(R,(2,3,5,-1)))
    return p,R


def to_mod(written, name, outdir):
    """Rewrite the kernel checks of the modules of a dense table (I*) as checks of residues modulo one large prime M
    (LeanFS/TabMod.lean, TabModW.lean): `okP` and the constants go to the data module, each `by decide +kernel` on products of entries becomes the `...W` check with its soundness lemma."""
    import re
    M, R = residue(HBITS)
    for fn, _ in written:
        p = os.path.join(outdir, fn)
        txt = open(p, encoding="utf-8").read()
        if fn == f"Tab{name}Data.lean":
            txt = "import LeanFS.TabModW\n" + txt
            end = f"end TabCertQ.{name}"
            G.need(txt.count(end) == 1, "data module end")
            txt = txt.replace(end, "\n".join([
                "/-- A prime modulo which `2, 3, 5, -1` are squares, and the roots (`TabMod.Res`). -/",
                f"def P : TabMod.Res := ⟨{M},", "  " + ",\n  ".join(map(str, R)) + "⟩", "",
                "/-- The bound on the sizes. -/", f"def H : ℕ := {2 ** HBITS - 1}", "",
                "theorem okP : TabMod.okH P H = true := by decide +kernel", "", end]))
        dk = r"= true := by decide \+kernel"
        txt = re.sub(r"allFrom \(repGenRow (\d+) (.*?)\) (\d+) (\d+) " + dk,
                     r"allFrom (repGenRow \1 \2) \3 \4 = true :=\n  TabMod.rowsW okP \1 (by decide +kernel)", txt)
        txt = re.sub(r"chiRow (\d+) chi (⟨\d+, by decide⟩) " + dk,
                     r"chiRow \1 chi \2 = true := TabMod.chiW okP \1 (by decide +kernel)", txt)
        if "ColSix" in fn or fn.endswith("ColData.lean"):
            a = "open TabCertQ TabPent TabCol" + chr(10)
            G.need(txt.count(a) == 1, "open line")
            txt = txt.replace(a, a + chr(10) + "set_option maxRecDepth 100000" + chr(10))
            # the kernel needs no compiled code of the tables (and the compiler runs out of time on them)
            txt = re.sub(r"(?m)^def (six\w+|d\d\w+|\w+T|tabc) ", r"noncomputable def \1 ", txt)
        if "theorem cg_" in txt:
            head, *blocks = re.split(r"(?m)^(?=theorem cg_)", txt)
            txt = head + "".join(map(int_theorems, blocks))
        txt = re.sub(r"tabc\.genKY (\d+) (.*?) " + dk,
                     r"tabc.genKY \1 \2 = true :=\n  TabMod.genW okP \1 (by decide +kernel)", txt)
        txt = re.sub(r"tabc\.colD (\d+) (.*?) " + dk,
                     r"tabc.colD \1 \2 = true :=\n  TabMod.colW okP \1 (by decide +kernel)", txt)
        txt = re.sub(r"tabc\.colABC (\d+) (.*?) " + dk,
                     r"tabc.colABC \1 \2 = true :=\n  TabMod.colABCW okP \1 (by decide +kernel)", txt)

        def orth(g):
            x, s = int(g.group(1)), g.group(2)
            n = len(re.findall(r"^theorem orth_\d+ : tabc\.orthX", txt0, re.M))
            return "\n".join(
                [f"theorem orth_{x}_{y} : TabMod.orthXYW P H tabc {s} ⟨{x}, by decide⟩ ⟨{y}, by decide⟩ = true := by "
                 "decide +kernel" for y in range(n)]
                + [f"theorem orth_{x} : tabc.orthX {s} ⟨{x}, by decide⟩ = true :=",
                   f"  TabMod.orthW okP {s} fun y => by", "    obtain ⟨y, hy⟩ := y", f"    change y < {n} at hy",
                   "    interval_cases y", "    exacts [" + ", ".join(f"orth_{x}_{y}" for y in range(n)) + "]"])
        txt0 = txt
        txt = re.sub(r"theorem orth_(\d+) : tabc\.orthX (\d+) ⟨\d+, by decide⟩ " + dk, orth, txt)
        cts = re.search(r"def ctT : BT ℤ := (.*?)\n\n", txt, re.S)
        if cts:
            ct = [int(v) for v in re.findall(r"BT\.lf \(+(-?\d+)", cts.group(1))]
            order = bt_order(len(ct))
            val = {i: c for i, c in zip(order, ct)}
            G.need(len(ct) == len(val), "ct")
            txt = re.sub(r"tabc\.cycX ⟨(\d+), by decide⟩ " + dk, lambda g:
                         f"tabc.cycX ⟨{g.group(1)}, by decide⟩ = true :=\n  TabMod.cycW okP ({val[int(g.group(1))]}) "
                         "(by decide +kernel)", txt)
        with open(p, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(txt)
    return [(fn, open(os.path.join(outdir, fn), encoding="utf-8").read().count("\n")) for fn, _ in written]


def int_theorems(block):
    """Take the kernel checks out of one `cg_` theorem, one theorem `int_<x>_<y>_<z>_<r>` per coupling."""
    import re
    eqs = re.findall(r"kr \(Mof \((r\d+) g\)\) \(Mof \((r\d+) g\)\) \* Mof (c\S+) = \((\d+) : ℤ\) • "
                     r"\(Mof c\S+ \* Mof \((r\d+) g\)\)", block)
    parts = re.split(r"\s+\(by decide \+kernel\)", block)
    G.need(eqs and len(parts) == len(eqs) + 1, "couplings of a cg theorem")
    out, pre = parts[0], []
    for (rx, ry, c, s, rz), p in zip(eqs, parts[1:]):
        pre.append(f"theorem int_{c[1:]} : allF 2 (fun j => TabMod.intRowW P H {s} {rx} {ry} {rz} {c} (gS j)) = true "
                   ":= by\n  decide +kernel\n")
        out += f"\n      (TabMod.intGenW okP {s} int_{c[1:]})" + p
    return "".join(pre) + out


def split_cg_before(written, name, outdir):
    """`split_cg`, and the next module imports the last of the new ones."""
    written = split_cg(written, name, outdir)
    last = max((f for f, _ in written if f.startswith(f"Tab{name}Cg")), key=lambda f: int(f[len(name) + 5:-5]))
    p = os.path.join(outdir, f"Tab{name}ColSix0.lean")
    txt = open(p, encoding="utf-8").read()
    a = f"import LeanFS.Tab{name}Rep\n"
    G.need(txt.count(a) == 1, "import of the blocks")
    with open(p, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(txt.replace(a, f"import LeanFS.{last[:-5]}\n"))
    return written


def bt_order(n):
    """The indices of the leaves of G.bt, from left to right (lookup by binary digits)."""
    import re
    return [int(v) for v in re.findall(r"\d+", G.bt(list(range(n)), lambda v: f"<{v}>", 0))]


def emit_exact(path, name, outdir, after=None):
    """A table of tools/exact_double.py: the Data and Rep modules (gen_lean_tabq.emit, couplings unnormalized),
    then the modules of emit_col. Returns the files written and the exact data."""
    import exact_double as XD
    X = XD.exact(path)
    X["src"] = os.path.basename(path)
    Pd = prepare_exact(X)
    Sr = Pd["S"]
    Dl = dict(labels=X["labels"], dim=X["dim"], n=X["n"], mul=X["mul"], rep=X["rep"], six=[], src=X["src"],
              cg={k: [[[v.scale(Fr(1, Sr)) for v in row] for row in Cm] for Cm in Cs] for k, Cs in Pd["C"].items()})
    G.need(G.scale_of(Dl) == Sr, "scale")
    written = G.emit(Dl, name, outdir, after, iso=False)
    return written + emit_col(Pd, name, outdir), X, Pd


def emit_exact_product(path, name, base_name, outdir, after=None, work=False):
    """A product G x C_i ("parity_product_of") whose base G is a table of tools/exact_double.py (as I_h of I): the
    irreps are the exact ones of G times the parity, equal to the table, the couplings are the unnormalized
    couplings c0 of G (the same scale as the data module Tab<base_name>Data); that the irreps are unitary
    homomorphisms with orthonormal characters and the couplings intertwine them is checked by the kernel; the Data and Rep modules of gen_lean_tabq.emit (iso=False) define them as the couplings
    `TabCertQ.<base_name>.c...`. No 6-Gamma modules: the recouplings and the pentagon are those of G."""
    import exact_double as XD
    import lftab as L
    t = L.load(path)
    par = t["group"].get("parity_product_of")
    G.need(par, f"{path} is not a parity product")
    bpath = os.path.join(os.path.dirname(path), par + ".json")
    X = XD.exact(bpath)
    X["src"] = par + ".json"
    Pd = prepare_exact(X)
    Sr = Pd["S"]
    irr = t["irreps"]
    labels = [r["label"] for r in irr]
    ix = {s: i for i, s in enumerate(labels)}
    dim = [r["dim"] for r in irr]
    n = t["group"]["order"]
    mul = t["_mul"]
    # the element g is (g mod n0, the inversion if g >= n0), and the irrep x_g, x_u is x0 times 1 or the sign
    n0, mul0, bl0 = X["n"], X["mul"], X["labels"]
    G.need(n == 2 * n0 and all(mul[g][h] == mul0[g % n0][h % n0] + n0 * ((g >= n0) != (h >= n0))
                               for g in range(n) for h in range(n)), "the group is the product with C_i")
    par0 = {L.parity_label(s, p): (b, p) for b, s in enumerate(bl0) for p in "gu"}
    G.need(sorted(par0) == sorted(labels), "the irreps are those of the product")
    rep = []
    for x in range(len(irr)):
        b, p = par0[labels[x]]
        rep.append([[[(-v if p == "u" and g >= n0 else v) for v in row] for row in X["rep"][b][g % n0]]
                    for g in range(n)])
        for g in range(n):
            G.need(G.close(rep[x][g], irr[x]["matrices"][g]), f"irrep {labels[x]} g{g}: not that of the base")
    G.need(sum(d * d for d in dim) == n, "sum of dim^2")
    bl = X["labels"]
    mulp = {("g", "g"): "g", ("g", "u"): "u", ("u", "g"): "u", ("u", "u"): "g"}
    cg, cgref = {}, {}
    for (bx, by, bz), Cs in Pd["C"].items():
        for p in "gu":
            for q in "gu":
                lab = (L.parity_label(bl[bx], p), L.parity_label(bl[by], q), L.parity_label(bl[bz], mulp[(p, q)]))
                if not all(v in ix for v in lab):
                    continue
                x, y, z = (ix[v] for v in lab)
                Bs = [[[v.scale(Fr(1, Sr)) for v in row] for row in Cm] for Cm in Cs]
                cg[(x, y, z)] = Bs
                cgref[(x, y, z)] = (bl[bx], bl[by], bl[bz])
    D = dict(labels=labels, dim=dim, n=n, mul=mul, rep=rep, cg=cg, six=[], src=os.path.basename(path), S=Sr,
             cgref=cgref, base=dict(name=base_name, src=par + ".json", ix={s: i for i, s in enumerate(bl)}))
    G.need(Sr % G.scale_of(D) == 0, "scale")
    return split_cg(G.emit(D, name, outdir, after, iso=False), name, outdir, dim if work else None)


CGFILE = 52          # couplings x (x) y -> z per file of split_cg


CGWORK = 90000       # with `dim`: the work of one file, about 5 min and 6 GB (I_h*: 13 min and 9 GB without it)


def cg_work(block, dim):
    """The products of the checks of one theorem `cg_<x>_<y>_<z>`, (dx dy)^2 dz for every coupling."""
    import re
    x, y, z = map(int, re.match(r"theorem cg_(\d+)_(\d+)_(\d+)", block[0]).groups())
    return "\n".join(block).count("by decide +kernel") * (dim[x] * dim[y]) ** 2 * dim[z]


def split_cg(written, name, outdir, dim=None):
    """Move the theorems `cg_<x>_<y>_<z>` of Tab<Name>Rep.lean into the modules Tab<Name>Cg<k>.lean, CGFILE each: in
    one file the memory of the kernel checks adds up (I_h: 260 couplings, 30 min, 10 GB). With the dimensions `dim` a
    file also ends when its work reaches CGWORK."""
    rep = os.path.join(outdir, f"Tab{name}Rep.lean")
    lines = open(rep, encoding="utf-8").read().split("\n")
    i0 = next(i for i, ln in enumerate(lines) if ln.startswith("theorem cg_"))
    i1 = next(i for i, ln in enumerate(lines) if ln.startswith("end TabCertQ."))
    starts = [i for i in range(i0, i1) if lines[i].startswith("theorem cg_")] + [i1]
    blocks = [lines[a:b] for a, b in zip(starts, starts[1:])]
    while blocks[-1] and not blocks[-1][-1]:
        blocks[-1].pop()
    ns = f"TabCertQ.{name}"
    out = {f"Tab{name}Rep.lean": lines[:i0] + lines[i1:]}
    prev = f"Tab{name}Rep"
    parts, work = [[]], 0
    for b in blocks:
        w = cg_work(b, dim) if dim else 0
        if len(parts[-1]) == CGFILE or (parts[-1] and dim and work + w > CGWORK):
            parts.append([])
            work = 0
        parts[-1].append(b)
        work += w
    for k, part in enumerate(parts):
        mod = f"Tab{name}Cg{k}"
        body = [ln for b in part for ln in b]
        out[mod + ".lean"] = [f"import LeanFS.{prev}", "", "/-!",
                              f"# The couplings of `{name}` intertwine, part {k} (generated)", "",
                              "Generated by `tools/gen_lean_col.py`; do not edit. See `Tab" + name + "Rep`; the theorems",
                              "`cg_<x>_<y>_<z>` are split into files to keep the memory of one module small.", "-/", "",
                              f"namespace {ns}", "", "open TabCertQ", "", "set_option maxRecDepth 100000", ""] + body + [
                                  "", f"end {ns}"]
        prev = mod
    res = [w for w in written if w[0] != f"Tab{name}Rep.lean"]
    for fn, ls in out.items():
        txt = "\n".join(ls).rstrip("\n") + "\n"
        with open(os.path.join(outdir, fn), "w", encoding="utf-8", newline="\n") as fh:
            fh.write(txt)
        res.append((fn, txt.count("\n")))
    return res


ROWFILE = 80         # kernel checks of rows of the irreps per file of split_rows


def split_rows(written, name, outdir):
    """Move the theorems `words`, `id_<x>`, `rep_<x>...` of Tab<Name>Rep.lean into the modules Tab<Name>Rows<k>.lean,
    about ROWFILE kernel checks each (I_h*: 406 checks, too much memory for one file)."""
    import re
    rep = os.path.join(outdir, f"Tab{name}Rep.lean")
    txt = open(rep, encoding="utf-8").read()
    i0 = txt.index("/-- The words of the elements")
    i1 = min(m.start() for m in re.finditer(r"(?m)^(/--|theorem|def) ", txt)
             if m.start() > i0 and not re.match(r"(/-- The words of the el|theorem (words|id_\d+|rep_\d+\w*) )", txt[m.start():]))
    items = re.split(r"(?m)^(?=theorem (?:id_|rep_))", txt[i0:i1])
    ns = f"TabCertQ.{name}"
    out, cur, k, cnt, prev = [], [], 0, 0, f"Tab{name}Data"

    def flush():
        nonlocal cur, cnt, k, prev
        mod = f"Tab{name}Rows{k}"
        body = "".join(cur).rstrip("\n")
        s = "\n".join([f"import LeanFS.{prev}", "", "/-!", f"# The irreps of `{name}` are unitary homomorphisms, part {k} "
                       "(generated)", "", "Generated by `tools/gen_lean_col.py`; do not edit. See `Tab" + name + "Rep`; the",
                       "theorems are split into files to keep the memory of one module small.", "-/", "", f"namespace {ns}",
                       "", "open TabCertQ", "", "set_option maxRecDepth 100000", "", body, "", f"end {ns}", ""])
        with open(os.path.join(outdir, mod + ".lean"), "w", encoding="utf-8", newline="\n") as fh:
            fh.write(s)
        out.append((mod + ".lean", s.count("\n")))
        prev, cur, cnt, k = mod, [], 0, k + 1
    for it in items:
        c = it.count("decide +kernel")
        if cur and cnt + c > ROWFILE:
            flush()
        cur.append(it)
        cnt += c
    flush()
    txt = txt[:i0] + txt[i1:]
    a = f"import LeanFS.Tab{name}Data\n"
    G.need(txt.count(a) == 1, "import of the data")
    txt = txt.replace(a, f"import LeanFS.{prev}\n")
    with open(rep, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(txt)
    return [w for w in written if w[0] != f"Tab{name}Rep.lean"] + out + [(f"Tab{name}Rep.lean", txt.count("\n"))]


def emit_mod(path, name, outdir, after=None):
    """`emit_exact` with the checks by residues (--mod), the couplings in files of their own."""
    written, X, Pd = emit_exact(path, name, outdir, after)
    return to_mod(split_cg_before(written, name, outdir), name, outdir), X, Pd


def big_data(written, name, outdir):
    """The data module of a product of order 240: no compiled code (the kernel needs none, and the compiler runs out
    of time on the tables), and more heartbeats to elaborate the 6 x 6 irreps."""
    import re
    p = os.path.join(outdir, f"Tab{name}Data.lean")
    txt = open(p, encoding="utf-8").read()
    a = "set_option maxRecDepth 100000" + chr(10)
    G.need(txt.count(a) == 1, "options of the data")
    txt = txt.replace(a, a + "set_option maxHeartbeats 4000000" + chr(10))
    txt = re.sub(r"(?m)^def (?!P |H )", "noncomputable def ", txt)
    with open(p, "w", encoding="utf-8", newline=chr(10)) as fh:
        fh.write(txt)
    return [(f, txt.count(chr(10)) if f == f"Tab{name}Data.lean" else k) for f, k in written]


WORDROWS = 30        # rows of the check of the words in one declaration (LeanFS/TabWords.lean)


def edit(written, outdir, fn, f):
    """Rewrite one file with f, and its number of lines."""
    p = os.path.join(outdir, fn)
    with open(p, encoding="utf-8") as fh:
        txt = f(fh.read())
    with open(p, "w", encoding="utf-8", newline=chr(10)) as fh:
        fh.write(txt)
    return [(g, txt.count(chr(10)) if g == fn else k) for g, k in written]


def split_words(written, name, outdir):
    """The check of the words of the elements in ranges of rows: in one declaration 20 GB for 240 elements."""
    import re

    def f(txt):
        n = int(re.search(r"repGenRow \d+ mul gS r0\) (\d+) 0 = true", txt).group(1))
        a = "theorem words : wordCheck mul gE gS gPred gIdx gRk = true := by decide +kernel" + chr(10)
        G.need(txt.count(a) == 1 and n % WORDROWS == 0, "the theorem words")
        st = list(range(0, n, WORDROWS))
        th = [f"theorem words_{i} : allFrom (wordRow mul gE gS gPred gIdx gRk) {WORDROWS} {i} = true := by decide +kernel"
              for i in st]
        e = f"words_{st[-1]}"
        for i in reversed(st[:-1]):
            e = f"(allFrom_append (a := {WORDROWS}) (b := {n - i - WORDROWS}) (i := {i}) words_{i}{chr(10)}    {e})"
        th += ["theorem words : wordCheck mul gE gS gPred gIdx gRk = true :=", f"  words_of_rows {e}", ""]
        d = "/-- The words of the elements in the generators `gS`. -/" + chr(10)
        G.need(txt.count(d + a) == 1, "the docstring of words")
        txt = txt.replace(d + a, chr(10).join(th[:-3] + [d + th[-3]] + th[-2:]))
        return "import LeanFS.TabWords" + chr(10) + txt
    return edit(written, outdir, f"Tab{name}Rows0.lean", f)


CHIFILE = 9          # rows of the orthogonality of the characters per file


def split_chi(written, name, outdir):
    """Move the theorems `chi_row_<x>` of Tab<Name>Rep.lean into the modules Tab<Name>Chi<k>.lean, CHIFILE each."""
    import re
    rows = []

    def f(txt):
        imp = re.findall(rf"(?m)^import LeanFS\.(Tab{name}Rows\d+)$", txt)
        rows.extend(re.findall(r"(?m)^theorem chi_row_.*\n", txt))
        G.need(len(imp) == 1 and rows, "the rows of the characters")
        prev = imp[0]
        for k in range(0, len(rows), CHIFILE):
            mod = f"Tab{name}Chi{k // CHIFILE}"
            s = chr(10).join([f"import LeanFS.TabChiRow", f"import LeanFS.{prev}", "", "/-!",
                              f"# The characters of `{name}` are orthogonal, part {k // CHIFILE} (generated)", "",
                              "Generated by `tools/gen_lean_col.py`; do not edit. See `Tab" + name + "Rep`; the theorems are split",
                              "into files to keep the memory of one module small.", "-/", "", f"namespace TabCertQ.{name}", "",
                              "open TabCertQ", "", "set_option maxRecDepth 100000", "",
                              "".join(rows[k:k + CHIFILE]), f"end TabCertQ.{name}", ""])
            with open(os.path.join(outdir, mod + ".lean"), "w", encoding="utf-8", newline=chr(10)) as fh:
                fh.write(s)
            new.append((mod + ".lean", s.count(chr(10))))
            prev = mod
        for r in rows:
            txt = txt.replace(r, "")
        return txt.replace(f"import LeanFS.{imp[0]}" + chr(10), f"import LeanFS.{prev}" + chr(10))
    new = []
    written = edit(written, outdir, f"Tab{name}Rep.lean", f)
    return [w for w in written if w[0] != f"Tab{name}Rep.lean"] + new + [w for w in written if w[0] == f"Tab{name}Rep.lean"]


def emit_mod_product(path, name, base_name, outdir, after=None):
    """`emit_exact_product` with the checks by residues (--mod), the irreps and the characters in files of their own."""
    written = to_mod(emit_exact_product(path, name, base_name, outdir, after, work=True), name, outdir)
    return split_chi(split_words(split_rows(big_data(written, name, outdir), name, outdir), name, outdir), name, outdir)


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    path, name = args[0], args[1]
    outdir = args[2] if len(args) > 2 else os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "LeanFS")
    after = next((a[len("--after="):] for a in sys.argv[1:] if a.startswith("--after=")), None)
    parof = next((a[len("--parity-of="):] for a in sys.argv[1:] if a.startswith("--parity-of=")), None)
    try:
        if "--exact" in sys.argv and parof:
            f = emit_mod_product if "--mod" in sys.argv else emit_exact_product
            written = f(path, name, parof, outdir, after)
        elif "--exact" in sys.argv:
            f = emit_mod if "--mod" in sys.argv else emit_exact
            written = f(path, name, outdir, after)[0]
        else:
            D = G.build(path, pentagon_check=False)
            D["src"] = os.path.basename(path)
            written = emit_col(prepare_norm(D), name, outdir, after)
    except G.Fail as e:
        print("FAIL", e)
        sys.exit(1)
    for fn, k in written:
        print(f"wrote {fn} ({k} lines)")


if __name__ == "__main__":
    main()
