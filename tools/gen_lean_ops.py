#!/usr/bin/env python3
"""Lean kernel certificates of the tables of operators inside a shell, tables/lf/shellops_*.json (hexpr R19 (b)).

    python tools/gen_lean_ops.py Cinfv Pi [outdir]

Standard library only, deterministic. Needs the certificate of the creation matrices of the same shell,
LeanFS/TabSh<Group><Irrep>.lean (tools/gen_lean_shell.py), and the couplings of the group module. Writes
LeanFS/TabOps<Group><Irrep>.lean with the data of LeanFS/TabOps.lean:

  * every operator of the table as a tree `Op` (a+, a~, coupled products), each product with a number `id`;
  * `Mx id q t n c` : the rows of the matrices of every product, exactly, times its scale: the sums of the products
    of the rows of its factors, with the couplings B of the group (times sB) and the Clebsch-Gordan coefficients of
    the spins (times D, the table `cgT`, checked against Racah's formula `Su2Coupling.cgSq` in the kernel);
  * `Rv o n' j' n j` : the reduced elements of the table, times sR;
  * `chk_<o>`, `we_<o>` : the checks of `TabOps.Ctx.chk` and `TabOps.Ctx.weOK`, by `decide +kernel`;
  * **`main`** : on every Fock space, the matrix elements of every component of every operator of the table between
    the states of the cfp table have the Wigner-Eckart form with the numbers of the table (`TabOps.Ctx.we`).

Everything is first computed here in exact arithmetic, as the kernel will, and compared with the table.
"""
import json
import math
import os
import re
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import gen_lean_tabq as G  # noqa: E402
import gen_lean_shell as GS  # noqa: E402

G.set_field("Q")
PRIMES = (2, 3, 5)
NBOX = 5          # doubled spins below 5


def fname(x):
    return x.replace("'", "p").replace('"', "pp")


def squarefree(q):
    """q >= 0 rational -> (mask m, rational c) with q = c^2 rad(m)."""
    if q == 0:
        return 0, Fr(0)
    num, den = q.numerator, q.denominator
    x = num * den
    m = 0
    for k, p in enumerate(PRIMES):
        e = 0
        while x % p == 0:
            x //= p
            e += 1
        if e % 2:
            m |= 1 << k
    rest = num * den // math.prod(p for k, p in enumerate(PRIMES) if m >> k & 1)
    r = math.isqrt(rest)
    G.need(r * r == rest, f"radicand outside the field: {q}")
    return m, Fr(r, den)


def rad(m):
    return math.prod(p for k, p in enumerate(PRIMES) if m >> k & 1)


def racah_sum(n1, n2, p, a, b):
    """Su2Coupling.racahSum, with the truncated subtraction of Lean's naturals."""
    f = math.factorial
    s = Fr(0)
    for z in range(p + 1):
        if z <= a and z + b <= n2 and p + a <= n1 + z and p <= b + z:
            s += Fr((-1) ** z, f(z) * f(p - z) * f(a - z) * f(n2 - b - z) * f(n1 + z - p - a) * f(b + z - p))
    return s


def racah_rad(n1, n2, p, a, b, q):
    f = math.factorial
    sub = lambda x, y: max(x - y, 0)  # noqa: E731
    return Fr((n1 + n2 - 2 * p + 1) * f(sub(n1, p)) * f(sub(n2, p)) * f(p) * f(sub(n1 + n2 - 2 * p, q)) * f(q)
              * f(a) * f(sub(n1, a)) * f(b) * f(sub(n2, b)), f(n1 + n2 - p + 1))


def cg_sq(n1, n2, p, a, b, q):
    if a + b != p + q:
        return Fr(0)
    s = racah_sum(n1, n2, p, a, b)
    return s * abs(s) * racah_rad(n1, n2, p, a, b, q)


def in_box(n1, n2, p, a, b, q):
    """TabOps.inBox."""
    return (n1 < NBOX and n2 < NBOX and p <= min(n1, n2) and a <= n1 and b <= n2 and q <= n1 + n2 - 2 * p
            and n1 + n2 - 2 * p < NBOX and n1 + n2 + 2 < 2 * NBOX)


def cg_table():
    """The Clebsch-Gordan coefficients of the box as (m, c) with c sqrt(rad m) = D cg, and D."""
    vals = {}
    for n1 in range(NBOX):
        for n2 in range(NBOX):
            for p in range(NBOX):
                for a in range(NBOX):
                    for b in range(NBOX):
                        q = a + b - p
                        if q >= 0 and in_box(n1, n2, p, a, b, q):
                            vals[(n1, n2, p, a, b)] = cg_sq(n1, n2, p, a, b, q)
    D = 1
    for v in vals.values():
        m, c = squarefree(abs(v))
        D = D * c.denominator // math.gcd(D, c.denominator)
    tab = {}
    for k, v in vals.items():
        m, c = squarefree(abs(v) * D * D)
        G.need(c.denominator == 1, "scale")
        c = int(c) * (1 if v >= 0 else -1)
        if c:
            tab[k] = (m, c)
    return D, tab


def cg_val(D, tab, n1, n2, p, a, b, q):
    """cgV of TabOps: D times the coefficient, as an element of the field."""
    if a + b != p + q:
        return G.ZERO
    m, c = tab.get((n1, n2, p, a, b), (0, 0))
    return G.Q({m: Fr(c)}) if c else G.ZERO


class Node:
    def __init__(self, kind, x=None, y=None, kap=None, k=None):
        self.kind, self.x, self.y, self.kap, self.k = kind, x, y, kap, k
        self.id = None

    def key(self):
        if self.kind != "cp":
            return self.kind
        return ("cp", self.x.key(), self.y.key(), self.kap, self.k)


def build(group, irrep):
    lf = os.environ.get("LEANFS_LF_DIR", os.path.join(ROOT, "tables", "lf"))   # tools/gen_lsp.py: its inputs
    D = GS.build(os.path.join(lf, f"shell_{group}_{fname(irrep)}.json"))
    T = json.load(open(os.path.join(lf, f"shellops_{group}_{fname(irrep)}.json"), encoding="utf-8"))
    name, base = GS.lean_name(D["src"])
    gmod, sB, gtxt = GS.group_module(base)
    labels, dimL, d, top, lab, A = D["labels"], D["dim"], D["d"], D["top"], D["lab"], D["A"]
    ix = {x: i for i, x in enumerate(labels)}
    dimI = [dimL[x] for x in labels]
    g = ix[D["gam"]]
    G.need(len(D["us"]) == 2 * d and D["spin"], "a shell of spin-orbitals")
    G.need([list(s) for s in D["t"]["states"]["2"]] == [list(s) for s in T["states"]["2"]] and all(
        [list(s) for s in D["t"]["states"][str(n)]] == [list(s) for s in T["states"][str(n)]] for n in range(top + 1)),
        "the states of the two tables")
    S = GS.lcm_scale([v for lev in A for rows in lev for row in rows for _, v in row])
    dims = [len(lab[n]) for n in range(top + 1)]

    def dim(n):
        return dims[n] if n <= top else 0
    cpl = {}
    for c in D["g"]["couplings"]:
        key = (ix[c["x"]], ix[c["y"]], ix[c["z"]])
        if re.search(rf"(?m)^def c{key[0]}_{key[1]}_{key[2]} ", gtxt):
            G.need(len(c["cg"]) == 1, "multiplicity")
            cpl[key] = G.rmat([[GS.num(v) for v in row] for row in c["cg"][0]])
    Dc, cgtab = cg_table()

    def Bc(x, y, z, i, j):
        B = cpl.get((x, y, z))
        if B is None or i >= len(B) or j >= len(B[0]):
            return G.ZERO
        return B[i][j].scale(Fr(sB))
    # the operators of the table as trees
    nodes = {}

    def node(kind, x=None, y=None, kap=None, k=None):
        nd = Node(kind, x, y, kap, k)
        key = nd.key()
        if key not in nodes:
            if kind == "cp":
                nd.id = sum(1 for v in nodes.values() if v.kind == "cp")
            nodes[key] = nd
        return nodes[key]
    Cn, An, In = node("C"), node("A"), node("I")
    ops = []
    for o in T["ops"]:
        kap, k = ix[o["kappa"]], o["2k"]
        if o["op"] == "I":
            op = In
        elif o["op"] == "C":
            op = Cn
        elif o["op"] == "A":
            op = An
        elif o["op"] in ("CA", "CC", "AA"):
            X, Y = {"CA": (Cn, An), "CC": (Cn, Cn), "AA": (An, An)}[o["op"]]
            op = node("cp", X, Y, kap, k)
        elif o["op"] == "CCA":
            (k1, s1), = o["inner"]
            op = node("cp", node("cp", Cn, Cn, ix[k1], s1), An, kap, k)
        elif o["op"] == "CAA":
            (k1, s1), = o["inner"]
            op = node("cp", Cn, node("cp", An, An, ix[k1], s1), kap, k)
        else:
            (k1, s1), (k2, s2) = o["inner"]
            op = node("cp", node("cp", Cn, Cn, ix[k1], s1), node("cp", An, An, ix[k2], s2), kap, k)
        ops.append(op)

    def kapO(o):
        return {"I": 0, "C": g, "A": g}.get(o.kind, o.kap)

    def spn(o):
        return {"I": 0, "C": 1, "A": 1}.get(o.kind, o.k)

    def tgt(o, n):
        if o.kind == "I":
            return n
        if o.kind == "C":
            return n + 1
        if o.kind == "A":
            return max(n - 1, 0)
        return tgt(o.x, tgt(o.y, n))

    def scl(o):
        if o.kind == "I":
            return 1
        if o.kind in ("C", "A"):
            return S
        return sB * Dc * scl(o.x) * scl(o.y)
    for o in nodes.values():
        if o.kind == "cp":
            G.need(spn(o.x) < NBOX and spn(o.y) < NBOX and o.k < NBOX, "spins in the box")
            pk = (spn(o.x) + spn(o.y) - o.k) // 2
            for ta in range(spn(o.x) + 1):
                for tb in range(spn(o.y) + 1):
                    for t in range(o.k + 1):
                        G.need(in_box(spn(o.x), spn(o.y), pk, ta, tb, t), "box of a product")
    Tent = {}

    def tent(n, u, c, p):
        """S <c| a+_u |p>, c of n + 1 electrons."""
        key = (n, u, c)
        if key not in Tent:
            Tent[key] = dict((pp, v.scale(Fr(S))) for pp, v in A[n][u][c]) if n < top else {}
        return Tent[key].get(p, G.ZERO)
    memo = {}

    def rows(o, q, t, n):
        """[row c as dict p -> value] for c < dim(tgt n), times scl(o)."""
        key = (o.key(), q, t, n)
        if key in memo:
            return memo[key]
        nt = tgt(o, n)
        if o.kind == "I":
            out = [{c: G.ONE} for c in range(dim(n))]
        elif o.kind == "C":
            u = q + d * t
            out = [{p: v.scale(Fr(S)) for p, v in A[n][u][c]} if n < top else {} for c in range(dim(nt))]
        elif o.kind == "A":
            if n == 0:
                out = [{} for _ in range(dim(nt))]
            else:
                k = n - 1
                u = q + d if t == 0 else q
                out = []
                for c in range(dim(k)):
                    r = {}
                    for cc in range(dim(n)):
                        v = tent(k, u, cc, c).conj()
                        if t != 0:
                            v = -v
                        if not v.iszero():
                            r[cc] = v
                    out.append(r)
        else:
            out = [{} for _ in range(dim(nt))]
            if n <= top:
                mid = tgt(o.y, n)
                pk = (spn(o.x) + spn(o.y) - o.k) // 2
                kx, ky = kapO(o.x), kapO(o.y)
                for qa in range(dimI[kx]):
                    for qb in range(dimI[ky]):
                        b = Bc(kx, ky, o.kap, qa * dimI[ky] + qb, q)
                        if b.iszero():
                            continue
                        for ta in range(spn(o.x) + 1):
                            for tb in range(spn(o.y) + 1):
                                cgv = cg_val(Dc, cgtab, spn(o.x), spn(o.y), pk, ta, tb, t)
                                if cgv.iszero():
                                    continue
                                f = b * cgv
                                RX, RY = rows(o.x, qa, ta, mid), rows(o.y, qb, tb, n)
                                for c in range(dim(nt)):
                                    for r, vx in RX[c].items():
                                        for p, vy in RY[r].items():
                                            out[c][p] = out[c].get(p, G.ZERO) + f * vx * vy
                out = [{p: v for p, v in r.items() if not v.iszero()} for r in out]
        memo[key] = out
        return out
    # the reduced elements
    vals = {}
    for e in T["elements"]:
        v = G.rec(complex(e["value"]))
        G.need(abs(v.cplx() - e["value"]) < 1e-9, "a value: recognition")
        vals[(e["o"], tuple(e["bra"]), tuple(e["ket"]))] = v
    sR = GS.lcm_scale(list(vals.values()))
    st = {n: [tuple([n] + list(s)) for s in T["states"][str(n)]] for n in range(top + 1)}
    Rv = {}
    for (o, bra, ket), v in vals.items():
        Rv[(o, bra[0], st[bra[0]].index(bra), ket[0], st[ket[0]].index(ket))] = v.scale(Fr(sR))
    # the checks of the Wigner-Eckart form, as the kernel will do them
    nent = 0
    for oi, o in enumerate(ops):
        kap, k = kapO(o), spn(o)
        for q in range(dimI[kap]):
            for t in range(k + 1):
                for n in range(top + 1):
                    R = rows(o, q, t, n)
                    nt = tgt(o, n)
                    for c in range(dim(nt)):
                        for p in range(dim(n)):
                            j0, S0, M0, g0, k0 = lab[n][p]
                            j1, S1, M1, g1, k1 = lab[nt][c]
                            pw = max(k + S0 - S1, 0) // 2
                            dn0, dn1 = max((S0 - M0) // 2, 0), max((S1 - M1) // 2, 0)
                            rv = Rv.get((oi, nt, j1, n, j0), G.ZERO)
                            we = Bc(kap, ix[g0], ix[g1], q * dimI[ix[g0]] + k0, k1) * cg_val(
                                Dc, cgtab, k, S0, pw, t, dn0, dn1) * rv
                            lhs = R[c].get(p, G.ZERO).scale(Fr(sB * Dc * sR))
                            G.need(lhs == we.scale(Fr(scl(o))), f"Wigner-Eckart form: op {oi} {q} {t} {n} {c} {p}")
                            G.need(rv.iszero() or in_box(k, S0, pw, t, dn0, dn1), "box of a reduced element")
                            nent += 1
    used = {(kapO(o.x), kapO(o.y), o.kap) for o in nodes.values() if o.kind == "cp"}
    used |= {(kapO(o), x, z) for o in ops for x in range(len(labels)) for z in range(len(labels))}
    return dict(cpl_used={k for k in used if k in cpl}, name=name, base=base, gmod=gmod, sB=sB, S=S, g=g, d=d, dimI=dimI, top=top, dims=dims, Dc=Dc,
                cgtab=cgtab, nodes=nodes, ops=ops, Tops=T["ops"], rows=rows, kapO=kapO, spn=spn, tgt=tgt, dim=dim,
                Rv=Rv, sR=sR, nent=nent, labels=labels, src=f"shellops_{group}_{fname(irrep)}.json", ix=ix)


def lit(v):
    return G.wlit(v, 1)


def op_term(o):
    if o.kind in ("I", "C", "A"):
        return "." + o.kind
    return f"(.cp {op_term(o.x)} {op_term(o.y)} {o.kap} {o.k} {o.id})"


def emit(R, outdir, after=None):
    name, top, dims = R["name"], R["top"], R["dims"]
    ns = f"TabOps.{name}"
    cps = sorted((o for o in R["nodes"].values() if o.kind == "cp"), key=lambda o: o.id)
    out = ["import LeanFS.TabOps", f"import LeanFS.TabSh{name}"] + ([f"import LeanFS.{after}"] if after else []) + [
           "", "/-!",
           f"# Kernel certificate of the table of operators `{R['src']}` (generated)", "",
           f"Generated by `tools/gen_lean_ops.py` from `tables/lf/{R['src']}`; do not edit. The shell is that of",
           f"`TabSh{name}` (its creation matrices, times `{R['S']}`). {len(R['ops'])} operators, "
           f"{len(cps)} products, {R['nent']} matrix elements.",
           f"`Bc` : the couplings of `{R['gmod']}`, times `{R['sB']}`; `cgT` : the Clebsch–Gordan coefficients of "
           f"doubled spins below `{NBOX}`, times `{R['Dc']}`;",
           f"`Mx` : the rows of the products; `Rv` : the reduced elements of the table, times `{R['sR']}`.", "",
           "* `cg_ok` : the coefficients agree with Racah's formula (`Su2Coupling.cgSq`).",
           "* `chk_<o>` : the rows of every product of the operator `o` are the sums of the products of the rows of its",
           "  factors; `we_<o>` : its matrix elements are the Wigner–Eckart form with the numbers of the table.",
           "* **`main`** : on every Fock space, the matrix elements of every component of every operator of the table",
           "  between the states of the table of cfp are the coupling of the irreps, times the Clebsch–Gordan coefficient",
           "  of the spins, times the reduced element of the table (`TabOps.Ctx.we`).",
           ] + ([f"(It imports `{after}` only so that the certificates are built one after another.)"] if after else []) + [
           "-/", "", f"namespace {ns}", "", "open TabCertQ TabPent TabShell TabOps", "",
           "set_option maxRecDepth 100000", ""]
    out += ["/-- The dimensions of the irreps. -/",
            f"def dimI (x : ℕ) : ℕ := {R['dimI']}.getD x 0", ""]
    out += ["/-- The couplings of the group table. -/", "def Bc (x y z : ℕ) : ℕ → ℕ → V := match x, y, z with"]
    out += [f"  | {x}, {y}, {z} => getW TabCertQ.{R['base']}.c{x}_{y}_{z}" for (x, y, z) in sorted(R["cpl_used"])]
    out += ["  | _, _, _ => fun _ _ => V.z", ""]
    # the Clebsch-Gordan table
    flat = []
    for n1 in range(NBOX):
        for n2 in range(NBOX):
            for p in range(NBOX):
                for a in range(NBOX):
                    for b in range(NBOX):
                        flat.append(R["cgtab"].get((n1, n2, p, a, b), (0, 0)))
    out += [f"/-- The Clebsch–Gordan coefficients, times `{R['Dc']}`: `(m, c)` is `c √(rad m)`, at "
            f"`(((n₁ {NBOX} + n₂) {NBOX} + p) {NBOX} + a) {NBOX} + b`. -/",
            "def cgL : BT (ℕ × ℤ) :=", "  " + G.bt(flat, lambda v: f"({v[0]}, {v[1]})", 0), "",
            "/-- The table of coefficients. -/",
            f"def cgT : CgTab := fun n₁ n₂ p a b => cgL.get ((((n₁ * {NBOX} + n₂) * {NBOX} + p) * {NBOX} + a) * {NBOX} + b)",
            ""]
    # the rows of the products
    for o in cps:
        kap, k = o.kap, o.k
        blocks = []
        for q in range(R["dimI"][kap]):
            tb = []
            for t in range(k + 1):
                nb = []
                for n in range(top + 1):
                    rws = R["rows"](o, q, t, n)
                    nb.append(G.bt(rws, lambda r: "[" + ", ".join(f"({p}, {lit(v)})" for p, v in sorted(r.items())) + "]",
                                   0) if rws else "BT.lf []")
                tb.append(G.bt(nb, lambda s: s, 0))
            blocks.append(G.bt(tb, lambda s: s, 0))
        body = G.bt(blocks, lambda s: s, 0)
        out += [f"/-- The rows of the product {o.id}: `{op_term(o)}`. -/",
                f"def mx{o.id} : BT (BT (BT (BT Row))) :=", "  " + body.replace("BT.lf (BT.nd", "BT.lf (BT.nd"), ""]
    out += ["/-- The rows of the products. -/", "def Mx (id q t n c : ℕ) : Row := match id with"]
    out += [f"  | {o.id} => (((mx{o.id}.get q).get t).get n).get c" for o in cps] + ["  | _ => []", ""]
    # the reduced elements
    byop = {}
    for (oi, n1, j1, n0, j0), v in sorted(R["Rv"].items()):
        byop.setdefault(oi, []).append(f"(({n1}, {j1}, {n0}, {j0}), {lit(v)})")
    rl = [("[" + ", ".join(byop.get(oi, [])) + "]") for oi in range(len(R["ops"]))]
    out += ["/-- A reduced element from a list. -/",
            "def look : List ((ℕ × ℕ × ℕ × ℕ) × V) → ℕ → ℕ → ℕ → ℕ → V",
            "  | [], _, _, _, _ => V.z",
            "  | ((a, b, c, e), v) :: l, n₁, j₁, n₀, j₀ =>",
            "    if a = n₁ ∧ b = j₁ ∧ c = n₀ ∧ e = j₀ then v else look l n₁ j₁ n₀ j₀", "",
            f"/-- The reduced elements of the table, times `{R['sR']}`, by operator. -/",
            "def RvL : BT (List ((ℕ × ℕ × ℕ × ℕ) × V)) :=", G.bt(rl, lambda s: s, 1), "",
            "/-- The reduced elements. -/", "def Rv (o n₁ j₁ n₀ j₀ : ℕ) : V := look (RvL.get o) n₁ j₁ n₀ j₀", ""]
    out += ["/-- The data. -/", "def X : Ctx where", f"  T := TabShell.{name}.T", f"  s := {R['S']}", f"  g := {R['g']}",
            f"  d := {R['d']}", "  unit := 0", "  dimI := dimI", "  Bc := Bc", f"  sB := {R['sB']}", "  cgT := cgT",
            f"  D := {R['Dc']}", f"  N := {NBOX}", "  Mx := Mx", "",
            "/-- The numbers of the table. -/", "def W : Ctx.Wig where", f"  lab := TabShell.{name}.X.lab",
            "  Rv := Rv", f"  sR := {R['sR']}", ""]
    for oi, o in enumerate(R["ops"]):
        d = R["Tops"][oi]
        out.append(f"/-- Operator {oi}: `{d['op']}` {d['inner']} → ({d['kappa']}, {d['2k']}/2). -/")
        out.append(f"def op{oi} : Op := {op_term(o)}")
    nops = len(R["ops"])
    out += ["", "/-- The operators of the table. -/", "def ops : ℕ → Op"]
    out += [f"  | {oi} => op{oi}" for oi in range(nops)] + ["  | _ => .I", ""]
    out += ["theorem cg_ok : cgAll cgT " + str(R["Dc"]) + f" {NBOX} = true := by decide +kernel", ""]
    S = R["S"]
    out += ["theorem good : X.Good where", "  s_ne := by decide", "  sB_ne := by decide", "  D_ne := by decide",
            "  m_eq := rfl", "  dim_g := rfl", "  dim_unit := rfl", "  bndT n hn := by",
            f"    change n < {top + 1} at hn", "    interval_cases n",
            "    exacts [" + ", ".join(f"(Bool.and_eq_true_iff.1 TabShell.{name}.rel_{n}).1" for n in range(top + 1)) + "]",
            f"  cfp := Shell.cfp (s := {S}) (by decide) TabShell.{name}.zero_ok (fun n hn => by",
            f"    change n < {top + 1} at hn", "    interval_cases n",
            "    exacts [" + ", ".join(f"TabShell.{name}.rel_{n}" for n in range(top + 1)) + "])",
            "  cg := cg_ok", "  dim0 := rfl", ""]
    for oi in range(nops):
        if R["ops"][oi].kind == "cp":
            out.append(f"theorem chk_{oi} : X.chk op{oi} = true := by decide +kernel")
        else:
            out.append(f"theorem chk_{oi} : X.chk op{oi} = true := rfl")
        out.append(f"theorem we_{oi} : X.weOK W {oi} op{oi} = true := by decide +kernel")
    out += ["", f"theorem chk_all (o : Fin {nops}) : X.chk (ops o) = true := by", "  match o with"]
    out += [f"  | ⟨{oi}, _⟩ => exact chk_{oi}" for oi in range(nops)]
    out += [f"  | ⟨n + {nops}, h⟩ => exact absurd h (by omega)", "",
            f"theorem we_all (o : Fin {nops}) : X.weOK W o (ops o) = true := by", "  match o with"]
    out += [f"  | ⟨{oi}, _⟩ => exact we_{oi}" for oi in range(nops)]
    out += [f"  | ⟨n + {nops}, h⟩ => exact absurd h (by omega)", "",
            f"/-- **The table of operators `{R['src']}` is right**: on every Fock space of the shell, between the",
            "orthonormal states of the table of cfp, every component `(q, μ = k/2 - t)` of every operator `o` of the",
            "table has the matrix elements `B^(κ Γ' → Γ)[(q, γ'), γ] ⟨k μ S' M'|S M⟩ R`, `R` the number of the table",
            "(zero where the table lists none). -/",
            "theorem main {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (S : CfpCar.Fock F (Fin X.T.m))",
            f"    (o : Fin {nops}) {{q t : ℕ}} (hq : q < X.dimI (X.kap (ops o))) (ht : t < (ops o).spn + 1) (n : ℕ)",
            "    (c : Fin (X.dim ((ops o).tgt n))) (p : Fin (X.dim n)) :",
            "    inner ℂ (X.Ψ S ((ops o).tgt n) c) (X.opF S (ops o) q t (X.Ψ S n p)) = X.weC W o (ops o) q t n c p :=",
            "  Ctx.we good (by decide) (chk_all o) (we_all o) S hq ht n c p", "", f"end {ns}"]
    fn = f"TabOps{name}.lean"
    txt = "\n".join(out) + "\n"
    with open(os.path.join(outdir, fn), "w", encoding="utf-8", newline="\n") as fh:
        fh.write(txt)
    return fn, txt.count("\n")


ORDER = ["Cinfv:Pi", "Cinfv:Delta", "Cinfv:Phi", "C3v:E", "C4v:E", "D2d:E", "C6v:E1", "C6v:E2", "D3h:E'", 'D3h:E"',
         "Td:E", "O:E"]
# The three-dimensional shells (O T1, T2, Td T2) are left out: O T2 took 3 hours and 30 GB, and six products ran out
# of time in the kernel; one of them alone took 33 minutes and 31 GB (2026-12-13). `python tools/gen_lean_ops.py O T2`
# still writes one of them.


def main(args):
    """python tools/gen_lean_ops.py [group irrep] [outdir]: one shell, or all of ORDER (chained) and LeanFSOps.lean."""
    outdir = os.path.join(ROOT, "LeanFS")
    if len(args) >= 2:
        todo = [(args[0], args[1])]
        outdir = args[2] if len(args) > 2 else outdir
    else:
        todo = [tuple(x.split(":", 1)) for x in ORDER]
    mods = []
    for group, irrep in todo:
        R = build(group, irrep)
        fn, nl = emit(R, outdir, after_of(group, irrep))
        mods.append(fn[:-5])
        print(f"{fn}: {len(R['ops'])} operators, {sum(1 for o in R['nodes'].values() if o.kind == 'cp')} products, "
              f"{R['nent']} entries, D = {R['Dc']}, sR = {R['sR']}, {nl} lines", flush=True)
    if len(todo) > 1:
        with open(os.path.join(ROOT, "LeanFSOps.lean"), "w", encoding="utf-8", newline="\n") as fh:
            fh.write("import LeanFS.TabOps\n" + "".join(f"import LeanFS.{m}\n" for m in mods)
                     + "import LeanFS.TabChainSpin\n")


def after_of(group, irrep):
    """The module before this one in ORDER: the certificates are built one after another (memory)."""
    k = ORDER.index(f"{group}:{irrep}") if f"{group}:{irrep}" in ORDER else 0
    if k == 0:
        return None
    g, x = ORDER[k - 1].split(":", 1)
    return f"TabOps{GS.lean_name(f'shell_{g}_{fname(x)}.json')[0]}"


if __name__ == "__main__":
    main(sys.argv[1:])
