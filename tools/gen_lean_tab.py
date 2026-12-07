"""Lean kernel certificates for a coupling table (stage B1).

    python tools/gen_lean_tab.py tables/lf/D4_double.json D4Star [outdir]

Reads a group table (format leanfs-table/1), turns every number into an exact element of
Q(sqrt 2, i) = Q(zeta_8) (a + b sqrt2 + i (c + d sqrt2), a..d rational), checks in exact arithmetic

  * every irrep is a unitary homomorphism on the multiplication table, characters orthonormal,
  * every coupling intertwines, is an isometry, the couplings of x (x) y are complete,
  * every 6-Gamma block F of the table recouples the left trees to the right trees exactly,
    F is unitary, the right trees are orthonormal (so F is the only such matrix),
  * the pentagon for every quadruple of irreps (Python only),

and writes the Lean modules LeanFS/Tab<Name>Data.lean (the data, times a power-of-2 scale, as integer
coordinates in Z[sqrt2, i]) and LeanFS/Tab<Name>.lean (the same facts as theorems: Bool checks evaluated by
`decide +kernel`, one declaration per irrep, coupling and 6-Gamma block, carried to Mathlib's matrices by the
soundness lemmas of LeanFS/TabCert.lean). Standard library only.
"""
import math
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lftab as L  # noqa: E402

S2 = math.sqrt(2.0)


class K:
    """a + b sqrt2 + i (c + d sqrt2)."""
    __slots__ = ("v",)

    def __init__(self, a=0, b=0, c=0, d=0):
        self.v = (Fr(a), Fr(b), Fr(c), Fr(d))

    def __add__(self, o):
        return K(*(x + y for x, y in zip(self.v, o.v)))

    def __sub__(self, o):
        return K(*(x - y for x, y in zip(self.v, o.v)))

    def __neg__(self):
        return K(*(-x for x in self.v))

    def __mul__(self, o):
        a, b, c, d = self.v
        e, f, g, h = o.v

        def m(p, q, r, s):
            return p * r + 2 * q * s, p * s + q * r
        r1, r2 = m(a, b, e, f)
        r3, r4 = m(c, d, g, h)
        i1, i2 = m(a, b, g, h)
        i3, i4 = m(c, d, e, f)
        return K(r1 - r3, r2 - r4, i1 + i3, i2 + i4)

    def scale(self, q):
        return K(*(x * q for x in self.v))

    def conj(self):
        a, b, c, d = self.v
        return K(a, b, -c, -d)

    def __eq__(self, o):
        return self.v == o.v

    def __hash__(self):
        return hash(self.v)

    def iszero(self):
        return not any(self.v)

    def cplx(self):
        a, b, c, d = self.v
        return complex(float(a) + float(b) * S2, float(c) + float(d) * S2)

    def lean(self):
        return "k " + " ".join(qlean(x) for x in self.v)


ZERO, ONE = K(), K(1)


def qlean(x):
    if x.denominator == 1:
        return str(x.numerator) if x >= 0 else f"({x.numerator})"
    return f"({x.numerator}/{x.denominator})"


def rec_real(x):
    """x = a + b sqrt2 with small denominators, or None."""
    for den in (1, 2, 4, 8, 3, 6, 12, 24, 16, 5, 10, 20):
        for bn in sorted(range(-3 * den, 3 * den + 1), key=abs):
            a = x - bn / den * S2
            an = round(a * den)
            if abs(a - an / den) < 1e-9:
                return Fr(an, den), Fr(bn, den)
    return None


def rec(z):
    z = complex(z)
    re, im = rec_real(z.real), rec_real(z.imag)
    if re is None or im is None:
        raise ValueError(f"{z} is not in Q(sqrt2, i) with small denominators")
    return K(re[0], re[1], im[0], im[1])


def rmat(M):
    return [[rec(v) for v in row] for row in M]


# ---------------------------------------------------------------- exact matrices
def mm(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), ZERO) for j in range(len(B[0]))]
            for i in range(len(A))]


def adj(A):
    return [[A[j][i].conj() for j in range(len(A))] for i in range(len(A[0]))]


def eye(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def zeros(m, n):
    return [[ZERO] * n for _ in range(m)]


def kr(A, B):
    p, q = len(B), len(B[0])
    return [[A[i // p][j // q] * B[i % p][j % q] for j in range(len(A[0]) * q)]
            for i in range(len(A) * p)]


def madd(A, B):
    return [[x + y for x, y in zip(r, s)] for r, s in zip(A, B)]


def trace(A):
    return sum((A[i][i] for i in range(len(A))), ZERO)


def lt(B1, c, B2):
    return mm(kr(B1, eye(c)), B2)


def rt(a, B1, B2):
    return mm(kr(eye(a), B1), B2)


def close(A, Bf, tol=1e-9):
    return all(abs(x.cplx() - complex(y)) < tol for r, s in zip(A, Bf) for x, y in zip(r, s))


class Fail(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Fail(msg)


# ---------------------------------------------------------------- build and check
def build(path):
    t = L.load(path)
    irr = t["irreps"]
    labels = [r["label"] for r in irr]
    ix = {s: i for i, s in enumerate(labels)}
    dim = [r["dim"] for r in irr]
    n = t["group"]["order"]
    mul = t["_mul"]
    rep = [[rmat(M) for M in r["matrices"]] for r in irr]
    for x in range(len(irr)):
        for g in range(n):
            need(close(rep[x][g], irr[x]["matrices"][g]), f"irrep {labels[x]} g{g}: recognition")
            need(mm(rep[x][g], adj(rep[x][g])) == eye(dim[x]), f"{labels[x]} not unitary")
            for h in range(n):
                need(mm(rep[x][g], rep[x][h]) == rep[x][mul[g][h]], f"{labels[x]} not a homomorphism")
    chi = [[trace(rep[x][g]) for g in range(n)] for x in range(len(irr))]
    for x in range(len(irr)):
        for y in range(len(irr)):
            s = sum((chi[x][g] * chi[y][g].conj() for g in range(n)), ZERO)
            need(s == (K(n) if x == y else ZERO), f"characters {labels[x]} {labels[y]}")
    need(sum(d * d for d in dim) == n, "sum of dim^2")
    cg = {}
    for c in t["couplings"]:
        x, y, z = ix[c["x"]], ix[c["y"]], ix[c["z"]]
        Bs = [rmat(B) for B in c["cg"]]
        for B, Bf in zip(Bs, c["cg"]):
            need(close(B, Bf), f"coupling {c['x']} {c['y']} {c['z']}: recognition")
            for g in range(n):
                need(mm(kr(rep[x][g], rep[y][g]), B) == mm(B, rep[z][g]), f"coupling {x} {y} {z} intertwining")
        for r, B in enumerate(Bs):
            for s, C in enumerate(Bs):
                need(mm(adj(B), C) == (eye(dim[z]) if r == s else zeros(dim[z], dim[z])), "isometry")
        cg[(x, y, z)] = Bs
    for x in range(len(irr)):
        for y in range(len(irr)):
            P = zeros(dim[x] * dim[y], dim[x] * dim[y])
            for z in range(len(irr)):
                for B in cg.get((x, y, z), []):
                    P = madd(P, mm(B, adj(B)))
            need(P == eye(dim[x] * dim[y]), f"completeness {x} {y}")
    six = []
    for s in t["six"]:
        a, b, c, d = (ix[v] for v in s["abcd"])
        left = [(ix[e], r, q) for e, r, q in s["left"]]
        right = [(ix[f], r, q) for f, r, q in s["right"]]
        Ls = [lt(cg[(a, b, e)][r], dim[c], cg[(e, c, d)][q]) for e, r, q in left]
        Rs = [rt(dim[a], cg[(b, c, f)][r], cg[(a, f, d)][q]) for f, r, q in right]
        F = [[trace(mm(adj(Li), Rj)).scale(Fr(1, dim[d])) for Rj in Rs] for Li in Ls]
        need(close(F, s["F"]), f"six {s['abcd']}: table value")
        for i, Li in enumerate(Ls):
            acc = zeros(len(Li), dim[d])
            for j, Rj in enumerate(Rs):
                acc = madd(acc, [[F[i][j] * v for v in row] for row in Rj])
            need(acc == Li, f"six {s['abcd']}: not a recoupling")
        need(mm(F, adj(F)) == eye(len(Ls)), f"six {s['abcd']}: not unitary")
        for i, Ri in enumerate(Rs):
            for j, Rj in enumerate(Rs):
                need(trace(mm(adj(Ri), Rj)) == (K(dim[d]) if i == j else ZERO), "right trees")
        six.append(dict(abcd=(a, b, c, d), left=left, right=right, F=F))
    npent = pentagon(len(irr), dim, cg, six)
    return dict(t=t, labels=labels, dim=dim, n=n, mul=mul, rep=rep, cg=cg, six=six, npent=npent)


def pentagon(nirr, dim, cg, six):
    """(((ab)c)d -> g): F(ab c d) F(a b f') vs F(ab... ) - checked in the form of trees, exactly:
    T1 = ((ab)e c)h d -> g, rewritten twice through the 6-Gamma, against the direct three-step route.
    Returns the number of identities checked."""
    S = {}
    for s in six:
        S[s["abcd"]] = s
    count = 0
    # F[(a,b,c,d)] maps left label (e,r,q) to right label (f,r',q').
    def Fv(a, b, c, d, lft, rgt):
        s = S.get((a, b, c, d))
        if s is None:
            return ZERO
        try:
            i, j = s["left"].index(lft), s["right"].index(rgt)
        except ValueError:
            return ZERO
        return s["F"][i][j]
    labs = range(nirr)
    for a in labs:
        for b in labs:
            for c in labs:
                for d in labs:
                    for g in labs:
                        # trees ((ab)e c)h d -> g  ~  labels (e, h, r1, r2, r3)
                        T1 = [(e, h, r1, r2, r3) for e in labs for h in labs
                              for r1 in range(len(cg.get((a, b, e), [])))
                              for r2 in range(len(cg.get((e, c, h), [])))
                              for r3 in range(len(cg.get((h, d, g), [])))]
                        T3 = [(f, k, r1, r2, r3) for f in labs for k in labs
                              for r1 in range(len(cg.get((c, d, f), [])))
                              for r2 in range(len(cg.get((b, f, k), [])))
                              for r3 in range(len(cg.get((a, k, g), [])))]
                        if not T1:
                            continue
                        # route 1: (ab)e (c d) via F(e c d g), then a b (cd)f via F(a b f g)
                        # route 2: F(a b c h) on ((ab)c)h, F(a bc d) on a((bc)l d), F(b c d k)
                        for t1 in T1:
                            e, h, r1, r2, r3 = t1
                            for t3 in T3:
                                f, k, s1, s2, s3 = t3
                                lhs = ZERO
                                for s2b in range(len(cg.get((e, f, g), []))):
                                    lhs = lhs + Fv(e, c, d, g, (h, r2, r3), (f, s1, s2b)) * \
                                        Fv(a, b, f, g, (e, r1, s2b), (k, s2, s3))
                                rhs = ZERO
                                for l in labs:
                                    for u1 in range(len(cg.get((b, c, l), []))):
                                        for u2 in range(len(cg.get((a, l, h), []))):
                                            x1 = Fv(a, b, c, h, (e, r1, r2), (l, u1, u2))
                                            if x1.iszero():
                                                continue
                                            for u3 in range(len(cg.get((l, d, k), []))):
                                                x2 = Fv(a, l, d, g, (h, u2, r3), (k, u3, s3))
                                                if x2.iszero():
                                                    continue
                                                x3 = Fv(b, c, d, k, (l, u1, u3), (f, s1, s2))
                                                rhs = rhs + x1 * x2 * x3
                                need(lhs == rhs, f"pentagon {a} {b} {c} {d} {g} {t1} {t3}")
                                count += 1
    return count


# ---------------------------------------------------------------- Lean output
def scale_of(D):
    """The smallest power of 2 that makes every irrep matrix, coupling and 6-Gamma block integral."""
    vals = [v for M in (m for r in D["rep"] for m in r) for row in M for v in row]
    vals += [v for Bs in D["cg"].values() for B in Bs for row in B for v in row]
    vals += [v for s in D["six"] for row in s["F"] for v in row]
    S = 1
    while not all((x * S).denominator == 1 for v in vals for x in v.v):
        S *= 2
        if S > 1 << 20:
            raise Fail("no power-of-2 scale")
    return S


def wlit(v, S):
    xs = [x * S for x in v.v]
    return "⟨" + ", ".join(str(int(x)) for x in xs) + "⟩"


def wmat(A, S):
    return "![" + ", ".join("![" + ", ".join(wlit(v, S) for v in row) + "]" for row in A) + "]"


def cname(x, y, z, r, mult):
    return f"c{x}_{y}_{z}" + (f"_{r}" if mult > 1 else "")


def emit(D, name, outdir):
    labels, dim, n, rep, cg = D["labels"], D["dim"], D["n"], D["rep"], D["cg"]
    nl = len(labels)
    S = scale_of(D)
    ns = f"TabCert.{name}"
    out = [
        "import LeanFS.TabCert",
        "",
        "/-!",
        f"# Data of the table `{D['src']}` in `ℤ[√2, i]` (stage B1, generated)",
        "",
        f"Generated by `tools/gen_lean_tab.py` from `tables/lf/{D['src']}`; do not edit. Irreps "
        + ", ".join(f"`{i}` = {l}" for i, l in enumerate(labels)) + f"; dimensions {dim}.",
        f"Every matrix is stored times the scale `{S}`, as integer coordinates `⟨a, b, c, d⟩ = a + b√2 + i (c + d√2)`:",
        f"`r<x> g` is `{S}` times the matrix of element `g` in irrep `x`, `c<x>_<y>_<z>` is `{S}` times the coupling",
        "`x ⊗ y → z` (rows `i * dim y + j`), `chi x g` the trace of `r<x> g`. `mul` is the multiplication table of",
        f"the {n} elements.",
        "-/",
        "",
        f"namespace {ns}",
        "",
        "open TabCert",
        "",
        "def mul : Fin %d → Fin %d → Fin %d := ![%s]" % (
            n, n, n, ",\n  ".join("![" + ", ".join(str(v) for v in row) + "]" for row in D["mul"])),
        "",
    ]
    for x in range(nl):
        d = dim[x]
        out.append(f"/-- Irrep {labels[x]}, times {S}. -/")
        out.append(f"def r{x} : Fin {n} → MW {d} {d} := ![")
        out.append(",\n".join("  " + wmat(M, S) for M in rep[x]) + "]")
        out.append("")
    out.append(f"def chi : Fin {nl} → Fin {n} → W := ![" +
               ", ".join(f"fun g => trW (r{x} g)" for x in range(nl)) + "]")
    out.append("")
    for (x, y, z), Bs in sorted(cg.items()):
        for r, B in enumerate(Bs):
            out.append(f"/-- {labels[x]} ⊗ {labels[y]} → {labels[z]}" + (f", r = {r}" if len(Bs) > 1 else "")
                       + f", times {S}. -/")
            out.append(f"def {cname(x, y, z, r, len(Bs))} : MW ({dim[x]} * {dim[y]}) {dim[z]} := {wmat(B, S)}")
    out.append("")
    out.append(f"end {ns}")
    data = "\n".join(out) + "\n"

    S2, S4 = S * S, S ** 4
    th = [
        f"import LeanFS.Tab{name}Data",
        "",
        "/-!",
        f"# Kernel certificates for the table `{D['src']}` (stage B1, generated)",
        "",
        "Generated by `tools/gen_lean_tab.py`; do not edit. Each fact is a `Bool` check evaluated by `decide +kernel`",
        "(one declaration for each irrep, coupling and 6-Γ block) and carried to matrices over `Z8` by the soundness",
        f"lemmas of `TabCert`. All matrices are the true ones times `{S}`.",
        "",
        "* `rep_<x>` : the irrep is a unitary homomorphism on `mul`; `chi_orth` : the characters are orthonormal, so the",
        f"  {nl} irreps are irreducible and distinct, and `dim_sq` : they are all of them; `faithful` : one irrep",
        "  separates the elements, so `mul` is the table of a group of matrices.",
        "* `cg_<x>_<y>_<z>` : the coupling intertwines and is an isometry; `complete_<x>_<y>` : the couplings of",
        "  `x ⊗ y` add up to the identity.",
        "* `six_<a>_<b>_<c>_<d>` : the table's block `F` recouples the left trees `(ab)c` to the right trees `a(bc)`,",
        "  is unitary, and the right trees are orthogonal (`TabCert.SixZ`); by `TabCert.SixZ.unique` it is the only",
        "  such matrix.",
        "-/",
        "",
        f"namespace {ns}",
        "",
        "open TabCert",
        "",
    ]
    for x in range(nl):
        th.append(f"theorem rep_{x} : ∀ g h, ({S} : ℤ) • Mof (r{x} (mul g h)) = Mof (r{x} g) * Mof (r{x} h) ∧")
        th.append(f"    Mof (r{x} g) * adj (Mof (r{x} g)) = ({S} : ℤ) ^ 2 • 1 :=")
        th.append(f"  rep_of_check (s := {S}) (mul := mul) (r := r{x}) (by decide +kernel)")
    th.append("")
    th.append(f"theorem chi_orth : ∀ x y : Fin {nl}, ∑ g, (chi x g).ι * cj (chi y g).ι =")
    th.append(f"    if x = y then (({S2 * n} : ℤ) : Z8) else 0 :=")
    th.append(f"  chi_of_check (chi := chi) (by decide +kernel)")
    th.append("")
    th.append(f"theorem dim_sq : {' + '.join(f'{d} ^ 2' for d in dim)} = {n} := by norm_num")
    th.append("")
    faith = next(x for x in range(nl) if len({tuple(tuple(v.v for v in row) for row in M) for M in rep[x]}) == n)
    th.append(f"/-- Irrep {labels[faith]} separates the elements. -/")
    th.append(f"theorem faithful : ∀ g h, Mof (r{faith} g) = Mof (r{faith} h) → g = h :=")
    th.append(f"  faith_of_check (r := r{faith}) (by decide +kernel)")
    th.append("")
    for (x, y, z), Bs in sorted(cg.items()):
        names = [cname(x, y, z, r, len(Bs)) for r in range(len(Bs))]
        conds, proofs = [], []
        for c in names:
            conds.append(f"(∀ g, kr (Mof (r{x} g)) (Mof (r{y} g)) * Mof {c} = ({S} : ℤ) • (Mof {c} * Mof (r{z} g)))")
            proofs.append("int_of_check (by decide +kernel)")
        for r, c in enumerate(names):
            for s, c2 in enumerate(names):
                conds.append(f"adj (Mof {c}) * Mof {c2} = ({S2 if r == s else 0} : ℤ) • 1")
                proofs.append("adj_mul_of_check (by decide +kernel)")
        th.append(f"theorem cg_{x}_{y}_{z} :")
        th.append("    " + " ∧\n    ".join(conds) + " :=")
        th.append("  ⟨" + ", ".join(proofs) + "⟩")
    th.append("")
    for x in range(nl):
        for y in range(nl):
            ns_ = [cname(x, y, z, r, len(cg[(x, y, z)])) for z in range(nl) if (x, y, z) in cg
                   for r in range(len(cg[(x, y, z)]))]
            lhs = " + ".join(f"Mof {c} * adj (Mof {c})" for c in ns_)
            w = f"mmW {ns_[0]} (adjW {ns_[0]})"
            for c in ns_[1:]:
                w = f"addW ({w}) (mmW {c} (adjW {c}))"
            th.append(f"theorem complete_{x}_{y} : {lhs} = ({S2} : ℤ) • 1 := by")
            th.append(f"  simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using")
            th.append(f"    Mof_eq (A := {w}) (B := scW {S2} oneW) (by decide +kernel)")
    th.append("")
    for s in D["six"]:
        a, b, c, d = s["abcd"]
        Ls = [f"ltW {cname(a, b, e, r, len(cg[(a, b, e)]))} {cname(e, c, d, q, len(cg[(e, c, d)]))}"
              for e, r, q in s["left"]]
        Rs = [f"rtW {cname(b, c, f, r, len(cg[(b, c, f)]))} {cname(a, f, d, q, len(cg[(a, f, d)]))}"
              for f, r, q in s["right"]]
        m = len(Ls)
        th.append(f"theorem six_{a}_{b}_{c}_{d} : SixZ (N := {dim[a] * dim[b] * dim[c]}) (d := {dim[d]}) {S}")
        th.append(f"    (fun i => Mof (![{', '.join(Ls)}] i))")
        th.append(f"    (fun i => Mof (![{', '.join(Rs)}] i))")
        th.append(f"    (Mof ({wmat(s['F'], S)} : MW {m} {m})) := sixZ_of_check (by decide +kernel)")
    th.append("")
    th.append(f"end {ns}")
    thm = "\n".join(th) + "\n"
    p1 = os.path.join(outdir, f"Tab{name}Data.lean")
    p2 = os.path.join(outdir, f"Tab{name}.lean")
    for p, txt in ((p1, data), (p2, thm)):
        with open(p, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(txt)
    return p1, p2, data.count("\n"), thm.count("\n")


def main():
    path, name = sys.argv[1], sys.argv[2]
    outdir = sys.argv[3] if len(sys.argv) > 3 else os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "LeanFS")
    try:
        D = build(path)
    except Fail as e:
        print("FAIL", e)
        sys.exit(1)
    D["src"] = os.path.basename(path)
    print(f"{name}: {len(D['labels'])} irreps, {len(D['cg'])} couplings, {len(D['six'])} blocks, "
          f"{D['npent']} pentagon identities, all exact; scale {scale_of(D)}")
    p1, p2, n1, n2 = emit(D, name, outdir)
    print(f"wrote {p1} ({n1} lines), {p2} ({n2} lines)")


if __name__ == "__main__":
    main()
