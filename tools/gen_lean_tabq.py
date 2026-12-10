"""Lean kernel certificates for a coupling table over Q(sqrt2, sqrt3, sqrt5, i) (stage B2).

    python tools/gen_lean_tabq.py tables/lf/O_double.json OStar [outdir] [--after=TabTStarSix6]
    python tools/gen_lean_tabq.py tables/lf/D4_double.json D4StarQ --after=TabD6StarPent --data-only
    python tools/gen_lean_tabq.py tables/lf/Oh_double.json OhStar --parity-of=OStar --after=...
    python tools/gen_lean_tabq.py tables/lf/C5v.json C5v --field=K5 --after=...

As tools/gen_lean_tab.py (stage B1, Q(sqrt2, i)), for the tables whose numbers need sqrt3 and sqrt5 as well
(the cubic and icosahedral double groups). Reads a group table (format leanfs-table/1), turns every number
into an exact element of Q(sqrt2, sqrt3, sqrt5, i), checks in exact arithmetic

  * every irrep is a unitary homomorphism on the multiplication table, characters orthonormal,
  * every coupling intertwines, is an isometry, the couplings of x (x) y are complete,
  * every 6-Gamma block F of the table recouples exactly: F[i][j] = tr(L_i^H R_j)/d is the coefficient of
    the left tree L_i in the right tree R_j, R_j = sum_i F[i][j] L_i (for a real block also L_i = sum_j F[i][j] R_j),
    F is unitary, both families of trees are orthonormal (so F is the only such matrix),
  * the pentagon for every quintuple of irreps (Python only),

and writes the Lean modules (definitions in LeanFS/TabCertQ.lean)

  LeanFS/Tab<Name>Data.lean   the data times an integer scale S, as sparse elements of Z[sqrt2, sqrt3, sqrt5, i]
  LeanFS/Tab<Name>Rep.lean    irreps, characters, faithfulness, couplings, completeness
  LeanFS/Tab<Name>Six<a>.lean the 6-Gamma blocks (a b c d) with first irrep a (split further if long); a block
                              above ROWWORK is checked row by row (LeanFS/TabSixRow.lean), to save memory

Each fact is a Bool check evaluated by `decide +kernel` and carried to Mathlib's matrices over `Zq` by the
soundness lemmas of TabCertQ. Standard library only.

A group with no faithful irrep (C2v, D2, the products G x C_i) is shown to be a group of matrices by two irreps
together (LeanFS/TabFaith.lean). With --parity-of=<Base> the table is a product G x C_i ("parity_product_of"):
its irreps are read from the table, its couplings are those of G (lftab.expand_parity), and the data module
defines them as the couplings `TabCertQ.<Base>.c...` of the certified table of G, at the same scale. So no
6-Gamma modules are written: the 6-Gamma blocks of G x C_i are those of G (`TabCertQ.<Base>.six_*`), on the
very same coupling matrices, and so is the pentagon.

With --field=K5 or --field=K8 the numbers are exact in Q(sqrt2, sqrt5, sqrt(10 + 2 sqrt5), i) (the five-fold groups
C5v, D5, D5h, D5d and their double groups: 4 sin 72 deg = sqrt(10 + 2 sqrt5)) or in Q(sqrt2, sqrt(2 + sqrt2), i) (the
double group of D4d: 2 cos 22.5 deg = sqrt(2 + sqrt2)), and the modules use the library LeanFS/TabCertK5.lean or
TabCertK8.lean (and TabFaithK5, ..., written by tools/gen_lean_field.py) in place of TabCertQ. A level sqrt r of
these fields has its radicand r in the level below. Without --field (Q) the output is as before.
"""
import math
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lftab as L  # noqa: E402

# The fields. Bit k of a mask is the k-th square root, whose square RAD[k] lies in the levels below (a dict
# mask -> integer); the last bit is i. "Q" is Q(sqrt2, sqrt3, sqrt5, i) (LeanFS/TabCertQ.lean, the 64
# crystallographic tables); "K5" is Q(sqrt2, sqrt5, sqrt(10 + 2 sqrt5), i) with 4 sin 72 deg = sqrt(10 + 2 sqrt5), for
# the five-fold groups, and "K8" is Q(sqrt2, sqrt(2 + sqrt2), i) with 2 cos 22.5 deg = sqrt(2 + sqrt2), for the double
# group of D4d (LeanFS/TabCertK5.lean, TabCertK8.lean, written by tools/gen_lean_field.py).
FIELDS = {
    "Q": dict(rad=[{0: 2}, {0: 3}, {0: 5}, {0: -1}], name="Q(sqrt2, sqrt3, sqrt5, i)",
              lean="ℤ[√2, √3, √5, i]", term="`c √(2^m₀ 3^m₁ 5^m₂) i^m₃` for the bits `m₀ … m₃`"),
    "K5": dict(rad=[{0: 2}, {0: 5}, {0: 10, 2: 2}, {0: -1}], name="Q(sqrt2, sqrt5, sqrt(10 + 2 sqrt5), i)",
               lean="ℤ[√2, √5, √(10 + 2√5), i]",
               term="`c √2^m₀ √5^m₁ √(10 + 2√5)^m₂ i^m₃` for the bits `m₀ … m₃`"),
    "K8": dict(rad=[{0: 2}, {0: 2, 1: 1}, {0: -1}], name="Q(sqrt2, sqrt(2 + sqrt2), i)",
               lean="ℤ[√2, √(2 + √2), i]", term="`c √2^m₀ √(2 + √2)^m₁ i^m₂` for the bits `m₀ … m₂`"),
}
FIELD, RAD, IB, SQ, RATIONAL, PR = None, None, None, None, None, None
_mono = {}


def set_field(f):
    """Select the field: RAD, the bit IB of i, SQ[m] the float of the real monomial m."""
    global FIELD, RAD, IB, SQ, RATIONAL, PR
    FIELD, RAD = f, FIELDS[f]["rad"]
    IB = 1 << (len(RAD) - 1)
    RATIONAL = all(set(r) == {0} for r in RAD)
    PR = [r[0] for r in RAD[:-1]] if RATIONAL else None
    SQ = [1.0] * IB
    for k in range(len(RAD) - 1):
        b = math.sqrt(sum(c * SQ[m] for m, c in RAD[k].items()))
        for m in range(1 << k, 1 << (k + 1)):
            SQ[m] = SQ[m - (1 << k)] * b
    _mono.clear()
    _cache.clear()


def _fac(m):
    return math.prod(p for k, p in enumerate(PR) if m >> k & 1)


def _mono_mul(k1, k2):
    """The product of the monomials k1, k2 as a dict mask -> integer (radicands in the levels below)."""
    key = (k1, k2)
    if key not in _mono:
        res = {k1 ^ k2: 1}
        for b in range(len(RAD)):
            if (k1 & k2) >> b & 1:
                new = {}
                for m, c in res.items():
                    for r, d in RAD[b].items():
                        for mm_, e in _mono_mul(m, r).items():
                            new[mm_] = new.get(mm_, 0) + c * d * e
                res = {m: c for m, c in new.items() if c}
        _mono[key] = res
    return _mono[key]


class Q:
    """sum of c_m sqrt(2^m0 3^m1 5^m2) i^m3 over masks m, c_m rational; a dict without zeros."""
    __slots__ = ("v",)

    def __init__(self, v=None):
        self.v = {k: c for k, c in (v or {}).items() if c != 0}

    @staticmethod
    def of(c):
        return Q({0: Fr(c)})

    def __add__(self, o):
        v = dict(self.v)
        for k, c in o.v.items():
            v[k] = v.get(k, 0) + c
        return Q(v)

    def __sub__(self, o):
        return self + (-o)

    def __neg__(self):
        return Q({k: -c for k, c in self.v.items()})

    def __mul__(self, o):
        v = {}
        if RATIONAL:
            for k1, c1 in self.v.items():
                for k2, c2 in o.v.items():
                    c = c1 * c2 * _fac(k1 & k2 & (IB - 1))
                    if k1 & k2 & IB:
                        c = -c
                    k = k1 ^ k2
                    v[k] = v.get(k, 0) + c
            return Q(v)
        for k1, c1 in self.v.items():
            for k2, c2 in o.v.items():
                for k, e in _mono_mul(k1, k2).items():
                    v[k] = v.get(k, 0) + c1 * c2 * e
        return Q(v)

    def scale(self, q):
        return Q({k: c * q for k, c in self.v.items()})

    def conj(self):
        return Q({k: (-c if k & IB else c) for k, c in self.v.items()})

    def __eq__(self, o):
        return self.v == o.v

    def __hash__(self):
        return hash(frozenset(self.v.items()))

    def iszero(self):
        return not self.v

    def cplx(self):
        re = sum(float(c) * SQ[k & (IB - 1)] for k, c in self.v.items() if not k & IB)
        im = sum(float(c) * SQ[k & (IB - 1)] for k, c in self.v.items() if k & IB)
        return complex(re, im)


ZERO, ONE = Q(), Q.of(1)
DENS = (1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 20, 24, 30, 40, 48, 60)


def rec_real(x):
    """x as one term r sqrt(m) (smallest denominator), else two terms; a dict over the real masks, or None."""
    if abs(x) < 1e-12:
        return {}
    best = None
    for m in range(IB):
        y = x / SQ[m]
        f = Fr(y).limit_denominator(20000)
        if abs(float(f) - y) < 1e-11 and (best is None or f.denominator < best[1].denominator):
            best = (m, f)
    if best is not None:
        return {best[0]: best[1]}
    for m1 in range(IB):
        for m2 in range(m1 + 1, IB):
            for den in DENS:
                for bn in range(-6 * den, 6 * den + 1):
                    if bn == 0:
                        continue
                    a = (x - bn / den * SQ[m2]) / SQ[m1] * den
                    an = round(a)
                    if an != 0 and abs(a - an) < 1e-8:
                        return {m1: Fr(an, den), m2: Fr(bn, den)}
    return None


_cache = {}
set_field("Q")


def rec(z):
    z = complex(z)
    key = (round(z.real, 12), round(z.imag, 12))
    if key in _cache:
        return _cache[key]
    re, im = rec_real(z.real), rec_real(z.imag)
    if re is None or im is None:
        raise ValueError(f"{z} is not in {FIELDS[FIELD]['name']} with small denominators")
    v = dict(re)
    v.update({k | IB: c for k, c in im.items()})
    _cache[key] = Q(v)
    return _cache[key]


def rmat(M):
    return [[rec(v) for v in row] for row in M]


# ---------------------------------------------------------------- exact matrices
def mm(A, B):
    out = []
    for i in range(len(A)):
        row = []
        for j in range(len(B[0])):
            acc = ZERO
            for k in range(len(B)):
                if A[i][k].v and B[k][j].v:
                    acc = acc + A[i][k] * B[k][j]
            row.append(acc)
        out.append(row)
    return out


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


def ip(A, B):
    """tr(A^H B)."""
    acc = ZERO
    for r, s in zip(A, B):
        for x, y in zip(r, s):
            if x.v and y.v:
                acc = acc + x.conj() * y
    return acc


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
def build(path, pentagon_check=True):
    t = L.load(path)
    couplings, six_src = t["couplings"], t["six"]
    par = t["group"].get("parity_product_of")
    if par:
        base = L.load(os.path.join(os.path.dirname(path), par + ".json"))
        mulp = {("g", "g"): "g", ("g", "u"): "u", ("u", "g"): "u", ("u", "u"): "g"}
        couplings = []
        for (x, y, z), Bs in base["_cg"].items():
            for p in "gu":
                for q in "gu":
                    lab = (L.parity_label(x, p), L.parity_label(y, q), L.parity_label(z, mulp[(p, q)]))
                    if all(v in t["_irrep"] for v in lab):
                        couplings.append({"x": lab[0], "y": lab[1], "z": lab[2], "cg": Bs, "ref": (x, y, z)})
        six_src = []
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
            need(s == (Q.of(n) if x == y else ZERO), f"characters {labels[x]} {labels[y]}")
    need(sum(d * d for d in dim) == n, "sum of dim^2")
    cg, cgref = {}, {}
    for c in couplings:
        x, y, z = ix[c["x"]], ix[c["y"]], ix[c["z"]]
        if "ref" in c:
            cgref[(x, y, z)] = c["ref"]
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
    for s in six_src:
        a, b, c, d = (ix[v] for v in s["abcd"])
        left = [(ix[e], r, q) for e, r, q in s["left"]]
        right = [(ix[f], r, q) for f, r, q in s["right"]]
        Ls = [lt(cg[(a, b, e)][r], dim[c], cg[(e, c, d)][q]) for e, r, q in left]
        Rs = [rt(dim[a], cg[(b, c, f)][r], cg[(a, f, d)][q]) for f, r, q in right]
        F = [[ip(Li, Rj).scale(Fr(1, dim[d])) for Rj in Rs] for Li in Ls]
        need(close(F, s["F"]), f"six {s['abcd']}: table value")
        # F[i][j] = tr(L_i^H R_j)/d is the coefficient of L_i in R_j: R_j = sum_i F[i][j] L_i (for a real block
        # also L_i = sum_j F[i][j] R_j).
        for j, Rj in enumerate(Rs):
            acc = zeros(len(Rj), dim[d])
            for i, Li in enumerate(Ls):
                if F[i][j].v:
                    acc = madd(acc, [[F[i][j] * v for v in row] for row in Li])
            need(acc == Rj, f"six {s['abcd']}: not a recoupling")
        need(mm(F, adj(F)) == eye(len(Ls)), f"six {s['abcd']}: not unitary")
        for T in (Ls, Rs):
            for i, Ti in enumerate(T):
                for j, Tj in enumerate(T):
                    need(ip(Ti, Tj) == (Q.of(dim[d]) if i == j else ZERO), "trees not orthonormal")
        real = all(not k & IB for row in F for v in row for k in v.v)
        six.append(dict(abcd=(a, b, c, d), left=left, right=right, F=F, real=real))
    npent = pentagon(len(irr), cg, six) if pentagon_check and not par else 0
    return dict(t=t, labels=labels, dim=dim, n=n, mul=mul, rep=rep, cg=cg, six=six, npent=npent, cgref=cgref,
                par=par)


def pentagon(nirr, cg, six):
    """sum_t F^{ecd}_g[(h,r2,r3),(f,s1,t)] F^{abf}_g[(e,r1,t),(k,s2,s3)]
         = sum F^{abc}_h[(e,r1,r2),(l,u1,u2)] F^{ald}_g[(h,u2,r3),(k,u3,s3)] F^{bcd}_k[(l,u1,u3),(f,s1,s2)]
    for every a b c d g and labels, exactly. Returns the number of identities."""
    S = {}
    for s in six:
        S[s["abcd"]] = (s, {lab: i for i, lab in enumerate(s["left"])}, {lab: j for j, lab in enumerate(s["right"])})

    def Fv(a, b, c, d, lft, rgt):
        e = S.get((a, b, c, d))
        if e is None:
            return ZERO
        i, j = e[1].get(lft), e[2].get(rgt)
        if i is None or j is None:
            return ZERO
        return e[0]["F"][i][j]

    def m(x, y, z):
        return len(cg.get((x, y, z), []))
    labs = range(nirr)
    count = 0
    for a in labs:
        for b in labs:
            for c in labs:
                for d in labs:
                    for g in labs:
                        T1 = [(e, h, r1, r2, r3) for e in labs for h in labs for r1 in range(m(a, b, e))
                              for r2 in range(m(e, c, h)) for r3 in range(m(h, d, g))]
                        if not T1:
                            continue
                        T3 = [(f, k, s1, s2, s3) for f in labs for k in labs for s1 in range(m(c, d, f))
                              for s2 in range(m(b, f, k)) for s3 in range(m(a, k, g))]
                        for e, h, r1, r2, r3 in T1:
                            for f, k, s1, s2, s3 in T3:
                                lhs = ZERO
                                for tt in range(m(e, f, g)):
                                    x = Fv(e, c, d, g, (h, r2, r3), (f, s1, tt))
                                    if x.v:
                                        lhs = lhs + x * Fv(a, b, f, g, (e, r1, tt), (k, s2, s3))
                                rhs = ZERO
                                for l in labs:
                                    for u1 in range(m(b, c, l)):
                                        for u2 in range(m(a, l, h)):
                                            x1 = Fv(a, b, c, h, (e, r1, r2), (l, u1, u2))
                                            if x1.iszero():
                                                continue
                                            for u3 in range(m(l, d, k)):
                                                x2 = Fv(a, l, d, g, (h, u2, r3), (k, u3, s3))
                                                if x2.iszero():
                                                    continue
                                                rhs = rhs + x1 * x2 * Fv(b, c, d, k, (l, u1, u3), (f, s1, s2))
                                need(lhs == rhs, f"pentagon {a} {b} {c} {d} {g}")
                                count += 1
    return count


# ---------------------------------------------------------------- Lean output
def scale_of(D):
    """The smallest positive integer that makes every irrep matrix, coupling and 6-Gamma block integral."""
    vals = [v for M in (m for r in D["rep"] for m in r) for row in M for v in row]
    vals += [v for Bs in D["cg"].values() for B in Bs for row in B for v in row]
    vals += [v for s in D["six"] for row in s["F"] for v in row]
    S = 1
    for v in vals:
        for c in v.v.values():
            S = S * c.denominator // math.gcd(S, c.denominator)
    return S


def wlit(v, S):
    terms = sorted((k, int(c * S)) for k, c in v.v.items())
    if not terms:
        return "V.z"
    if len(terms) == 1:
        k, c = terms[0]
        return f"t {k} ({c})" if c < 0 else f"t {k} {c}"
    return "ts [" + ", ".join(f"({k}, {c})" for k, c in terms) + "]"


def wmat(A, S):
    return "![" + ", ".join("![" + ", ".join(wlit(v, S) for v in row) + "]" for row in A) + "]"


def cname(x, y, z, r, mult):
    return f"c{x}_{y}_{z}" + (f"_{r}" if mult > 1 else "")


def bt(xs, f, ind):
    """A BT literal of the list xs: even indices to the left, odd to the right; leaves on their own lines when
    ind > 0, else inline."""
    if len(xs) == 1:
        return ("  " * ind if ind else "") + f"BT.lf ({f(xs[0])})"
    l, r = bt(xs[0::2], f, ind + 1 if ind else 0), bt(xs[1::2], f, ind + 1 if ind else 0)
    if ind:
        return "  " * ind + "BT.nd\n" + "  " * ind + "(" + l.lstrip() + ")\n" + "  " * ind + "(" + r.lstrip() + ")"
    return f"BT.nd ({l}) ({r})"


def words(mul):
    """identity e, a small generating set S, and for every h != e: h = pred(h) S[gi(h)] with rank(pred h) < rank h
    (breadth first from e by right multiplication)."""
    n = len(mul)
    e = next(a for a in range(n) if all(mul[a][g] == g and mul[g][a] == g for g in range(n)))

    def bfs(S):
        rk, pred, gi, todo = {e: 0}, {e: e}, {e: 0}, [e]
        for h in todo:
            for j, t in enumerate(S):
                x = mul[h][t]
                if x not in rk:
                    rk[x], pred[x], gi[x] = rk[h] + 1, h, j
                    todo.append(x)
        return rk, pred, gi
    for size in (1, 2, 3):
        import itertools
        for S in itertools.combinations(range(n), size):
            rk, pred, gi = bfs(S)
            if len(rk) == n:
                return e, list(S), [pred[h] for h in range(n)], [gi[h] for h in range(n)], [rk[h] for h in range(n)]
    raise Fail("no generating set of size <= 3")


MAXLINES = 2500
# rows of an irrep check per declaration (the kernel's caches grow with the declaration): about 4000 products
REPWORK = 4000
# split the 6-Gamma files by the number of scalar products the kernel does (about 150 s and 5 GB per file for
# O*: 1.1e6 took 857 s and 12.5 GB in one file)
ROWWORK = int(os.environ.get("ROWWORK", 100000))  # blocks above it are checked row by row
MAXWORK = 200000
# irreps^2 x elements above which the orthogonality of the characters is checked row by row (T_h*: 9408 took
# 8.4 GB in one declaration; O*: 3072)
CHIWORK = 4000


def work(dim, s):
    a, b, c, d = (dim[x] for x in s["abcd"])
    n, N = len(s["left"]), a * b * c
    return (sum(N * d * dim[e] * c for e, _, _ in s["left"]) + sum(N * d * a * dim[f] for f, _, _ in s["right"])
            + 2 * n * n * N * d)


def emit(D, name, outdir, after=None, iso=True, data_only=False):
    """Write the modules; `after` (a module name such as "TabTStarSix6") is imported by the data module as well,
    only to chain the build of several tables into one line (lake builds independent modules in parallel).
    With `iso=False` (couplings not normalized, tools/exact_double.py) the isometry and completeness of the
    couplings are left out of the Rep module. With `data_only=True` only the data module is written (for D4*,
    whose irreps, couplings and 6-Gamma are certified by tools/gen_lean_tab.py; tools/gen_lean_pent.py needs
    its couplings in this form)."""
    labels, dim, n, rep, cg = D["labels"], D["dim"], D["n"], D["rep"], D["cg"]
    nl = len(labels)
    S = D.get("S") or scale_of(D)
    base = D.get("base")
    S2 = S * S
    E, GS, GP, GI, GR = words(D["mul"])
    ns = f"TabCertQ.{name}"
    files = {}
    out = [
        "import LeanFS.TabCertQ",
    ] + ([f"import LeanFS.Tab{base['name']}Data"] if base else []) + ([f"import LeanFS.{after}"] if after else []) + [
        "",
        "/-!",
        f"# Data of the table `{D['src']}` in `ℤ[√2, √3, √5, i]` (stage B2, generated)",
        "",
        f"Generated by `tools/gen_lean_tabq.py` from `tables/lf/{D['src']}`; do not edit. Irreps "
        + ", ".join(f"`{i}` = {l}" for i, l in enumerate(labels)) + f"; dimensions {dim}.",
        f"Every matrix is stored times the scale `{S}`; `t m c` is `c √(2^m₀ 3^m₁ 5^m₂) i^m₃` for the bits `m₀ … m₃`",
        f"of `m`, `ts` a sum of such terms. `r<x> g` is `{S}` times the matrix of element `g` in irrep `x`,",
        f"`c<x>_<y>_<z>` is `{S}` times the coupling `x ⊗ y → z` (rows `i * dim y + j`), `chi x g` the trace of",
        f"`r<x> g`. `mul` is the multiplication table of the {n} elements.",
    ] + ([f"The table is the product of `{base['src']}` with `Cᵢ` (`parity_product_of`), so",
          f"`c<x>_<y>_<z>` is defined as the coupling `TabCertQ.{base['name']}.c…` of that table (at the same scale)",
          "whose labels lose the parities."] if base else []) + (
        [f"(It imports `{after}` only so that the tables are built one after another.)"] if after else []) + [
        "-/",
        "",
        f"namespace {ns}",
        "",
        "open TabCertQ",
        "",
    ] + (["set_option maxRecDepth 100000", ""] if n > 64 else []) + [
        f"/-- The multiplication table: `mulT.get g` is the row of `g` (lookup by binary digits, `TabCertQ.BT`). -/",
        f"def mulT : BT (BT ℕ) :=",
        bt([bt(row, str, 0) for row in D["mul"]], lambda r: r, 1),
        "",
        f"def mul (g h : Fin {n}) : Fin {n} := ⟨(mulT.get g).get h % {n}, Nat.mod_lt _ (by decide)⟩",
        "",
        f"/-- The identity, generators, and words: `h = gPred h * gS (gIdx h)` with `gRk (gPred h) < gRk h`. -/",
        f"def gE : Fin {n} := {E}",
        "",
        f"def gS : Fin {len(GS)} → Fin {n} := ![{', '.join(map(str, GS))}]",
        "",
        f"def gPredT : BT ℕ := {bt(GP, str, 0)}",
        "",
        f"def gIdxT : BT ℕ := {bt(GI, str, 0)}",
        "",
        f"def gRkT : BT ℕ := {bt(GR, str, 0)}",
        "",
        f"def gPred (h : Fin {n}) : Fin {n} := ⟨gPredT.get h % {n}, Nat.mod_lt _ (by decide)⟩",
        "",
        f"def gIdx (h : Fin {n}) : Fin {len(GS)} := ⟨gIdxT.get h % {len(GS)}, Nat.mod_lt _ (by decide)⟩",
        "",
        f"def gRk (h : Fin {n}) : ℕ := gRkT.get h",
        "",
    ]
    for x in range(nl):
        d = dim[x]
        out.append(f"/-- Irrep {labels[x]}, times {S}. -/")
        out.append(f"def r{x}T : BT (MV {d} {d}) :=")
        out.append(bt([wmat(M, S) for M in rep[x]], lambda m: m, 1))
        out.append("")
        out.append(f"def r{x} (g : Fin {n}) : MV {d} {d} := r{x}T.get g")
        out.append("")
    out.append(f"def chi : Fin {nl} → Fin {n} → V := ![" +
               ", ".join(f"fun g => trW (r{x} g)" for x in range(nl)) + "]")
    out.append("")
    for (x, y, z), Bs in sorted(cg.items()):
        for r, B in enumerate(Bs):
            out.append(f"/-- {labels[x]} ⊗ {labels[y]} → {labels[z]}" + (f", r = {r}" if len(Bs) > 1 else "")
                       + f", times {S}. -/")
            if base:
                bx, by, bz = (base["ix"][v] for v in D["cgref"][(x, y, z)])
                rhs = f"TabCertQ.{base['name']}.{cname(bx, by, bz, r, len(Bs))}"
            else:
                rhs = wmat(B, S)
            out.append(f"def {cname(x, y, z, r, len(Bs))} : MV ({dim[x]} * {dim[y]}) {dim[z]} := {rhs}")
    out.append("")
    out.append(f"end {ns}")
    files[f"Tab{name}Data.lean"] = out

    th = [
        f"import LeanFS.Tab{name}Data",
        "",
        "/-!",
        f"# Kernel certificates for the table `{D['src']}`: irreps and couplings (stage B2, generated)",
        "",
        "Generated by `tools/gen_lean_tabq.py`; do not edit. Each fact is a `Bool` check evaluated by",
        "`decide +kernel` and carried to matrices over `Zq` by the soundness lemmas of `TabCertQ`. All matrices are",
        f"the true ones times `{S}`" + ("." if iso else " (the couplings: their unnormalized forms of "
                                         "`tools/exact_double.py`)."),
        "",
        "* `rep_<x>` : the irrep is a unitary homomorphism on `mul`; `chi_orth` : the characters are orthonormal, so the",
        f"  {nl} irreps are irreducible and distinct, and `dim_sq` : they are all of them; `faithful` : one irrep",
        "  separates the elements, so `mul` is the table of a group of matrices.",
    ] + ([
        "* `cg_<x>_<y>_<z>` : the coupling intertwines and is an isometry; `complete_<x>_<y>` : the couplings of",
        "  `x ⊗ y` add up to the identity.",
    ] if iso else [
        "* `cg_<x>_<y>_<z>` : the coupling intertwines (its norms and orthogonality: `TabCol.TabC.orthX`).",
    ]) + ([
        f"* The table is the product of `{base['src']}` with `Cᵢ`: its couplings are those of that table (the data",
        f"  module defines them as the couplings of `TabCertQ.{base['name']}`), so its 6-Γ blocks are those of that",
        "  table, on the same coupling matrices (" + ("`TabCert.D4Star.six_*`, the same numbers over `ℤ[√2, i]`" if base["name"] == "D4StarQ"
                                                  else f"`TabCertQ.{base['name']}.{'six_*' if iso else 'isSix'}`")
        + f"), and so is the pentagon (`TabCertQ.{base['name']}.pentagon`).",
    ] if base else []) + [
        "-/",
        "",
        f"namespace {ns}",
        "",
        "open TabCertQ",
        "",
    ]
    th.append("/-- The words of the elements in the generators `gS`. -/")
    th.append("theorem words : wordCheck mul gE gS gPred gIdx gRk = true := by decide +kernel")
    th.append("")
    k = len(GS)

    def chain(names, sizes):
        """allFrom_append over consecutive ranges, nested to the right, every range explicit."""
        starts = [sum(sizes[:i]) for i in range(len(sizes))]
        t = names[-1]
        for i in range(len(names) - 2, -1, -1):
            rest = sum(sizes[i + 1:])
            t = f"(allFrom_append (a := {sizes[i]}) (b := {rest}) (i := {starts[i]}) {names[i]} {t})"
        return t
    for x in range(nl):
        d = dim[x]
        th.append(f"theorem id_{x} : eqW (r{x} gE) (scW {S} oneW) = true := by decide +kernel")
        rows = max(1, REPWORK // ((k + 1) * 2 * d ** 3))
        names, sizes = [], []
        for i0 in range(0, n, rows):
            cnt = min(rows, n - i0)
            nm = f"rep_{x}_rows_{i0}"
            th.append(f"theorem {nm} : allFrom (repGenRow {S} mul gS r{x}) {cnt} {i0} = true := by decide +kernel")
            names.append(nm)
            sizes.append(cnt)
        th.append(f"theorem rep_{x} : ∀ g h, ({S} : ℤ) • Mof (r{x} (mul g h)) = Mof (r{x} g) * Mof (r{x} h) ∧")
        th.append(f"    Mof (r{x} g) * adj (Mof (r{x} g)) = ({S} : ℤ) ^ 2 • 1 :=")
        th.append(f"  rep_of_gens (by decide) words id_{x} {chain(names, sizes)}")
        th.append("")
    if nl * nl * n <= CHIWORK:
        th.append(f"theorem chi_orth : ∀ x y : Fin {nl}, ∑ g, dq (chi x g) * cj (dq (chi y g)) =")
        th.append(f"    if x = y then (({S2 * n} : ℤ) : Zq) else 0 :=")
        th.append("  chi_of_check (chi := chi) (by decide +kernel)")
    else:
        # many irreps: one declaration per row of the check (LeanFS/TabChiRow.lean), to save memory
        th.insert(0, "import LeanFS.TabChiRow")
        for x in range(nl):
            th.append(f"theorem chi_row_{x} : chiRow {S2 * n} chi ⟨{x}, by decide⟩ = true := by decide +kernel")
        th.append(f"theorem chi_orth : ∀ x y : Fin {nl}, ∑ g, dq (chi x g) * cj (dq (chi y g)) =")
        th.append(f"    if x = y then (({S2 * n} : ℤ) : Zq) else 0 :=")
        th.append("  chi_of_rows (chi := chi) fun x => by")
        th.append("    obtain ⟨x, hx⟩ := x")
        th.append(f"    change x < {nl} at hx")
        th.append("    interval_cases x")
        line = "    exacts ["
        for x in range(nl):
            piece = f"chi_row_{x}" + (", " if x < nl - 1 else "]")
            if len(line) + len(piece) > 118:
                th.append(line.rstrip())
                line = "      "
            line += piece
        th.append(line)
    th.append("")
    th.append(f"theorem dim_sq : {' + '.join(f'{d} ^ 2' for d in dim)} = {n} := by norm_num")
    th.append("")
    def key(M):
        return tuple(tuple(frozenset(v.v.items()) for v in row) for row in M)
    faith = next((x for x in range(nl) if len({key(M) for M in rep[x]}) == n), None)
    if faith is not None:
        th.append(f"/-- Irrep {labels[faith]} separates the elements. -/")
        th.append(f"theorem faithful : ∀ g h, Mof (r{faith} g) = Mof (r{faith} h) → g = h :=")
        th.append(f"  faith_of_check (r := r{faith}) (by decide +kernel)")
    else:
        import itertools
        fs = next((c for k in (2, 3) for c in itertools.combinations(range(nl), k)
                   if len({tuple(key(rep[x][g]) for x in c) for g in range(n)}) == n), None)
        need(fs is not None, "no three irreps separate the elements")
        word = {2: "two", 3: "three"}[len(fs)]
        th.insert(0, "import LeanFS.TabFaith")
        th = [x.replace("`faithful` : one irrep", f"`faithful` : {word} irreps").replace(
            "  separates the elements, so", "  together separate the elements, so") for x in th]
        th.append(f"/-- No irrep is faithful; irreps {', '.join(labels[x] for x in fs)} together separate the elements. -/")
        th.append("theorem faithful : ∀ g h, " + " → ".join(f"Mof (r{x} g) = Mof (r{x} h)" for x in fs) + " → g = h :=")
        th.append(f"  faith{len(fs)}_of_check " + " ".join(f"(r{chr(0x2080 + i + 1)} := r{x})" for i, x in enumerate(fs))
                  + " (by decide +kernel)")
    th.append("")
    for (x, y, z), Bs in sorted(cg.items()):
        names = [cname(x, y, z, r, len(Bs)) for r in range(len(Bs))]
        conds, proofs = [], []
        for c in names:
            conds.append(f"(∀ g, kr (Mof (r{x} g)) (Mof (r{y} g)) * Mof {c} = ({S} : ℤ) • (Mof {c} * Mof (r{z} g)))")
            proofs.append(f"int_of_gens (by decide) words (fun g h => (rep_{x} g h).1) (fun g h => (rep_{y} g h).1)\n"
                          f"      (fun g h => (rep_{z} g h).1) id_{x} id_{y} id_{z} (by decide +kernel)")
        for r, c in enumerate(names):
            for s, c2 in enumerate(names if iso else []):
                conds.append(f"adj (Mof {c}) * Mof {c2} = ({S2 if r == s else 0} : ℤ) • 1")
                proofs.append("adj_mul_of_check (by decide +kernel)")
        th.append(f"theorem cg_{x}_{y}_{z} :")
        th.append("    " + " ∧\n    ".join(conds) + " :=")
        th.append("  ⟨" + ",\n    ".join(proofs) + "⟩" if len(proofs) > 1 else "  " + proofs[0])
    th.append("")
    for x in range(nl if iso else 0):
        for y in range(nl):
            ns_ = [cname(x, y, z, r, len(cg[(x, y, z)])) for z in range(nl) if (x, y, z) in cg
                   for r in range(len(cg[(x, y, z)]))]
            lhs = " + ".join(f"Mof {c} * adj (Mof {c})" for c in ns_)
            w = f"mmW {ns_[0]} (adjW {ns_[0]})"
            for c in ns_[1:]:
                w = f"addW ({w}) (mmW {c} (adjW {c}))"
            th.append(f"theorem complete_{x}_{y} : {lhs} = ({S2} : ℤ) • 1 := by")
            th.append("  simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using")
            th.append(f"    eqW_sound (A := {w}) (B := scW {S2} oneW) (by decide +kernel)")
    th.append("")
    th.append(f"end {ns}")
    files[f"Tab{name}Rep.lean"] = th

    # 6-Gamma, one file per first irrep (split further when long). Each file imports the one before, so that
    # lake builds them one at a time (each takes up to 10 GB; lake runs one job per core otherwise).
    prev = f"Tab{name}Rep"
    for a in range(nl):
        blocks = []
        for s in D["six"]:
            if s["abcd"][0] != a:
                continue
            _, b, c, d = s["abcd"]
            Ls = [f"ltW {cname(a, b, e, r, len(cg[(a, b, e)]))} {cname(e, c, d, q, len(cg[(e, c, d)]))}"
                  for e, r, q in s["left"]]
            Rs = [f"rtW {cname(b, c, f, r, len(cg[(b, c, f)]))} {cname(a, f, d, q, len(cg[(a, f, d)]))}"
                  for f, r, q in s["right"]]
            m = len(Ls)
            if s["real"]:
                first, second, Fm, doc = Ls, Rs, s["F"], []
            else:
                # F[i][j] is the coefficient of L_i in R_j: s R = Fᵀ L, with orthogonal left trees
                first, second = Rs, Ls
                Fm = [[s["F"][i][j] for i in range(m)] for j in range(m)]
                doc = [f"/-- A complex block: the right trees in terms of the left ones, `{S} R j = ∑ i, F i j • L i` "
                       "(the transpose of the table's block). -/"]
            nm = f"six_{a}_{b}_{c}_{d}"
            N3, dd = dim[a] * dim[b] * dim[c], dim[d]
            stmt = [f"theorem {nm} : SixZ (N := {N3}) (d := {dd}) {S}",
                    f"    (fun i => Mof (![{', '.join(first)}] i))",
                    f"    (fun i => Mof (![{', '.join(second)}] i))",
                    f"    (Mof ({wmat(Fm, S)} : MV {m} {m}))"]
            if work(dim, s) <= ROWWORK:
                blocks.append([work(dim, s), doc + stmt[:-1] + [stmt[-1] + " := sixZ_of_check (by decide +kernel)"]])
                continue
            # a large block: one declaration per row (TabSixRow), so that the kernel needs less memory
            rows = [f"theorem {nm}_r{k} : sixRow {S} {nm}_L {nm}_R {nm}_F ⟨{k}, by decide⟩ = true := by decide +kernel"
                    for k in range(m)]
            names = [f"{nm}_r{k}" for k in range(m)]
            tail = ["  sixZ_of_rows (L := " + nm + "_L) (R := " + nm + "_R) (F := " + nm + "_F) " + nm + "_u fun i => by",
                    "    obtain ⟨i, hi⟩ := i", f"    change i < {m} at hi", "    interval_cases i"]
            line = "    exacts ["
            for k, x in enumerate(names):
                piece = x + (", " if k < m - 1 else "]")
                if len(line) + len(piece) > 118:
                    tail.append(line.rstrip())
                    line = "      "
                line += piece
            tail.append(line)
            blocks.append([work(dim, s), [
                f"/-- The trees and the block of `{nm}`, checked row by row (`TabCertQ.sixZ_of_rows`). -/",
                f"def {nm}_L : Fin {m} → MV {N3} {dd} := ![{', '.join(first)}]",
                "",
                f"def {nm}_R : Fin {m} → MV {N3} {dd} := ![{', '.join(second)}]",
                "",
                f"def {nm}_F : MV {m} {m} := {wmat(Fm, S)}",
                "",
                f"theorem {nm}_u : unitCheck {S} {nm}_F = true := by decide +kernel",
                ""] + rows + [""] + doc + stmt[:-1] + [stmt[-1] + " :="] + tail])
        parts, cur, cnt, wk = [], [], 0, 0
        for w, blk in blocks:
            ln = sum(1 + x.count("\n") for x in blk)
            if cur and (cnt + ln > MAXLINES or wk + w > MAXWORK):
                parts.append(cur)
                cur, cnt, wk = [], 0, 0
            cur.append(blk)
            cnt += ln
            wk += w
        if cur:
            parts.append(cur)
        for k, part in enumerate(parts):
            suf = f"{a}" + (chr(ord("a") + k) if len(parts) > 1 else "")
            f6 = [
                f"import LeanFS.{prev}",
                "",
                "/-!",
                f"# Kernel certificates for the table `{D['src']}`: 6-Γ blocks `({labels[a]} b c d)` "
                f"(stage B2, generated)",
                "",
                "Generated by `tools/gen_lean_tabq.py`; do not edit. `six_<a>_<b>_<c>_<d>` : the table's block `F`",
                "recouples the left trees `(ab)c` to the right trees `a(bc)`, is unitary, and the right trees are",
                "orthogonal (`TabCertQ.SixZ`); by `TabCertQ.SixZ.unique` it is the only such matrix. All matrices are",
                f"the true ones times `{S}`. (It imports `{prev}` only so that the modules are built one at a time.)",
                "-/",
                "",
                f"namespace {ns}",
                "",
                "open TabCertQ",
                "",
            ]
            if any(x.startswith("def ") for blk in part for x in blk):
                f6.insert(1, "import LeanFS.TabSixRow")
            for blk in part:
                f6.extend(blk)
            f6.append("")
            f6.append(f"end {ns}")
            files[f"Tab{name}Six{suf}.lean"] = f6
            prev = f"Tab{name}Six{suf}"
    if data_only:
        files = {f"Tab{name}Data.lean": files[f"Tab{name}Data.lean"]}
    written = []
    for fn, lines in files.items():
        txt = for_field("\n".join(lines) + "\n")
        p = os.path.join(outdir, fn)
        with open(p, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(txt)
        written.append((fn, txt.count("\n")))
    return written


def for_field(txt):
    """The text of a module over the selected field: the library TabCert<F> (tools/gen_lean_field.py) in place of
    TabCertQ, and the name of the field. Over Q the text is unchanged."""
    if FIELD == "Q":
        return txt
    import re
    txt = re.sub(r"\bTabCertQ\b", "TabCert" + FIELD, txt)
    txt = re.sub(r"\bTab(Pent|SixRow|ChiRow|Faith)\b", r"Tab\g<1>" + FIELD, txt)
    for k in ("lean", "term"):
        txt = txt.replace(FIELDS["Q"][k], FIELDS[FIELD][k])
    return txt


def field_arg(argv):
    """--field=Q (default), K5 or K8."""
    f = next((a[len("--field="):] for a in argv if a.startswith("--field=")), "Q")
    if f not in FIELDS:
        sys.exit(f"error: unknown field {f}")
    set_field(f)


def attach_base(D, parof, leandir, path):
    """For a parity product G x C_i: the Lean name `parof` of the certified table of G, whose data module
    leandir/Tab<parof>Data.lean gives the scale (the product is stored at the same scale) and must be the table
    "parity_product_of"; the labels of G index its couplings."""
    import re
    bdata = os.path.join(leandir, f"Tab{parof}Data.lean")
    txt = open(bdata, encoding="utf-8").read()
    m = re.search(r"Every matrix is stored times the scale `(\d+)`", txt)
    src = re.search(r"from `tables/lf/([^`]+)`", txt).group(1)
    need(src == D["par"] + ".json", f"{bdata} is the table {src}, not {D['par']}.json")
    S = int(m.group(1))
    need(S % scale_of(D) == 0, f"scale {scale_of(D)} does not divide the scale {S} of {parof}")
    bt_ = L.load(os.path.join(os.path.dirname(path), src))
    D["S"] = S
    D["base"] = dict(name=parof, src=src, ix={r["label"]: i for i, r in enumerate(bt_["irreps"])})


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    path, name = args[0], args[1]
    outdir = args[2] if len(args) > 2 else os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "LeanFS")
    pent = "--no-pentagon" not in sys.argv
    after = next((a[len("--after="):] for a in sys.argv[1:] if a.startswith("--after=")), None)
    parof = next((a[len("--parity-of="):] for a in sys.argv[1:] if a.startswith("--parity-of=")), None)
    field_arg(sys.argv[1:])
    try:
        D = build(path, pentagon_check=pent)
    except Fail as e:
        print("FAIL", e)
        sys.exit(1)
    D["src"] = os.path.basename(path)
    if D["par"] and not parof:
        sys.exit(f"error: {D['src']} is a parity product of {D['par']}: give --parity-of=<Lean name of its table>")
    if parof:
        try:
            attach_base(D, parof, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "LeanFS"), path)
        except Fail as e:
            print("FAIL", e)
            sys.exit(1)
    print(f"{name}: {len(D['labels'])} irreps, {len(D['cg'])} couplings, {len(D['six'])} blocks, "
          f"{D['npent']} pentagon identities, all exact; scale {D.get('S') or scale_of(D)}")
    for fn, k in emit(D, name, outdir, after, data_only="--data-only" in sys.argv):
        print(f"wrote {fn} ({k} lines)")


if __name__ == "__main__":
    main()
