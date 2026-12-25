#!/usr/bin/env python3
"""All operators inside an atomic shell j^n (format `leanfs-table/1`, kind "shellops_j"): the reduced elements of the
coupled products of zero to four creation and annihilation operators of the shell, j = 3/2, 5/2, 7/2, between the
states of the certified tables cfp_j*.json (relativistic stage, step 4b; docs/SHELL_ENGINE.md, section 22).
Writes tables/lf/shellops_j<2j>_2.json and, with --lean, the kernel certificates LeanFS/TabOpsJ<2j>2*.lean (data,
checks, theorem).

Convention L (the operator on the LEFT, as in LeanFS `TabOpsJ`):
  * the orbitals are |j m>, m = j - t, t = 0 .. 2j (Condon-Shortley); a+_t creates |j, j - t>.
  * a~ : the tensor of rank j with a~_m = (-1)^(j - m) a_(-m), i.e. a~_t = (-1)^t a_(2j - t).
  * coupled product, A on the left:  (A B)^k_mu = sum <kA muA kB muB | k mu> A_muA B_muB  (Condon-Shortley).
  * the operators ("op", "inner", ranks doubled):
      C     = a+                          rank j
      A     = a~                          rank j
      CA    = (a+ a~)^k
      CC    = (a+ a+)^k                   (k/2 even only; the others vanish)
      AA    = (a~ a~)^k
      CCA   = ((a+ a+)^k1 a~)^k
      CAA   = (a+ (a~ a~)^k1)^k
      CCAA  = ((a+ a+)^k1 (a~ a~)^k2)^k
    (operators that vanish identically are left out).
  * reduced element R ("value") between the states [n, v, 2J] of the shell:
      <J M| T_mu |J' M'> = <k mu J' M' | J M> R.
    All numbers are real. For a+ this is R = R_cfp / sqrt(2J + 1), R_cfp the number of cfp_j*.json.
  * the states are those of cfp_j*.json: |v J M> = J-^(J - M) applied to the state with M = J, normalized.
Checked at generation: the Wigner-Eckart form on every component (all M); the exact signed squares come from the 6j
formula for the products and agree with these numbers.
checks/check_shellops_j.py compares with a direct computation on determinants, with atomops_j*.json and with the
quasi-spin factors of section 22. The kernel certificate checks a+ and a~ on the states (LeanFS/TabOpsJ.lean) and
every product from the reduced elements of its factors, with 6j symbols (LeanFS/TabOpsJ6.lean), exactly.
Usage: python tools/gen_shellops_j.py [--lean] [3 5 7]
"""
import math
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import lftab as L  # noqa: E402
from gen_cfp_f import cre, cg2  # noqa: E402
from gen_lean_cfpj import data, tree, wrap  # noqa: E402

TOL = 1e-10


def cg(n1, n2, p, a, b, q):
    """<j1 m1 j2 m2|J M> with the arguments of RacahGeneral.cg (doubled spins; a = j1 - m1, ... counts)."""
    if a + b != p + q:
        return 0.0
    J = n1 + n2 - 2 * p
    if J < 0 or q > J or a > n1 or b > n2:
        return 0.0
    m1, m2, M = n1 - 2 * a, n2 - 2 * b, J - 2 * q
    sq, s = cg2(n1, m1, n2, m2, J, M)
    return s * math.sqrt(sq)


class Op:
    def __init__(self, kind, x=None, y=None, k=0, desc=None):
        self.kind, self.x, self.y, self.k, self.desc = kind, x, y, k, desc

    def spn(self, e):
        return {"I": 0, "C": e, "A": e}.get(self.kind, self.k)

    def tgt(self, n):
        if self.kind == "I":
            return n
        if self.kind == "C":
            return n + 1
        if self.kind == "A":
            return max(n - 1, 0)
        return self.x.tgt(self.y.tgt(n))

    def lean(self):
        if self.kind in ("I", "C", "A"):
            return "." + self.kind
        return f"(.cp {self.x.lean()} {self.y.lean()} {self.k})"

    def key(self):
        if self.kind in ("I", "C", "A"):
            return self.kind
        return (self.x.key(), self.y.key(), self.k)


class Shell:
    def __init__(self, e):
        self.e = e
        self.m = e + 1
        self.sh, self.S = data(e)
        self.dims = [len(x) for x in self.S]
        self.N = [[int(x[3]) for x in self.S[n]] for n in range(self.m + 1)]
        self.B = self.sh.B
        # terms: the multiplets in the order of the states
        self.tm, self.terms = [], []
        for n in range(self.m + 1):
            ids, lst = [], []
            for (x, k, _, _) in self.S[n]:
                if not lst or lst[-1] != x or k == 0:
                    if k == 0:
                        lst.append(x)
                ids.append(len(lst) - 1)
            self.tm.append(ids)
            self.terms.append(lst)
        self.J = [[x[0][1] for x in self.S[n]] for n in range(self.m + 1)]
        self.k = [[x[1] for x in self.S[n]] for n in range(self.m + 1)]
        # the integers of the creation operators, as in the certificate
        self.a = {}
        for n in range(self.m):
            for u in range(self.m):
                for p, (x0, k0, w0, _) in enumerate(self.S[n]):
                    z = cre(u, w0)
                    for c, (x, k, w, _) in enumerate(self.S[n + 1]):
                        v = self.sh.dot(w, z)
                        if v:
                            assert v.denominator == 1
                            self.a[(n, u, c, p)] = int(v)
        self.memo = {}

    def dim(self, n):
        return self.dims[n] if 0 <= n < len(self.dims) else 0

    def creA(self, n, u, c, p):
        a = self.a.get((n, u, c, p), 0)
        if not a:
            return 0.0
        return a / math.sqrt(self.N[n + 1][c] * self.B[u] * self.N[n][p])

    def mat(self, op, t, n):
        """{c: {p: value}} of component t from n electrons (the semantics of TabOpsJ.Ctx.rows)."""
        key = (op.key(), t, n)
        if key in self.memo:
            return self.memo[key]
        out = {}
        e = self.e
        if op.kind == "I":
            out = {c: {c: 1.0} for c in range(self.dim(n))}
        elif op.kind == "C":
            for c in range(self.dim(n + 1)):
                for p in range(self.dim(n)):
                    v = self.creA(n, t, c, p)
                    if v:
                        out.setdefault(c, {})[p] = v
        elif op.kind == "A":
            if n >= 1:
                sg = (-1) ** t
                for c in range(self.dim(n - 1)):
                    for p in range(self.dim(n)):
                        v = self.creA(n - 1, e - t, p, c)
                        if v:
                            out.setdefault(c, {})[p] = sg * v
        else:
            x, y = op.x, op.y
            sx, sy = x.spn(e), y.spn(e)
            pk = (sx + sy - op.k) // 2
            for ta in range(sx + 1):
                for tb in range(sy + 1):
                    g = cg(sx, sy, pk, ta, tb, t)
                    if g == 0.0:
                        continue
                    Y = self.mat(y, tb, n)
                    X = self.mat(x, ta, y.tgt(n))
                    for c, row in X.items():
                        for r, xv in row.items():
                            for p, yv in Y.get(r, {}).items():
                                d = out.setdefault(c, {})
                                d[p] = d.get(p, 0.0) + g * xv * yv
        self.memo[key] = out
        return out


def operators(e):
    C, A = Op("C"), Op("A")
    out = [({"op": "C", "inner": [], "2k": e, "dn": 1}, C), ({"op": "A", "inner": [], "2k": e, "dn": -1}, A)]
    pairs = {}
    for name, X, Y, dn in (("CA", C, A, 0), ("CC", C, C, 2), ("AA", A, A, -2)):
        pairs[name] = []
        for k in range(0, 2 * e + 1, 2):
            T = Op("cp", X, Y, k)
            pairs[name].append((k, T))
            out.append(({"op": name, "inner": [], "2k": k, "dn": dn}, T))
    for k1, T1 in pairs["CC"]:
        for k in range(abs(k1 - e), k1 + e + 1, 2):
            out.append(({"op": "CCA", "inner": [k1], "2k": k, "dn": 1}, Op("cp", T1, A, k)))
    for k1, T1 in pairs["AA"]:
        for k in range(abs(k1 - e), k1 + e + 1, 2):
            out.append(({"op": "CAA", "inner": [k1], "2k": k, "dn": -1}, Op("cp", C, T1, k)))
    for k1, T1 in pairs["CC"]:
        for k2, T2 in pairs["AA"]:
            for k in range(abs(k1 - k2), k1 + k2 + 1, 2):
                out.append(({"op": "CCAA", "inner": [k1, k2], "2k": k, "dn": 0}, Op("cp", T1, T2, k)))
    return out


def reduce(sh, op):
    """{(n', j', n, j): R} over the n of the certificate (Lean's tgt), checking the Wigner-Eckart form."""
    e = sh.e
    k = op.spn(e)
    R = {}
    worst = 0.0
    for n in range(sh.m + 1):
        n2 = op.tgt(n)
        if sh.dim(n2) == 0:
            continue
        mats = [sh.mat(op, t, n) for t in range(k + 1)]
        for j2 in range(len(sh.terms[n2])):
            for j in range(len(sh.terms[n])):
                vals = []
                for t in range(k + 1):
                    for c in range(sh.dim(n2)):
                        if sh.tm[n2][c] != j2:
                            continue
                        for p in range(sh.dim(n)):
                            if sh.tm[n][p] != j:
                                continue
                            v = mats[t].get(c, {}).get(p, 0.0)
                            pW = (k + sh.J[n][p] - sh.J[n2][c]) // 2
                            g = cg(k, sh.J[n][p], pW, t, sh.k[n][p], sh.k[n2][c]) \
                                if k + sh.J[n][p] >= sh.J[n2][c] else 0.0
                            vals.append((v, g))
                gs = [v / g for v, g in vals if abs(g) > 1e-9]
                r = max(gs, key=abs) if gs else 0.0
                err = max((abs(v - g * r) for v, g in vals), default=0.0)
                worst = max(worst, err)
                assert err < 1e-9, (e, op.key(), n, j2, j, err)
                if abs(r) > TOL:
                    R[(n2, j2, n, j)] = r
    return R, worst


def fac(n):
    return math.factorial(n)


def recoup(e1, e2, k, z0, z1, z):
    """(-1)^((e1+e2+z0+z)/2) sqrt((k+1)(z1+1)) {e1 e2 k; z0 z z1} as an exact signed square (Racah's formula)"""
    tris = [(e1, e2, k), (e1, z, z1), (z0, e2, z1), (z0, z, k)]
    r = Fr((k + 1) * (z1 + 1))
    for x, y, w in tris:
        if x + y < w or x + w < y or y + w < x or (x + y + w) % 2:
            return Fr(0)
        r *= Fr(fac((x + y - w) // 2) * fac((x + w - y) // 2) * fac((y + w - x) // 2), fac((x + y + w) // 2 + 1))
    lo = [sum(t) // 2 for t in tris]
    up = [(e1 + e2 + z0 + z) // 2, (e2 + k + z + z1) // 2, (e1 + k + z0 + z1) // 2]
    q = Fr(0)
    for t in range(max(lo), min(up) + 1):
        d = 1
        for x in lo:
            d *= fac(t - x)
        for x in up:
            d *= fac(x - t)
        q += Fr((-1) ** t * fac(t + 1), d)
    q *= (-1) ** up[0]
    return q * abs(q) * r


def add_ssq(xs):
    """The signed square of the sum of the numbers with the signed squares xs, all multiples of one square root."""
    xs = [x for x in xs if x]
    if not xs:
        return Fr(0)
    x0 = abs(xs[0])
    c = Fr(0)
    for x in xs:
        y = abs(x) / x0
        n, d = math.isqrt(y.numerator), math.isqrt(y.denominator)
        assert n * n == y.numerator and d * d == y.denominator, ("not one square root", xs)
        c += Fr(n if x > 0 else -n, d)
    return c * abs(c) * x0


def exact(sh, ops):
    """The exact signed squares of the reduced elements: a+, a~ from their small fractions (the kernel checks them on the
    states), a product (x y)^k from its factors by the 6j formula of LeanFS/TabOpsJ6.lean; compared with the numbers."""
    e = sh.e
    index = {op.key(): i for i, (_, op, _) in enumerate(ops)}
    out = []
    for desc, op, R in ops:
        E = {}
        if op.kind in ("C", "A"):
            for q, r in R.items():
                s = L.ssq(r, maxden=10000)
                assert s is not None, (desc, q, r)
                E[q] = Fr(s)
        else:
            X, Y = out[index[op.x.key()]], out[index[op.y.key()]]
            for n in range(sh.m + 1):
                nq = n + ops[index[op.y.key()]][0]["dn"]
                n2 = n + desc["dn"]
                if not (0 <= nq <= sh.m and 0 <= n2 <= sh.m):
                    continue
                for j2, t2 in enumerate(sh.terms[n2]):
                    for j, t in enumerate(sh.terms[n]):
                        if not abs(op.k - t[1]) <= t2[1] <= op.k + t[1]:
                            continue
                        v = add_ssq([X[n2, j2, nq, q] * abs(Y[nq, q, n, j]) * (1 if Y[nq, q, n, j] > 0 else -1) *
                                     recoup(op.x.spn(e), op.y.spn(e), op.k, t[1], tq[1], t2[1])
                                     for q, tq in enumerate(sh.terms[nq])
                                     if (n2, j2, nq, q) in X and (nq, q, n, j) in Y])
                        if v:
                            E[n2, j2, n, j] = v
        assert set(E) == set(R), (desc, set(E) ^ set(R))
        for q, v in E.items():
            assert abs(math.copysign(math.sqrt(abs(v)), v) - R[q]) < 1e-9, (desc, q, v, R[q])
        out.append(E)
    return out


def build(e):
    sh = Shell(e)
    ops = []
    worst = 0.0
    for desc, op in operators(e):
        R, w = reduce(sh, op)
        worst = max(worst, w)
        genuine = {k_: v for k_, v in R.items() if k_[0] == k_[2] + desc["dn"]}
        assert genuine == R, ("an element at a truncated number of electrons", e, desc)
        if not R:
            continue
        ops.append((desc, op, R))
    ex = exact(sh, ops)
    elements = [{"o": o, "bra": [n2] + list(sh.terms[n2][j2]), "ket": [n] + list(sh.terms[n][j]),
                 "value": round(r, 13), "value_ssq": str(ex[o][n2, j2, n, j])}
                for o, (_, _, R) in enumerate(ops) for (n2, j2, n, j), r in sorted(R.items())]
    ops = [(d, op, ex[o]) for o, (d, op, _) in enumerate(ops)]
    st = {str(n): [list(x) for x in sh.terms[n]] for n in range(sh.m + 1)}
    t = {"format": L.FORMAT, "kind": "shellops_j", "name": f"j = {e}/2 shell operators",
         "description": f"reduced elements of the coupled products of up to four creation and annihilation operators "
                        f"inside the shell ({e}/2)^n (n = 0..{e + 1}); operator on the left",
         "convention": __doc__.split("Checked at generation:")[0].strip(),
         "generator": "tools/gen_shellops_j.py", "contract": L.CONTRACT,
         "lean": ["TabOpsJ", f"TabOpsJ{e}2", f"TabShJ{e}2", "JShellQS"],
         "shell": {"group": "SU(2)", "j": f"{e}/2", "cfp": f"cfp_j{e}_2.json"},
         "labels": ["v", "2J"], "states": st,
         "ops": [d for d, _, _ in ops], "elements": elements,
         "checks": {"reconstruction_max_error": worst}}
    return sh, ops, t


def rs_lit(s):
    """the signed square p/q as [(sign, q, p q)] = (sign / q) sqrt(p q)"""
    f = Fr(s)
    sg = 1 if f >= 0 else -1
    f = abs(f)
    return f"[({sg}, {f.denominator}, {f.numerator * f.denominator})]"


CHUNK = {3: 40, 5: 70, 7: 12}


def write(name, text):
    path = os.path.join(ROOT, "LeanFS", f"{name}.lean")
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    return path


def lean(e, sh, ops):
    """LeanFS/TabOpsJ<e>2Data.lean (the data), TabOpsJ<e>2Chk<i>.lean (the checks, chained so that lake builds them
    one after the other), TabOpsJ<e>2.lean (the theorem)."""
    base = f"TabOpsJ{e}2"
    ns = f"TabOpsJ.J{e}2"
    head = f"""set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
"""
    o = [f"""import LeanFS.TabOpsJ6
import LeanFS.TabShJ{e}2

/-!
# Data of the certificate of `shellops_j{e}_2.json` (generated)

Generated by `tools/gen_shellops_j.py --lean`; do not edit. The shell `j = {e}/2`, the states of `TabShJ{e}2`.
`tmL<n>` : the term of every state; `TL` : the terms (the first state, `2J`) of every number of electrons, checked by
`mulOK`; `op<o>` : the operators of the table; `R<o>` : their reduced elements, for every number of electrons the rows
(the terms after the operator) of `[(n, d, r)]`, the number `(n / d) √r`; `[]` is zero. The checks are in `{base}Chk<i>`, the theorem in `{base}`.
-/

namespace {ns}

open TabOpsJ TabShellJ TabCertQ

{head}
/-- The data. -/
def X : Ctx := ⟨TabShellJ.J{e}2.T⟩

theorem good : X.Good :=
  ⟨TabShellJ.J{e}2.rel, JShell.cfp TabShellJ.J{e}2.rel TabShellJ.J{e}2.orb_ok TabShellJ.J{e}2.zero_ok
    TabShellJ.J{e}2.L_out, by decide⟩
"""]
    for n in range(sh.m + 1):
        o.append(f"/-- The terms of the states of {n} electrons. -/")
        o.append(f"def tmL{n} : BT ℕ :=")
        o.append(wrap(tree(sh.tm[n], str)) + "\n")
    cases = "\n".join(f"  | {n} => tmL{n}.get p" for n in range(sh.m + 1))
    o.append(f"/-- The term of a state. -/\ndef tm (n p : ℕ) : ℕ := match n with\n{cases}\n  | _ => 0\n")
    index = {op.key(): i for i, (_, op, _) in enumerate(ops)}
    tl = []
    for n in range(sh.m + 1):
        row = []
        for j, x in enumerate(sh.terms[n]):
            ps = [p for p, i in enumerate(sh.tm[n]) if i == j]
            assert ps == list(range(ps[0], ps[0] + x[1] + 1)) and [sh.k[n][p] for p in ps] == list(range(x[1] + 1))
            row.append(f"({ps[0]}, {x[1]})")
        tl.append("[" + ", ".join(row) + "]")
    o.append("/-- The terms of every number of electrons: the first state, `2J`. -/\ndef TL : Terms :=")
    o.append(wrap("[" + ", ".join(tl) + "]") + "\n")
    for i, (desc, op, R) in enumerate(ops):
        tab = []
        for n in range(sh.m + 1):
            n2 = n + desc["dn"]
            if not 0 <= n2 <= sh.m or not any(q[2] == n for q in R):
                tab.append("[]")
                continue
            tab.append("[" + ", ".join("[" + ", ".join(
                rs_lit(R[n2, j2, n, j]) if (n2, j2, n, j) in R else "[]"
                for j in range(len(sh.terms[n]))) + "]" for j2 in range(len(sh.terms[n2]))) + "]")
        o.append(f"/-- Operator {i}: {desc['op']} {desc['inner']} 2k = {desc['2k']}. -/")
        lit = f".cp op{index[op.x.key()]} op{index[op.y.key()]} {op.k}" if op.kind not in ("C", "A") else op.lean()
        o.append(f"def op{i} : Op := {lit}\n")
        o.append("/-- Its reduced elements. -/")
        o.append(f"def R{i} : List (List (List (List RI.I3))) :=")
        o.append(wrap("[" + ", ".join(tab) + "]") + "\n")
    o.append("/-- The reduced elements of the table. -/\ndef RL : BT (List (List (List (List RI.I3)))) :=")
    o.append(wrap(tree(list(range(len(ops))), lambda i: f"R{i}")) + "\n")
    o.append("""/-- The reduced elements of the operator `o` from `n` electrons. -/
def Dt : Ctx.Data := fun o n => (RL.get o).getD n []

/-- The numbers of the table. -/
def W : Ctx.Wig := ⟨tm, Dt.Rv⟩

theorem hW : W.Rv = Dt.Rv := rfl

/-- The operators of the table. -/
def op (o : ℕ) : Op := match o with""")
    o.append("\n".join(f"  | {i} => op{i}" for i in range(len(ops))) + "\n  | _ => .I\n")
    o.append(f"/-- The number of operators of the table. -/\ndef nops : ℕ := {len(ops)}\n\nend {ns}\n")
    paths = [write(f"{base}Data", "\n".join(o))]

    def holds(i):
        op = ops[i][1]
        if op.kind in ("C", "A"):
            return (f"theorem c{i} : X.dirI tm Dt {i} op{i} = true := by decide +kernel\n\n"
                    f"theorem h{i} : X.Holds W {i} op{i} := Ctx.holds_dirI good hW c{i}")
        ox, oy = index[op.x.key()], index[op.y.key()]
        assert ox < i and oy < i, (i, ox, oy)
        return (f"theorem c{i} : X.recI Dt TL {i} {ox} {oy} op{ox} op{oy} {op.k} = true := by decide +kernel\n\n"
                f"theorem h{i} : X.Holds W {i} op{i} := Ctx.holds_recI good hW mul h{ox} h{oy} c{i}")

    size = CHUNK[e]
    chunks = [list(range(a, min(a + size, len(ops)))) for a in range(0, len(ops), size)]
    prev = f"{base}Data"
    for c, idx in enumerate(chunks):
        body = "\n\n".join(holds(i) for i in idx)
        if c == 0:
            body = ("/-- The states are complete multiplets of the terms `TL`. -/\n"
                    "theorem mul : X.mulOK W TL = true := by decide +kernel\n\n") + body
        txt = f"""import LeanFS.{prev}

/-! Checks {idx[0]} .. {idx[-1]} of the certificate of `shellops_j{e}_2.json` (generated by
`tools/gen_shellops_j.py --lean`; do not edit): `a⁺`, `ã` checked on the states (`TabOpsJ.Ctx.dirI`), the products
from the reduced elements of their factors (`TabOpsJ.Ctx.recI`, `TabOpsJ.Ctx.holds_recI`), by the kernel. -/

namespace {ns}

open TabOpsJ

{head}
{body}

end {ns}
"""
        paths.append(write(f"{base}Chk{c}", txt))
        prev = f"{base}Chk{c}"
    cases = "\n".join(f"  · exact h{i}" for i in range(len(ops)))
    txt = f"""import LeanFS.{prev}

/-!
# Kernel certificate of the table of operators `shellops_j{e}_2.json` (generated)

Generated by `tools/gen_shellops_j.py --lean`; do not edit. The data are in `{base}Data`, the checks of the
{len(ops)} operators in `{base}Chk0` … `{base}Chk{len(chunks) - 1}`.
* **`main`** : on every Fock space, every component of every operator of the table has, between the states of the
  certified table of cfp, the matrix elements `⟨k μ J' M'|J M⟩ R` with the numbers of the table (`TabOpsJ.Ctx.Holds`;
  `a⁺`, `ã` by `TabOpsJ.Ctx.holds_dirI`, the products by `TabOpsJ.Ctx.holds_recI` from their factors).
-/

namespace {ns}

open TabOpsJ

theorem holdsAll : ∀ o : Fin nops, X.Holds W o (op o) := by
  intro o
  fin_cases o
{cases}

/-- **The table is right**: on every Fock space, every component `t` (`μ = k/2 - t`) of every operator `op o`
of the table has between the states `Ψ` of the certified table of cfp the matrix elements `⟨k μ J' M'|J M⟩ R`, `R` the
number of the table (`Dt`). -/
theorem main (o : Fin nops) {{F : Type}} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (S : CfpCar.Fock F (Fin (X.T.e + 1))) {{t : ℕ}} (ht : t < (op o).spn X.T.e + 1) (n : ℕ)
    (c : Fin (X.T.dim ((op o).tgt n))) (p : Fin (X.T.dim n)) :
    inner ℂ (X.Ψ S ((op o).tgt n) c) (X.opF S (op o) t (X.Ψ S n p)) = X.weC W o (op o) t n c p :=
  holdsAll o S ht n c p

end {ns}
"""
    paths.append(write(base, txt))
    return paths


def main(args):
    want_lean = "--lean" in args
    es = [int(a) for a in args if a.isdigit()] or [3, 5, 7]
    for e in es:
        sh, ops, t = build(e)
        path = os.path.join(ROOT, "tables", "lf", f"shellops_j{e}_2.json")
        L.dump(t, path)
        print(f"j={e}/2: {len(t['ops'])} operators, {len(t['elements'])} reduced elements, error "
              f"{t['checks']['reconstruction_max_error']:.1e} -> {os.path.relpath(path, ROOT)}", flush=True)
        if want_lean:
            for q in lean(e, sh, ops):
                print("  ->", os.path.relpath(q, ROOT))


if __name__ == "__main__":
    main(sys.argv[1:])
