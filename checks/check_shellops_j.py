#!/usr/bin/env python3
"""The tables of operators of the shells j^n, tables/lf/shellops_j*_2.json (relativistic stage, step 4b;
docs/SHELL_ENGINE.md, section 22; generator tools/gen_shellops_j.py, kernel certificates LeanFS/TabOpsJ<2j>2.lean).

1. Direct computation on determinants (orthonormal orbitals, second quantization, no matrix product over the states):
   every operator of the table is built as a sum of strings of a+ and a, with a~_m = (-1)^(j - m) a_(-m) and the
   Clebsch-Gordan coefficients, and applied to the states of the table (those of cfp_j*.json, with all M); every
   matrix element is <k mu J' M'|J M> R with the number of the table, and the term pairs not in the table give 0.
   For j = 7/2 the bra is the state with M = J only (the other M follow from J-; all of them in j = 3/2, 5/2).
2. a+ against the cfp: R = R_cfp / sqrt(2J + 1) exactly (signed squares).
3. CA against U^k and CC against P^J of atomops_j*.json: R sqrt(2J + 1) (-1)^(J - J') = c_k <J||U^k||J'> (Racah's
   reduced element) with one constant c_k = (-1)^(k+1) sqrt(2k + 1) per rank for U^k; R sqrt(2J + 1) = P for the pairs.
4. Quasi-spin (section 22, `jcre_same`): the squares of the reduced elements of a+ obey the factor
   (2j + 1 - 2v - 2k)/(2j + 1 - 2v) between n = v + 2k and n = v below half filling.
5. The exact squares: value_ssq agrees with the decimal value, and its denominator has only primes below 20 (they come
   from 6j symbols and from norms of the states). Fractions guessed from the decimals (the error of contract 1.25 in
   j = 7/2) have other primes.
Controls: a wrong sign of a~ (a~_m = a_(-m)), the factor 1 in item 4 and, for j = 7/2, the guessed fractions must fail.
"""
import json
import math
import os
import random
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
from gen_cfp_f import ann, cre  # noqa: E402
from gen_lean_cfpj import data  # noqa: E402
from gen_shellops_j import cg  # noqa: E402

random.seed(42)
FAIL = []
CONTROL = []


def ok(msg, cond):
    print(("ok   " if cond else "FAIL ") + msg)
    if not cond:
        FAIL.append(msg)


def ssq_val(s):
    f = Fr(s)
    return math.copysign(math.sqrt(abs(f)), f)


class Det:
    """the states of the certificate as orthonormal determinant vectors {det: float}"""

    def __init__(self, e):
        self.e = e
        self.sh, self.S = data(e)
        self.vec = []
        for n, lst in enumerate(self.S):
            vs = []
            for (x, k, w, N) in lst:
                v = {d: float(c) * math.sqrt(self.sh.gram(d)) / math.sqrt(N) for d, c in w.items()}
                vs.append((x, k, v))
            self.vec.append(vs)

    def apply(self, strings, v):
        out = {}
        for coef, ops in strings:
            w = dict(v)
            for kind, t in reversed(ops):
                w = cre(t, w) if kind == "c" else ann(t, w)
                if not w:
                    break
            for d, c in w.items():
                out[d] = out.get(d, 0.0) + coef * c
        return out


def strings(op, e, t, sign_ok=True):
    """the operator component t as [(coef, [(kind, orbital)])], ops applied right to left"""
    if op["kind"] == "C":
        return [(1.0, [("c", t)])]
    if op["kind"] == "A":
        s = (-1) ** t if sign_ok else 1
        return [(float(s), [("a", e - t)])]
    x, y, k = op["x"], op["y"], op["k"]
    sx, sy = spn(x, e), spn(y, e)
    pk = (sx + sy - k) // 2
    out = []
    for ta in range(sx + 1):
        for tb in range(sy + 1):
            g = cg(sx, sy, pk, ta, tb, t)
            if g == 0.0:
                continue
            for c1, o1 in strings(x, e, ta, sign_ok):
                for c2, o2 in strings(y, e, tb, sign_ok):
                    out.append((g * c1 * c2, o1 + o2))
    return out


def spn(op, e):
    return e if op["kind"] in ("C", "A") else op["k"]


def tree(desc, e):
    C, A = {"kind": "C"}, {"kind": "A"}

    def cp(x, y, k):
        return {"kind": "cp", "x": x, "y": y, "k": k}
    k = desc["2k"]
    if desc["op"] == "C":
        return C
    if desc["op"] == "A":
        return A
    if desc["op"] in ("CA", "CC", "AA"):
        a, b = {"CA": (C, A), "CC": (C, C), "AA": (A, A)}[desc["op"]]
        return cp(a, b, k)
    if desc["op"] == "CCA":
        return cp(cp(C, C, desc["inner"][0]), A, k)
    if desc["op"] == "CAA":
        return cp(C, cp(A, A, desc["inner"][0]), k)
    return cp(cp(C, C, desc["inner"][0]), cp(A, A, desc["inner"][1]), k)


def dot(u, v):
    return sum(c * v.get(d, 0.0) for d, c in u.items())


def run_direct(e, t):
    D = Det(e)
    R = {}
    for el in t["elements"]:
        R[(el["o"], tuple(el["bra"]), tuple(el["ket"]))] = ssq_val(el["value_ssq"])
    worst = 0.0
    nel = 0
    ctrl_bad = 0
    for o, desc in enumerate(t["ops"]):
        op = tree(desc, e)
        k = desc["2k"]
        for n in range(e + 2):
            n2 = n + desc["dn"]
            if n2 < 0 or n2 > e + 1:
                continue
            kets = D.vec[n]
            bras = D.vec[n2]
            comp = [strings(op, e, mu) for mu in range(k + 1)]
            for (x, kp, v) in kets:
                if e == 7 and random.random() > 0.35:
                    continue
                for mu in range(k + 1):
                    w = D.apply(comp[mu], v)
                    for (y, kc, u) in bras:
                        if e == 7 and kc != 0:
                            continue
                        val = dot(u, w)
                        r = R.get((o, (n2,) + tuple(y), (n,) + tuple(x)), 0.0)
                        pW = (k + x[1] - y[1]) // 2
                        g = cg(k, x[1], pW, mu, kp, kc) if k + x[1] >= y[1] else 0.0
                        worst = max(worst, abs(val - g * r))
                        nel += 1
            if desc["op"] == "A" and n == 2:
                # control: a~ without its sign
                comp_bad = [strings(op, e, mu, sign_ok=False) for mu in range(k + 1)]
                for (x, kp, v) in kets:
                    for mu in range(k + 1):
                        w = D.apply(comp_bad[mu], v)
                        for (y, kc, u) in bras:
                            r = R.get((o, (n2,) + tuple(y), (n,) + tuple(x)), 0.0)
                            g = cg(k, x[1], (k + x[1] - y[1]) // 2, mu, kp, kc) if k + x[1] >= y[1] else 0.0
                            ctrl_bad = max(ctrl_bad, abs(dot(u, w) - g * r))
    ok(f"j={e}/2 direct: {nel} matrix elements, max diff {worst:.1e}", worst < 1e-9)
    CONTROL.append(ctrl_bad > 1e-3)


def run_cfp(e, t):
    c = json.load(open(os.path.join(ROOT, "tables", "lf", f"cfp_j{e}_2.json"), encoding="utf-8"))
    o = next(i for i, d in enumerate(t["ops"]) if d["op"] == "C")
    mine = {(tuple(el["bra"]), tuple(el["ket"])): Fr(el["value_ssq"]) for el in t["elements"] if el["o"] == o}
    good = True
    cnt = 0
    for r in c["cfp"]:
        bra = (r["n"],) + tuple(r["child"])
        ket = (r["n"] - 1,) + tuple(r["parent"])
        want = Fr(r["value_ssq"]) / (r["child"][1] + 1)
        good &= mine.get((bra, ket), Fr(0)) == want
        cnt += 1
    good &= cnt == len(mine)
    ok(f"j={e}/2 a+ = R_cfp / sqrt(2J+1): {cnt} elements", good)


def run_atomops(e, t):
    a = json.load(open(os.path.join(ROOT, "tables", "lf", f"atomops_j{e}_2.json"), encoding="utf-8"))
    st = a["states"]
    for name, rows in a["operators"].items():
        if name.startswith("U"):
            kind, k, dn = "CA", 2 * int(name[1:]), 0
        else:
            kind, k, dn = "CC", 2 * int(name[1:]), 2
        o = [i for i, d in enumerate(t["ops"]) if d["op"] == kind and d["2k"] == k]
        mine = {(tuple(el["bra"]), tuple(el["ket"])): ssq_val(el["value_ssq"]) for el in t["elements"]
                if o and el["o"] == o[0]}
        ratios = []
        for n, x, y, val, _ in rows:
            nx, ny = (n, n) if dn == 0 else (n, n - 2)
            bx, by = tuple(st[str(nx)][x]), tuple(st[str(ny)][y])
            # Racah's form <J M|T_q|J' M'> = (-1)^(J - M) (J k J'; -M q M') <J||T||J'> against
            # <k q J' M'|J M> R: R sqrt(2J + 1) (-1)^(J - J') = c_k <J||T||J'> for the CA, with c_k for the rank
            sg = (-1) ** ((bx[1] - by[1]) // 2) if dn == 0 else 1
            r = mine.get(((nx,) + bx, (ny,) + by), 0.0)
            ratios.append((r * math.sqrt(bx[1] + 1) * sg, val, bx, by))
            if dn == 0 and x != y:  # the table lists x <= y; the other order by the symmetry
                r2 = mine.get(((ny,) + by, (nx,) + bx), 0.0)
                ratios.append((r2 * math.sqrt(by[1] + 1) * sg, val * sg, by, bx))
        cs = [p / q for p, q, _, _ in ratios if abs(q) > 1e-12]
        zero_ok = all(abs(p) < 1e-9 for p, q, _, _ in ratios if abs(q) <= 1e-12)
        good = bool(cs) and zero_ok and max(cs) - min(cs) < 1e-9 * max(1, abs(cs[0]))
        n_mine = len(mine)
        ok(f"j={e}/2 {kind} 2k={k} against {name}: {len(ratios)} elements, R sqrt(2J+1) = {cs[0] if cs else 0:.6f} "
           f"x table, table has {n_mine}", good)


def run_qs(e, t):
    N = e + 1
    o = next(i for i, d in enumerate(t["ops"]) if d["op"] == "C")
    red = {(el["bra"][0], tuple(el["bra"][1:]), tuple(el["ket"][1:])): Fr(el["value_ssq"])
           for el in t["elements"] if el["o"] == o}
    cnt = 0
    good = True
    ctrl = False
    for (n, child, parent), q in red.items():
        if child[0] == parent[0] + 1 and 2 * n <= N:
            v = parent[0]
            k = (n - 1 - v) // 2
            if k == 0 or (n - 1 - v) % 2:
                continue
            base = red.get((v + 1, child, parent))
            fac = Fr(N - 2 * v - 2 * k, N - 2 * v)
            good &= base is not None and abs(q) == fac * abs(base)
            ctrl |= base is not None and abs(q) != abs(base)
            cnt += 1
    ok(f"j={e}/2 quasi-spin factor of a+ in the table: {cnt} identities", good)
    if cnt:
        CONTROL.append(ctrl)


def smooth(n):
    for p in (2, 3, 5, 7, 11, 13, 17, 19):
        while n % p == 0:
            n //= p
    return n == 1


def run_exact(e, t):
    good = True
    guessed = 0
    for el in t["elements"]:
        f = Fr(el["value_ssq"])
        good &= smooth(f.denominator) and abs(ssq_val(f) - el["value"]) < 1e-12 * max(1.0, abs(el["value"]))
        v = ssq_val(f)
        guessed += not smooth(Fr(v * abs(v)).limit_denominator(10 ** 9).denominator)
    ok(f"j={e}/2 exact squares: {len(t['elements'])} elements", good)
    if e == 7:
        CONTROL.append(guessed > 0)


def main():
    for e in (3, 5, 7):
        t = json.load(open(os.path.join(ROOT, "tables", "lf", f"shellops_j{e}_2.json"), encoding="utf-8"))
        print(f"== j = {e}/2: {len(t['ops'])} operators, {len(t['elements'])} elements")
        run_cfp(e, t)
        run_qs(e, t)
        run_exact(e, t)
        run_atomops(e, t)
        run_direct(e, t)
    print(f"controls (a~ without its sign; the factor 1 for quasi-spin; guessed fractions): {sum(CONTROL)} of {len(CONTROL)} detected")
    if not all(CONTROL):
        FAIL.append("control")
    print(f"FAILURES {len(FAIL)}")
    raise SystemExit(1 if FAIL else 0)


if __name__ == "__main__":
    main()
