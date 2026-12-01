"""Matrices of Klein's `T` on the channels `T2`, `G` (spin 3) and `E2'` (spin 7/2) of I*, with entries in Q(eps),
and the certificates (`linear_combination` coefficients, Bezout inverses) used in `LeanFS/IStarSub.lean`.
Imported by gen_sub.py. Alone: python tools/i2_gen.py <T2|G|E2> [defs | all | <column>]."""
import sys, math
from cyc5 import *


def red(p):
    q, r = divmod_(p, PHI5)
    return r


A = scal(F(-1, 5), [F(0), F(1), F(2), F(-2), F(-1)])
B = scal(F(1, 5), [F(0), F(2), F(-1), F(1), F(-2)])


def pw(p, n):
    r = [F(1)]
    for _ in range(n):
        r = mul(r, p)
    return r


def Tmono(n, k):
    res = {}
    for s in range(n - k + 1):
        for t in range(k + 1):
            c = F(math.comb(n - k, s) * math.comb(k, t) * (-1) ** t)
            i, j = n - k - s + t, s + k - t
            res[s + t] = add(res.get(s + t, []), scal(c, mul(pw(A, i), pw(B, j))))
    return res


def Tpoly(n, v):
    res = {}
    for k, c in v.items():
        for yk, p in Tmono(n, k).items():
            res[yk] = add(res.get(yk, []), scal(c, p))
    return res


def fr(a):
    return f"{a.numerator}" if a.denominator == 1 else f"{a.numerator} / {a.denominator}"


EPS = "ε"


def epoly(p):
    terms = []
    for i, a in enumerate(p):
        if a == 0:
            continue
        mon = "" if i == 0 else (EPS if i == 1 else f"{EPS} ^ {i}")
        if mon == "":
            terms.append(("-" if a < 0 else "+", fr(abs(a))))
        else:
            c = "" if abs(a) == 1 else fr(abs(a)) + " * "
            terms.append(("-" if a < 0 else "+", c + mon))
    if not terms:
        return "0"
    s = ("-" if terms[0][0] == "-" else "") + terms[0][1]
    for sg, t in terms[1:]:
        s += f" {sg} {t}"
    return s


def xmon(n, k):
    parts = []
    if n - k > 0:
        parts.append("x 0" if n - k == 1 else f"x 0 ^ {n - k}")
    if k > 0:
        parts.append("x 1" if k == 1 else f"x 1 ^ {k}")
    return " * ".join(parts)


def cert(n, Bs, i, cs):
    v = Bs[i]
    diff = dict(Tpoly(n, v))
    for j, w in enumerate(Bs):
        for k, c in w.items():
            diff[k] = add(diff.get(k, []), scal(-c, cs[j]))
    terms = []
    for k in sorted(diff):
        q = quotient(diff[k]) if diff[k] else []
        if q:
            terms.append(f"({epoly(q)}) * {xmon(n, k)}")
    return " + ".join(terms) if terms else "0"


def matrix(n, Bs):
    piv = [min(v) for v in Bs]
    M = []
    for v in Bs:
        Tv = {k: red(p) for k, p in Tpoly(n, v).items()}
        M.append([scal(1 / w[piv[j]], Tv.get(piv[j], [])) for j, w in enumerate(Bs)])
    return M  # M[i][j] = coefficient of e_j in T e_i


bases = {
    'T2': (6, [{3: F(1)}, {1: F(3), 6: F(-1)}, {0: F(1), 5: F(3)}]),
    'G': (6, [{2: F(1)}, {4: F(1)}, {1: F(2), 6: F(1)}, {0: F(1), 5: F(-2)}]),
    'E2': (7, [{0: F(1), 5: F(-7)}, {2: F(7), 7: F(1)}]),
}

def wrap(s, ind="    ", width=116):
    out, line = [], ""
    for tok in s.split(" "):
        if len(line) + len(tok) + 1 > width:
            out.append(line)
            line = ind + tok
        else:
            line = (line + " " + tok) if line else tok
    out.append(line)
    return "\n".join(out)


def lean_col(name, n, Bs, i, M, fsum):
    c = cert(n, Bs, i, M[i])
    m = len(Bs)
    mats = {2: "Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons",
            3: "Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons",
            4: "Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, "
               "Matrix.head_cons, Matrix.tail_cons"}[m]
    mons = sorted({k for v in Bs for k in v})
    mvs = ", ".join(f"mv{n}_{k}" for k in mons)
    subc = "sub_C, " if any(c != 1 and (c < 0 or c.denominator != 1) for c in Bs[i].values()) else ""
    l1 = wrap(f"simp only [e{name}, m{name}, {fsum}, {mats}, Submodule.coe_add, Submodule.coe_smul, "
              f"smul_eq_C_mul, {mvs}]", width=114)
    l2 = wrap(f"simp only [map_add, map_sub, map_mul, map_pow, {subc}eval_C, OStar.eval_sub0, OStar.eval_sub1, "
              f"eval_X, t2_00, t2_01, t2_10, t2_11, aT, bT, map_ofNat]", width=114)
    body = f"""lemma T_{name}_{i} : (spinH Istar {n}).op (t2, 1) (e{name} {i}) = ∑ j, m{name} {i} j • e{name} j := by
  apply Subtype.ext
  rw [spinH_lin]
  {l1}
  apply MvPolynomial.funext
  intro x
  {l2}
"""
    body += "  " + wrap(f"linear_combination ({c}) * eps_sum", width=114) + "\n"
    return body.replace("∑", "∑")


def lean_vec(n, v):
    parts = []
    for k, c in sorted(v.items()):
        parts.append(f"mono {n} {k}" if c == 1 else f"({fr(c)} : ℂ) • mono {n} {k}")
    return " + ".join(parts)


if __name__ == "__main__" and len(sys.argv) > 2 and sys.argv[2] == "defs":
    name = sys.argv[1]
    n, Bs = bases[name]
    M = matrix(n, Bs)
    m = len(Bs)
    print(f"noncomputable def e{name} : Fin {m} → V {n} :=\n  ![" + ",\n    ".join(lean_vec(n, v) for v in Bs) + "]")
    print()
    rows = ["![" + ", ".join(f"{epoly(c)}" for c in M[i]) + "]" for i in range(m)]
    print(f"noncomputable def m{name} : Fin {m} → Fin {m} → ℂ :=\n  ![" + ",\n    ".join(rows) + "]")
    sys.exit(0)

if __name__ == "__main__" and len(sys.argv) > 2:
    name = sys.argv[1]
    n, Bs = bases[name]
    M = matrix(n, Bs)
    fs = {2: "Fin.sum_univ_two", 3: "Fin.sum_univ_three", 4: "Fin.sum_univ_four"}[len(Bs)]
    for i in range(len(Bs)):
        if sys.argv[2] == "all" or int(sys.argv[2]) == i:
            print(lean_col(name, n, Bs, i, M, fs))
    sys.exit(0)

if __name__ == "__main__":
    name = sys.argv[1]
    n, Bs = bases[name]
    M = matrix(n, Bs)
    for i in range(len(Bs)):
        print(f"-- column {i}: entries", " ; ".join(epoly(c) for c in M[i]))
        print("  cert:", cert(n, Bs, i, M[i]))
        for j in range(len(Bs)):
            if M[i][j]:
                u, v = bezout(M[i][j])
                print(f"  ne {i}{j}: u = {epoly(u)} ; v = {epoly(v)}")
