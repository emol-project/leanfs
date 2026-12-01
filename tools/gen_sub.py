"""Assemble LeanFS/IStarSub.lean: the head (hand-written, sub_head.lean) and the generated channel blocks.
Usage: python tools/gen_sub.py <output>. The `simp?` calls in the output are then replaced by Lean's suggestions
(harvest.py) and unused simp arguments removed (unused.py); see tools/README.md."""
import os
import sys
from i2_gen import *

OUT = sys.argv[1]

CH = {
    'T2': dict(label="T₂", desc="`x³y³`, `3x⁵y - y⁶`, `x⁶ + 3xy⁵` in spin `3`"),
    'G': dict(label="G", desc="`x⁴y²`, `x²y⁴`, `2x⁵y + y⁶`, `x⁶ - 2xy⁵` in spin `3`"),
    'E2': dict(label="E₂′", desc="`x⁷ - 7x²y⁵`, `7x⁵y² + y⁷` in spin `7/2`"),
}
FS = {2: "Fin.sum_univ_two", 3: "Fin.sum_univ_three", 4: "Fin.sum_univ_four"}
MATS = {2: "Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons",
        3: "Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons",
        4: "Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, "
           "Matrix.head_cons, Matrix.tail_cons"}


def ab_expand(n, v):
    """T v = sum_j a^(n-j) b^j * P_j(x, y): returns {j: {k: int}} (k = y-degree)."""
    C = {}
    for k, c in v.items():
        for s in range(n - k + 1):
            for t in range(k + 1):
                coef = c * math.comb(n - k, s) * math.comb(k, t) * (-1) ** t
                j = s + k - t
                yk = s + t
                C.setdefault(j, {})
                C[j][yk] = C[j].get(yk, 0) + coef
    return C


def rab(n, j):
    return red(mul(pw(A, n - j), pw(B, j)))


def xpoly(n, P):
    s = ""
    for k in sorted(P):
        c = P[k]
        if c == 0:
            continue
        mon = xmon(n, k)
        a = abs(c)
        body = mon if a == 1 else f"{fr(F(a))} * {mon}"
        if s:
            s += (" - " if c < 0 else " + ") + body
        else:
            s = ("-" if c < 0 else "") + body
    return s


def abcert(n, Bs, i, Mi):
    C = ab_expand(n, Bs[i])
    lhs, rhs = {}, {}
    for j, P in C.items():
        for k, c in P.items():
            lhs[k] = add(lhs.get(k, []), scal(F(c), rab(n, j)))
    for jj, w in enumerate(Bs):
        for k, c in w.items():
            rhs[k] = add(rhs.get(k, []), scal(c, Mi[jj]))
    for k in set(lhs) | set(rhs):
        assert trim(add(lhs.get(k, []), scal(-1, rhs.get(k, [])))) == [], ("not reduced", n, i, k)
    parts = []
    for j in sorted(C):
        P = {k: c for k, c in C[j].items() if c}
        if P:
            parts.append(f"({xpoly(n, P)}) * ab{n}_{j}")
    return " + ".join(parts)


def ab_lemmas(n):
    o = []
    for j in range(n + 1):
        r = rab(n, j)
        raw = mul(pw(A, n - j), pw(B, j))
        q = quotient(add(raw, scal(-1, r)))
        am = "" if n - j == 0 else ("aT" if n - j == 1 else f"aT ^ {n - j}")
        bm = "" if j == 0 else ("bT" if j == 1 else f"bT ^ {j}")
        lhs = " * ".join(x for x in [am, bm] if x)
        o.append(f"lemma ab{n}_{j} : {lhs} = {epoly(r)} := by")
        o.append("  rw [" + ", ".join(x for x, d in [("aT", n - j), ("bT", j)] if d) + "]")
        o.append("  " + wrap(f"linear_combination ({epoly(q)}) * eps_sum", ind="    ", width=114))
    return "\n".join(o)


def weight(n, k):
    return (3 * (n - k) + 12 * k) % 5


def term(n, k, c):
    return f"mono {n} {k}" if c == 1 else f"({fr(c)} : ℂ) • mono {n} {k}"


def vec(n, v):
    return " + ".join(term(n, k, c) for k, c in sorted(v.items()))


def tr_image(n, v, Bs):
    """T (x^(n-k) y^k) = (-1)^k x^k y^(n-k): find j, s with T v = s e_j."""
    img = {n - k: c * (-1) ** k for k, c in v.items()}
    for j, w in enumerate(Bs):
        if set(w) == set(img):
            k0 = next(iter(w))
            s = img[k0] / w[k0]
            if all(img[k] == s * w[k] for k in w):
                return j, s
    raise ValueError("no image")


def block(name):
    n, Bs = bases[name]
    m = len(Bs)
    M = matrix(n, Bs)
    lab = CH[name]['label']
    mons = sorted({k for v in Bs for k in v})
    mvs = ", ".join(f"mv{n}_{k}" for k in mons)
    ws = [weight(n, min(v)) for v in Bs]
    for v, w in zip(Bs, ws):
        assert all(weight(n, k) == w for k in v)
    o = []
    o.append(f"/-! ### The channel `{lab}`: {CH[name]['desc']} -/\n")
    o.append(f"/-- The basis of `{lab}`. -/")
    o.append(f"noncomputable def e{name} : Fin {m} → V {n} :=\n  ![" + ",\n    ".join(vec(n, v) for v in Bs) + "]\n")
    o.append(f"/-- The `S5`-weights of the basis of `{lab}`. -/")
    o.append(f"def w{name} : Fin {m} → Fin 5 := ![{', '.join(map(str, ws))}]\n")
    o.append(f"/-- **The matrix of `T` on `{lab}`**: `T (e{name} i) = ∑ j, m{name} i j • e{name} j`. -/")
    rows = []
    for i in range(m):
        rows.append(wrap("![" + ", ".join(epoly(c) for c in M[i]) + "]", ind="      ", width=114))
    o.append(f"noncomputable def m{name} : Fin {m} → Fin {m} → ℂ :=\n  ![" + ",\n    ".join(rows) + "]\n")
    # S5
    o.append(f"lemma S_{name} : ∀ i, (spinH Istar {n}).op (s5, 1) (e{name} i) = ε ^ (w{name} i : ℕ) • e{name} i := by")
    o.append("  intro i\n  fin_cases i")
    for v, w in zip(Bs, ws):
        ks = sorted(v)
        if len(ks) == 1 and v[ks[0]] == 1:
            o.append(f"  · exact S5_m1 (n := {n}) {ks[0]} {w} rfl")
        else:
            o.append("  · " + wrap(f"show (spinH Istar {n}).op (s5, 1) ({vec(n, v)}) = ε ^ {w} • ({vec(n, v)})",
                                   ind="      ", width=112))
            rws = []
            for k in ks:
                rws.append(f"S5_m1 (n := {n}) {k} {w} rfl" if v[k] == 1 else f"S5_mn (n := {n}) {k} {w} rfl")
            o.append("    " + wrap(f"rw [{'map_add, ' * (len(ks) - 1)}{', '.join(rws)}, smul_add]", ind="      ",
                                    width=112))
    o.append("")
    # time reversal
    imgs = [tr_image(n, v, Bs) for v in Bs]
    o.append(f"/-- Time reversal on the basis of `{lab}`: `e{name} i ↦ s{name} i • e{name} (r{name} i)`. -/")
    o.append(f"def r{name} : Fin {m} → Fin {m} := ![{', '.join(str(j) for j, s in imgs)}]")
    o.append(f"noncomputable def s{name} : Fin {m} → ℂ := ![{', '.join(fr(s) for j, s in imgs)}]\n")
    for i, (j, s) in enumerate(imgs):
        o.append(f"lemma TR_{name}_{i} : (spinH Istar {n}).op (1, Multiplicative.ofAdd 1) (e{name} {i}) = "
                 f"({fr(s)} : ℂ) • e{name} {j} := by")
        o.append("  apply Subtype.ext\n  rw [spinH_T, spin_op, act_tr]")
        o.append("  " + wrap(f"simp? [e{name}, Submodule.coe_add, Submodule.coe_smul, smul_eq_C_mul, "
                            f"{mvs}, map_add, map_mul, map_pow, map_neg, OStar.T_X0, OStar.T_X1, T_C, map_ofNat, "
                            f"map_one]", ind="    ", width=114))
        o.append("  ring\n")
    o.append(f"lemma TR_{name} : ∀ i, (spinH Istar {n}).op (1, Multiplicative.ofAdd 1) (e{name} i) = "
             f"s{name} i • e{name} (r{name} i) := by")
    o.append("  intro i\n  fin_cases i")
    o.append(f"  exacts [{', '.join(f'TR_{name}_{i}' for i in range(m))}]\n")
    # T matrix
    for i in range(m):
        o.append(f"lemma T_{name}_{i} : (spinH Istar {n}).op (t2, 1) (e{name} {i}) = ∑ j, m{name} {i} j • e{name} j := by")
        o.append("  apply Subtype.ext\n  rw [spinH_lin]")
        o.append("  " + wrap(f"simp? [e{name}, m{name}, {FS[m]}, {MATS[m]}, Submodule.coe_add, Submodule.coe_smul, "
                            f"smul_eq_C_mul, {mvs}]", ind="    ", width=114))
        o.append("  apply MvPolynomial.funext\n  intro x")
        o.append("  " + wrap("simp? [map_add, map_sub, map_mul, map_pow, sub_C, eval_C, OStar.eval_sub0, "
                            "OStar.eval_sub1, eval_X, t2_00, t2_01, t2_10, t2_11, map_ofNat]",
                            ind="    ", width=114))
        o.append("  " + wrap(f"linear_combination {abcert(n, Bs, i, M[i])}", ind="    ", width=114))
        o.append("")
    o.append(f"/-- **`T` on the basis of `{lab}`.** -/")
    o.append(f"lemma T_{name} : ∀ i, (spinH Istar {n}).op (t2, 1) (e{name} i) = ∑ j, m{name} i j • e{name} j := by")
    o.append("  intro i\n  fin_cases i")
    o.append(f"  exacts [{', '.join(f'T_{name}_{i}' for i in range(m))}]\n")
    # entries nonzero
    o.append(f"lemma m{name}_ne : ∀ i j, m{name} i j ≠ 0 := by")
    o.append("  intro i j\n  fin_cases i <;> fin_cases j")
    for i in range(m):
        for j in range(m):
            c = M[i][j]
            u, v = bezout(c)
            o.append("  · " + wrap(f"exact ne_of_bez (p := {epoly(c)}) ({epoly(u)}) ({epoly(v)}) (by ring)",
                                    ind="      ", width=112))
    o.append("")
    o.append(f"lemma w{name}_inj : Function.Injective w{name} := by decide\n")
    k0, c0 = next(iter(Bs[0].items()))
    if len(Bs[0]) == 1 and c0 == 1:
        h0 = f"(mono_ne {n} {k0})"
    else:
        o.append(f"lemma e{name}_ne0 : e{name} 0 ≠ 0 := by")
        o.append("  apply ne_of_eval")
        o.append("  " + wrap(f"simp? [e{name}, Submodule.coe_add, Submodule.coe_smul, smul_eq_C_mul, {mvs}, map_add, "
                            f"map_mul, map_pow, eval_C, eval_X]", ind="    ", width=114))
        o.append("  norm_num\n")
        h0 = f"e{name}_ne0"
    o.append(f"lemma e{name}_ne : ∀ i, e{name} i ≠ 0 :=")
    o.append(f"  ne_all e{name} w{name} w{name}_inj S_{name} m{name} m{name}_ne T_{name} (j := 0) {h0}\n")
    # channel
    P = f"Submodule.span ℂ (Set.range e{name})"
    o.append(f"/-- **The space of `{lab}`.** -/")
    o.append(f"noncomputable abbrev p{name} : Submodule ℂ (V {n}) := {P}\n")
    o.append(f"theorem inv_{name} : ∀ g, ∀ v ∈ p{name}, (spinH Istar {n}).op g v ∈ p{name} :=")
    o.append(f"  span_inv e{name} w{name} S_{name} m{name} T_{name} fun i => ⟨_, _, TR_{name} i⟩\n")
    o.append(f"/-- **The channel `{lab}`.** -/")
    o.append(f"noncomputable def c{name} : Cor (antiT (G₀ := Istar)) p{name} := subCor (spinH Istar {n}) p{name} "
             f"inv_{name}\n")
    o.append(f"instance : Nontrivial p{name} := nontriv_span e{name} e{name}_ne 0\n")
    o.append(f"theorem irr_lin_{name} (q : Submodule ℂ p{name}) (hq : ∀ h : Istar, ∀ v ∈ q, c{name}.op (h, 1) v ∈ q) :"
             f"\n    q = ⊥ ∨ q = ⊤ :=")
    o.append(f"  irr_span e{name} w{name} w{name}_inj S_{name} m{name} m{name}_ne T_{name} inv_{name} q hq\n")
    o.append(f"/-- **`{lab}` is irreducible.** -/")
    o.append(f"theorem irr_{name} : Irreducible c{name} := ⟨inferInstance, fun q hq => irr_lin_{name} q fun h => hq (h, 1)⟩\n")
    o.append(f"/-- **`D = ℝ` for `{lab}`.** -/")
    o.append(f"theorem endo_{name} {{f : p{name} →ₗ[ℂ] p{name}}} (hf : Comm c{name} c{name} f) : ∃ x : ℝ, ∀ v, f v = (x : ℂ) • v :=")
    o.append(f"  endo_real_of_lin irr_lin_{name} hf\n")
    o.append(f"/-- **`{lab}` has dimension `{m}`.** -/")
    o.append(f"theorem finrank_{name} : Module.finrank ℂ p{name} = {m} := by")
    o.append(f"  rw [p{name}, finrank_span_eq_card (li_span e{name} w{name} w{name}_inj S_{name} e{name}_ne), "
             f"Fintype.card_fin]\n")
    return "\n".join(o)


head = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "sub_head.lean"), encoding="utf-8").read()
mv = []
for n, ks in [(6, range(7)), (7, [0, 2, 5, 7])]:
    for k in ks:
        mv.append(f"lemma mv{n}_{k} : (mono {n} {k}).1 = X 0 ^ {n - k} * X 1 ^ {k} := rfl")
head = head.replace("--@MV", "\n".join(mv) + "\n\n" + ab_lemmas(6) + "\n" + ab_lemmas(7))
body = head + "\n" + "\n".join(block(nm) for nm in ['T2', 'G', 'E2']) + "\nend IStar\n"
with open(OUT, "w", encoding="utf-8", newline="\n") as f:
    f.write(body)
print(len(body.splitlines()), "lines;", max(len(l) for l in body.splitlines()), "max width")