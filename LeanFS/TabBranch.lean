import LeanFS.TabCertQ

/-!
# Branching between two certified tables: a group restricted to a subgroup

The tables `tables/lf/branch_<G>_<H>.json` (`tools/gen_branch.py`) relate two tables of groups `G ⊃ H`, both with
kernel certificates over `Zq`: an embedding `emb` of the elements, and for every irrep `X` of `G` matrices
`C : X_Y → X`, one for every copy of an irrep `Y` of `H` in it. The generated modules `TabBr<G>_<H>`
(`tools/gen_lean_branch.py`) state, with the integer scales of the tables:
* `emb_mul`, `emb_inj` : the embedding is an injective homomorphism;
* `br_<x>` : the `C` intertwine, `ρ_X (emb h) C = C ρ_Y(h)` (`br_of_check`), are isometries, orthogonal to each other, and
  their projectors add up to the identity (so they are a unitary change of basis, adapted to `H`);
* `fac_<x>_<y>_<z>` : **every coupling of `G` is, between the adapted bases, a combination of the couplings of `H`**:
  `(C_aᴴ ⊗ C_bᴴ) B C_c = ∑_s f_s B^H_s` (`fac_of_check`), the `f` being the isoscalar factors (3jm factors) of the table.

In general: `chain_int` (a chain `G ⊃ H ⊃ K`: the product of the `C` intertwines) and `chain_fac` (Racah's
factorization: the factors of the chain are the sums of products of the factors of the two steps), for the true
(unscaled) matrices over any ring of numbers.
-/

namespace TabCertQ

/-! ### The checks -/

def embCheck {N n : ℕ} (mulG : Fin N → Fin N → Fin N) (mulH : Fin n → Fin n → Fin n) (emb : Fin n → Fin N) : Bool :=
  allF n fun g => allF n fun h => decide (emb (mulH g h) = mulG (emb g) (emb h)) &&
    (decide (g = h) || !decide (emb g = emb h))

theorem emb_mul_of_check {N n : ℕ} {mulG : Fin N → Fin N → Fin N} {mulH : Fin n → Fin n → Fin n}
    {emb : Fin n → Fin N} (hc : embCheck mulG mulH emb = true) (g h : Fin n) :
    emb (mulH g h) = mulG (emb g) (emb h) := by
  have := allF_sound (allF_sound hc g) h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

theorem emb_inj_of_check {N n : ℕ} {mulG : Fin N → Fin N → Fin N} {mulH : Fin n → Fin n → Fin n}
    {emb : Fin n → Fin N} (hc : embCheck mulG mulH emb = true) : Function.Injective emb := fun g h e => by
  have := allF_sound (allF_sound hc g) h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at this
  exact this.2.resolve_right fun k => k e

/-- `s_H ρ_X(emb h) C = s_G C ρ_Y(h)` for every `h`; `s_G`, `s_H` are the scales of the two tables. -/
def brCheck {N n p q : ℕ} (sG sH : ℤ) (emb : Fin n → Fin N) (rG : Fin N → MV p p) (rH : Fin n → MV q q)
    (C : MV p q) : Bool :=
  allF n fun h => eqW (scW sH (mmW (rG (emb h)) C)) (scW sG (mmW C (rH h)))

theorem br_of_check {N n p q : ℕ} {sG sH : ℤ} {emb : Fin n → Fin N} {rG : Fin N → MV p p} {rH : Fin n → MV q q}
    {C : MV p q} (hc : brCheck sG sH emb rG rH C = true) (h : Fin n) :
    sH • (Mof (rG (emb h)) * Mof C) = sG • (Mof C * Mof (rH h)) := by
  rw [← Mof_mm, ← Mof_mm, ← Mof_sc, ← Mof_sc]
  exact eqW_sound (allF_sound hc h)

theorem adj_mul_zero_of_check {m n k : ℕ} {A : MV m n} {B : MV m k}
    (h : eqW (mmW (adjW A) B) (fun _ _ => V.z) = true) : adj (Mof A) * Mof B = 0 := by
  rw [← Mof_adj, ← Mof_mm, eqW_sound h]
  funext i j
  simp [Mof, dq_z]

/-- `∑ f • B` over a list. -/
def combW {m n : ℕ} : List (V × MV m n) → MV m n
  | [] => fun _ _ => V.z
  | x :: l => fun i j => OQ.add (OQ.mul x.1 (x.2 i j)) (combW l i j)

theorem Mof_comb {m n : ℕ} : ∀ l : List (V × MV m n), Mof (combW l) = (l.map fun x => dq x.1 • Mof x.2).sum
  | [] => by funext i j; simp [Mof, combW, dq_z]
  | x :: l => by
    rw [List.map_cons, List.sum_cons, ← Mof_comb l]
    funext i j
    simp only [Mof, combW, dq_add, dq_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- `t₁ (C_aᴴ ⊗ C_bᴴ) B C_c = t₂ ∑ f • B^H`. -/
def facCheck {dx dy dz p q r : ℕ} (t₁ t₂ : ℤ) (Ca : MV dx p) (Cb : MV dy q) (Cc : MV dz r) (B : MV (dx * dy) dz)
    (l : List (V × MV (p * q) r)) : Bool :=
  eqW (scW t₁ (mmW (krW (adjW Ca) (adjW Cb)) (mmW B Cc))) (scW t₂ (combW l))

/-- **A coupling of the group between adapted bases is a combination of the couplings of the subgroup.** -/
theorem fac_of_check {dx dy dz p q r : ℕ} {t₁ t₂ : ℤ} {Ca : MV dx p} {Cb : MV dy q} {Cc : MV dz r}
    {B : MV (dx * dy) dz} {l : List (V × MV (p * q) r)} (h : facCheck t₁ t₂ Ca Cb Cc B l = true) :
    t₁ • (kr (adj (Mof Ca)) (adj (Mof Cb)) * (Mof B * Mof Cc)) = t₂ • (l.map fun x => dq x.1 • Mof x.2).sum := by
  rw [← Mof_adj, ← Mof_adj, ← Mof_kr, ← Mof_mm, ← Mof_mm, ← Mof_sc, ← Mof_comb, ← Mof_sc]
  exact eqW_sound h

/-! ### Chains -/

open Matrix in
/-- A chain `G ⊃ H ⊃ K`: the product of the two intertwiners intertwines. -/
theorem chain_int {R : Type*} [CommRing R] {p q r : Type*} [Fintype p] [Fintype q] [Fintype r] {ρ : Matrix p p R}
    {σ : Matrix q q R} {τ : Matrix r r R} {C : Matrix p q R} {D : Matrix q r R} (h₁ : ρ * C = C * σ)
    (h₂ : σ * D = D * τ) : ρ * (C * D) = C * D * τ := by
  rw [← Matrix.mul_assoc, h₁, Matrix.mul_assoc, h₂, Matrix.mul_assoc]

open Matrix in
/-- **Racah's factorization for a chain** `G ⊃ H ⊃ K`: if a coupling `B` of `G` is `∑_s f_s B^H_s` between the bases
adapted to `H` (`P`, `C` : the two sides of it), and every `B^H_s` is `∑_t g_{st} B^K_t` between the bases adapted to `K`
(`Q`, `D`), then between the bases of the whole chain `B` is `∑_t (∑_s f_s g_{st}) B^K_t`. -/
theorem chain_fac {R : Type*} [CommRing R] {a b c d e f : Type*} [Fintype b] [Fintype c] [Fintype d] [Fintype a]
    {ι κ : Type*} [Fintype ι] [Fintype κ] {P : Matrix a b R} {B : Matrix b c R} {C : Matrix c d R} {BH : ι → Matrix a d R}
    {x : ι → R} (h₁ : P * (B * C) = ∑ s, x s • BH s) {Q : Matrix e a R} {D : Matrix d f R} {BK : κ → Matrix e f R}
    {g : ι → κ → R} (h₂ : ∀ s, Q * (BH s * D) = ∑ t, g s t • BK t) :
    Q * P * (B * (C * D)) = ∑ t, (∑ s, x s * g s t) • BK t := by
  have e₁ : Q * P * (B * (C * D)) = Q * (P * (B * C) * D) := by simp only [Matrix.mul_assoc]
  rw [e₁, h₁, Matrix.sum_mul, Matrix.mul_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, h₂, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

end TabCertQ
