import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic

/-!
# A table of cfp is right when its matrices anticommute

Coefficients of fractional parentage, with the couplings, give numbers `A n u c p`, meant to be the matrix elements
`⟨c| a⁺_u |p⟩` between the states `p` of `n` electrons and the states `c` of `n + 1`. The states themselves are not
in the table: they are fixed only by a recursion and phase conventions. Here it is proved that nothing about them has
to be known: if the matrices satisfy the anticommutation relations, the states exist.

* `Fock F ι` : creation and annihilation operators `a⁺_u`, `a_u`, `u : ι`, on an inner product space `F`, adjoint to
  each other, with the anticommutation relations and a vacuum.
* `Cfp A` : the matrices `A n u` satisfy `A_u A_v + A_v A_u = 0`, `A_u A_vᴴ + A_vᴴ A_u = δ_uv`, `∑ A_u A_uᴴ = n`.
* `Ψ` : the states, `Ψ (n+1) c = (n+1)⁻¹ ∑ conj (A n u c p) a⁺_u Ψ n p` from the vacuum.
* **`create`** : `a⁺_u Ψ_n p = ∑ c, A n u c p Ψ_(n+1) c`, **`annih`** : `a_u Ψ_(n+1) c = ∑ p, conj (A n u c p) Ψ_n p`,
  **`orthonormal`** : the states are orthonormal. So `A n u c p = ⟨Ψ c, a⁺_u Ψ p⟩` (`matrix_element`).
* **`covariant`** : the states transform by the matrices that the `A n u` intertwine.
-/

open Matrix
open scoped ComplexConjugate InnerProductSpace

namespace CfpCar

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Creation and annihilation operators on `F`. -/
structure Fock (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] (ι : Type*) [DecidableEq ι] where
  /-- creation -/
  cr : ι → F →ₗ[ℂ] F
  /-- annihilation -/
  an : ι → F →ₗ[ℂ] F
  /-- the vacuum -/
  vac : F
  adj : ∀ u x y, ⟪cr u x, y⟫_ℂ = ⟪x, an u y⟫_ℂ
  car : ∀ u v x, an v (cr u x) + cr u (an v x) = if u = v then x else 0
  vac_an : ∀ u, an u vac = 0
  vac_norm : ⟪vac, vac⟫_ℂ = 1

variable {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]

/-- **The relations of a table of cfp**: one state without electrons, and the matrices of creation between `n` and
`n + 1` electrons anticommute as creation operators do. -/
structure Cfp (A : ∀ n, ι → Matrix (κ (n + 1)) (κ n) ℂ) : Prop where
  anti : ∀ n u v, A (n + 1) u * A n v + A (n + 1) v * A n u = 0
  zero : ∀ u v, (A 0 v)ᴴ * A 0 u = if u = v then 1 else 0
  car : ∀ n u v, A n u * (A n v)ᴴ + (A (n + 1) v)ᴴ * A (n + 1) u = if u = v then 1 else 0
  num : ∀ n, ∑ u, A n u * (A n u)ᴴ = ((n + 1 : ℕ) : ℂ) • (1 : Matrix (κ (n + 1)) (κ (n + 1)) ℂ)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (S : Fock F ι)
  (A : ∀ n, ι → Matrix (κ (n + 1)) (κ n) ℂ)

/-- **The states of the table.** -/
noncomputable def Ψ : ∀ n, κ n → F
  | 0 => fun _ => S.vac
  | n + 1 => fun c => ((n + 1 : ℕ) : ℂ)⁻¹ • ∑ u, ∑ p, conj (A n u c p) • S.cr u (Ψ n p)

variable {S A}

lemma ne_succ (n : ℕ) : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)

/-! ### Matrices acting on families of vectors -/

section Act

variable {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]

/-- `∑ q, M p q • Φ q`. -/
def act (M : Matrix a b ℂ) (Φ : b → F) (p : a) : F := ∑ q, M p q • Φ q

omit [Fintype a] in
lemma act_mul (M : Matrix a b ℂ) (N : Matrix b c ℂ) (Φ : c → F) : act (M * N) Φ = act M (act N Φ) := by
  funext p
  simp only [act, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

omit [Fintype a] in
lemma act_add (M N : Matrix a b ℂ) (Φ : b → F) : act (M + N) Φ = act M Φ + act N Φ := by
  funext p
  simp only [act, Matrix.add_apply, add_smul, Finset.sum_add_distrib, Pi.add_apply]

omit [Fintype a] in
lemma act_neg (M : Matrix a b ℂ) (Φ : b → F) : act (-M) Φ = -act M Φ := by
  funext p
  simp only [act, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib, Pi.neg_apply]

omit [Fintype a] in
lemma act_smul (t : ℂ) (M : Matrix a b ℂ) (Φ : b → F) : act (t • M) Φ = t • act M Φ := by
  funext p
  simp only [act, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, Pi.smul_apply]

omit [Fintype a] in
lemma act_sum {β : Type*} (s : Finset β) (M : β → Matrix a b ℂ) (Φ : b → F) :
    act (∑ u ∈ s, M u) Φ = ∑ u ∈ s, act (M u) Φ := by
  funext p
  simp only [act, Matrix.sum_apply, Finset.sum_smul, Finset.sum_apply]
  exact Finset.sum_comm

lemma act_one [DecidableEq a] (Φ : a → F) : act (1 : Matrix a a ℂ) Φ = Φ := by
  funext p
  simp [act, Matrix.one_apply]

omit [Fintype a] in
lemma act_sub' (M : Matrix a b ℂ) (Φ Φ' : b → F) : act M (Φ - Φ') = act M Φ - act M Φ' := by
  funext p
  simp only [act, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

omit [Fintype a] in
lemma map_act (f : F →ₗ[ℂ] F) (M : Matrix a b ℂ) (Φ : b → F) : f ∘ act M Φ = act M (f ∘ Φ) := by
  funext p
  simp only [act, Function.comp_apply, map_sum, map_smul]

end Act

/-! ### The states -/

/-- The conjugate matrix. -/
abbrev cc {a b : Type*} (M : Matrix a b ℂ) : Matrix a b ℂ := Mᴴᵀ

omit [∀ n, DecidableEq (κ n)] in
lemma Ψ_succ (n : ℕ) : Ψ S A (n + 1) = ((n + 1 : ℕ) : ℂ)⁻¹ • ∑ u, act (cc (A n u)) (S.cr u ∘ Ψ S A n) := by
  funext c
  simp only [Pi.smul_apply, Finset.sum_apply]
  rfl

omit [Fintype ι] in
/-- `a_v a⁺_u` on a family on which `a_v` is known. -/
lemma an_cr (u v : ι) {a : Type*} (Φ : a → F) :
    S.an v ∘ (S.cr u ∘ Φ) = (if u = v then Φ else 0) - S.cr u ∘ (S.an v ∘ Φ) := by
  funext p
  have h := eq_sub_of_add_eq (S.car u v (Φ p))
  simp only [Function.comp_apply, Pi.sub_apply]
  rw [h]
  split_ifs <;> rfl

lemma ite_act {a b : Type*} [Fintype b] (P : Prop) [Decidable P] (M : Matrix a b ℂ) (Φ : b → F) :
    act M (if P then Φ else 0) = if P then act M Φ else 0 := by
  split_ifs
  · rfl
  · funext p
    simp [act]

section Main

omit [∀ n, DecidableEq (κ n)] in
/-- `a_v Ψ_(n+1) = conj (A n v) Ψ_n` gives `a⁺_u Ψ_n = (A n u)ᵀ Ψ_(n+1)`, if `a_v a⁺_u Ψ_n` is right. -/
lemma cr_of_an {n : ℕ} (han : ∀ v, S.an v ∘ Ψ S A (n + 1) = act (cc (A n v)) (Ψ S A n))
    (hac : ∀ u v, S.an v ∘ (S.cr u ∘ Ψ S A n) = act ((A n u)ᵀ * cc (A n v)) (Ψ S A n)) (u : ι) :
    S.cr u ∘ Ψ S A n = act (A n u)ᵀ (Ψ S A (n + 1)) := by
  funext p
  -- the difference is annihilated by every `a_v`, and it is a sum of created vectors
  set X := S.cr u (Ψ S A n p) - act (A n u)ᵀ (Ψ S A (n + 1)) p with hX
  have h0 : ∀ v, S.an v X = 0 := fun v => by
    have e1 := congrFun (hac u v) p
    have e2 := congrFun (map_act (S.an v) (A n u)ᵀ (Ψ S A (n + 1))) p
    rw [han v, ← act_mul] at e2
    simp only [Function.comp_apply] at e1 e2
    rw [hX, map_sub, e1, e2, sub_self]
  have hc : ∀ v y, ⟪S.cr v y, X⟫_ℂ = 0 := fun v y => by rw [S.adj, h0, inner_zero_right]
  have hΨ : ∀ c, ⟪Ψ S A (n + 1) c, X⟫_ℂ = 0 := fun c => by
    change ⟪((n + 1 : ℕ) : ℂ)⁻¹ • ∑ u, ∑ p, conj (A n u c p) • S.cr u (Ψ S A n p), X⟫_ℂ = 0
    rw [inner_smul_left, sum_inner, Finset.sum_eq_zero, mul_zero]
    intro v _
    rw [sum_inner, Finset.sum_eq_zero]
    intro q _
    rw [inner_smul_left, hc, mul_zero]
  have hXX : ⟪X, X⟫_ℂ = 0 := by
    have e : ⟪act (A n u)ᵀ (Ψ S A (n + 1)) p, X⟫_ℂ = 0 := by
      change ⟪∑ c, (A n u)ᵀ p c • Ψ S A (n + 1) c, X⟫_ℂ = 0
      rw [sum_inner]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [inner_smul_left, hΨ, mul_zero]
    have e' : ⟪S.cr u (Ψ S A n p) - act (A n u)ᵀ (Ψ S A (n + 1)) p, X⟫_ℂ = 0 := by
      rw [inner_sub_left, hc, e, sub_zero]
    exact e'
  exact sub_eq_zero.1 (inner_self_eq_zero.1 hXX)

variable (h : Cfp A)
include h

/-- The relations, transposed. -/
lemma car' (n : ℕ) (u v : ι) : (A (n + 1) u)ᵀ * cc (A (n + 1) v) =
    (if u = v then 1 else 0) - cc (A n v) * (A n u)ᵀ := by
  have e := congrArg Matrix.transpose (h.car n u v)
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul] at e
  refine eq_sub_of_add_eq ((add_comm _ _).trans (e.trans ?_))
  split_ifs <;> simp

lemma zero' (u v : ι) : (A 0 u)ᵀ * cc (A 0 v) = if u = v then 1 else 0 := by
  have e := congrArg Matrix.transpose (h.zero u v)
  rw [Matrix.transpose_mul] at e
  rw [e]
  split_ifs <;> simp

/-- The action of the operators on the states, by induction. -/
theorem step : ∀ n, (∀ v, S.an v ∘ Ψ S A (n + 1) = act (cc (A n v)) (Ψ S A n)) ∧
    ∀ u, S.cr u ∘ Ψ S A n = act (A n u)ᵀ (Ψ S A (n + 1))
  | 0 => by
    have hac : ∀ u v, S.an v ∘ (S.cr u ∘ Ψ S A 0) = if u = v then Ψ S A 0 else 0 := fun u v => by
      rw [an_cr]
      have e : S.an v ∘ Ψ S A 0 = 0 := funext fun _ => S.vac_an v
      rw [e, show S.cr u ∘ (0 : κ 0 → F) = 0 from funext fun _ => map_zero _, sub_zero]
    have han : ∀ v, S.an v ∘ Ψ S A (0 + 1) = act (cc (A 0 v)) (Ψ S A 0) := fun v => by
      funext c
      rw [Ψ_succ]
      simp only [zero_add, Nat.cast_one, inv_one, one_smul, Function.comp_apply, Finset.sum_apply, map_sum]
      have e : ∀ u, S.an v (act (cc (A 0 u)) (S.cr u ∘ Ψ S A 0) c) =
          if u = v then act (cc (A 0 u)) (Ψ S A 0) c else 0 := fun u => by
        have := congrFun (map_act (S.an v) (cc (A 0 u)) (S.cr u ∘ Ψ S A 0)) c
        rw [hac, ite_act] at this
        simp only [Function.comp_apply] at this ⊢
        rw [this]
        split_ifs <;> rfl
      simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine ⟨han, cr_of_an han fun u v => ?_⟩
    rw [hac, zero' h]
    split_ifs
    · rw [act_one]
    · funext p
      simp [act]
  | n + 1 => by
    obtain ⟨ha, hc⟩ := step n
    have hac : ∀ u v, S.an v ∘ (S.cr u ∘ Ψ S A (n + 1)) = act ((A (n + 1) u)ᵀ * cc (A (n + 1) v)) (Ψ S A (n + 1)) :=
      fun u v => by
        rw [an_cr, ha, map_act, hc, ← act_mul, car' h, sub_eq_add_neg, sub_eq_add_neg, act_add, act_neg]
        congr 1
        split_ifs
        · rw [act_one]
        · funext p
          simp [act]
    have han : ∀ v, S.an v ∘ Ψ S A (n + 1 + 1) = act (cc (A (n + 1) v)) (Ψ S A (n + 1)) := fun v => by
      -- the matrix that `a_v` gives
      have e : ∑ u, cc (A (n + 1) u) * ((A (n + 1) u)ᵀ * cc (A (n + 1) v)) =
          ((n + 1 + 1 : ℕ) : ℂ) • cc (A (n + 1) v) := by
        have hn := congrArg Matrix.transpose (h.num (n + 1))
        rw [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_one] at hn
        simp only [Matrix.transpose_mul] at hn
        simp only [← Matrix.mul_assoc]
        rw [← Matrix.sum_mul, hn, Matrix.smul_mul, Matrix.one_mul]
      funext c
      rw [Ψ_succ]
      have e' : ∀ u, S.an v (act (cc (A (n + 1) u)) (S.cr u ∘ Ψ S A (n + 1)) c) =
          act (cc (A (n + 1) u) * ((A (n + 1) u)ᵀ * cc (A (n + 1) v))) (Ψ S A (n + 1)) c := fun u => by
        have := congrFun (map_act (S.an v) (cc (A (n + 1) u)) (S.cr u ∘ Ψ S A (n + 1))) c
        rw [hac, ← act_mul] at this
        exact this
      simp only [Function.comp_apply, Pi.smul_apply, Finset.sum_apply, map_smul, map_sum, e']
      rw [← Finset.sum_apply, ← act_sum, e, act_smul, Pi.smul_apply, smul_smul, inv_mul_cancel₀ (ne_succ (n + 1)),
        one_smul]
    exact ⟨han, cr_of_an han hac⟩

/-- **Creation on the states of the table**: `a⁺_u Ψ_n p = ∑ c, A n u c p Ψ_(n+1) c`. -/
theorem create (n : ℕ) (u : ι) (p : κ n) : S.cr u (Ψ S A n p) = ∑ c, A n u c p • Ψ S A (n + 1) c :=
  congrFun ((step h n).2 u) p

/-- **Annihilation**: `a_u Ψ_(n+1) c = ∑ p, conj (A n u c p) Ψ_n p`. -/
theorem annih (n : ℕ) (u : ι) (c : κ (n + 1)) :
    S.an u (Ψ S A (n + 1) c) = ∑ p, conj (A n u c p) • Ψ S A n p :=
  congrFun ((step h n).1 u) c

/-- **The states of the table are orthonormal.** -/
theorem orthonormal [Subsingleton (κ 0)] : ∀ n, Orthonormal ℂ (Ψ S A n)
  | 0 => by
    rw [orthonormal_iff_ite]
    intro i j
    rw [ite_eq_left (Subsingleton.elim i j)]
    exact S.vac_norm
  | n + 1 => by
    have ih := orthonormal_iff_ite.1 (orthonormal n)
    rw [orthonormal_iff_ite]
    intro c c'
    have e := congrFun (congrFun (h.num n) c) c'
    rw [Matrix.sum_apply] at e
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at e
    conv_lhs =>
      rw [show Ψ S A (n + 1) c = ((n + 1 : ℕ) : ℂ)⁻¹ • ∑ u, ∑ p, conj (A n u c p) • S.cr u (Ψ S A n p) from rfl]
    simp only [inner_smul_left, sum_inner, S.adj, annih h, inner_sum, inner_smul_right, ih, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.conj_conj]
    change conj ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ u, ∑ p, A n u c p * star (A n u c' p) = _
    rw [e, map_inv₀, Complex.conj_natCast, ← mul_assoc, inv_mul_cancel₀ (ne_succ n), one_mul]

/-- **The numbers of the table are the matrix elements of the creation operators**: `⟨Ψ c, a⁺_u Ψ p⟩ = A n u c p`. -/
theorem matrix_element [Subsingleton (κ 0)] (n : ℕ) (u : ι) (c : κ (n + 1)) (p : κ n) :
    ⟪Ψ S A (n + 1) c, S.cr u (Ψ S A n p)⟫_ℂ = A n u c p := by
  rw [create h, inner_sum]
  simp only [inner_smul_right, orthonormal_iff_ite.1 (orthonormal h (n + 1)), mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- **The states transform as their labels say.** Let `U` be an operator of the Fock space that fixes the vacuum and
moves the spin-orbitals by `ρ`, and let the matrices `D n` intertwine: `∑ v, ρ v u A_v D_n = D_(n+1) A_u`. Then `U` acts on
the states of `n` electrons by `D n`. (For a table, `D n` is the sum of the irreps of the states, and the relation says
that the couplings intertwine.) -/
theorem covariant {U : F →ₗ[ℂ] F} {ρ : Matrix ι ι ℂ} {D : ∀ n, Matrix (κ n) (κ n) ℂ} (hv : U S.vac = S.vac)
    (hU : ∀ u x, U (S.cr u x) = ∑ v, ρ v u • S.cr v (U x)) (h0 : D 0 = 1)
    (hD : ∀ n u, ∑ v, ρ v u • (A n v * D n) = D (n + 1) * A n u) :
    ∀ n, U ∘ Ψ S A n = act (D n)ᵀ (Ψ S A n)
  | 0 => by
    rw [h0, Matrix.transpose_one, act_one]
    exact funext fun _ => hv
  | n + 1 => by
    have ih := covariant hv hU h0 hD n
    have hc : ∀ u, U ∘ (S.cr u ∘ Ψ S A n) = act (D (n + 1) * A n u)ᵀ (Ψ S A (n + 1)) := fun u => by
      rw [← hD, Matrix.transpose_sum, act_sum]
      funext p
      rw [Function.comp_apply, Function.comp_apply, hU, Finset.sum_apply]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Matrix.transpose_smul, act_smul, Matrix.transpose_mul, act_mul, ← (step h n).2 v, Pi.smul_apply, ← map_act, ← ih]
      rfl
    have hn := congrArg Matrix.transpose (congrArg (D (n + 1) * ·) (h.num n))
    simp only [Matrix.mul_sum, Matrix.transpose_sum, ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_one,
      Matrix.transpose_smul] at hn
    have e : ∀ u, U ∘ act (cc (A n u)) (S.cr u ∘ Ψ S A n) =
        act (D (n + 1) * A n u * (A n u)ᴴ)ᵀ (Ψ S A (n + 1)) := fun u => by
      rw [map_act, hc, ← act_mul, Matrix.transpose_mul (D (n + 1) * A n u)]
    funext c
    have e' : ∀ u, U (act (cc (A n u)) (S.cr u ∘ Ψ S A n) c) =
        act (D (n + 1) * A n u * (A n u)ᴴ)ᵀ (Ψ S A (n + 1)) c := fun u => congrFun (e u) c
    have e2 := congrArg U (congrFun (Ψ_succ (S := S) (A := A) n) c)
    rw [Pi.smul_apply, Finset.sum_apply, map_smul, map_sum] at e2
    simp only [e'] at e2
    refine e2.trans ?_
    rw [← Finset.sum_apply, ← act_sum, hn, act_smul, Pi.smul_apply, smul_smul, inv_mul_cancel₀ (ne_succ n), one_smul]

end Main

end CfpCar
