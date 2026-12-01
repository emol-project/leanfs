import LeanFS.TensorSwap

/-!
# The adjoint of tensor operators (stage E3)

Rule 5 of the reduction of two-electron operators (hexpr, spin2e). With Hermitian forms `h` on the spaces and an
element `t` of the group (time reversal), `T̃ : X k ⊗ W' → W` is **an adjoint of `T : X k ⊗ W → W'`** if
`h_W (T̃ (v ⊗ w')) w = h_W' w' (T (t v ⊗ w))` (`IsAdj`). For SU(2) and `t` the time reversal, `t e_M` is
`(-1)^(K-M) e_{-M}` up to a phase of the convention, so this is hexpr's `T̃_M = (-1)^(K-M) (T_{-M})†`.
* `Sys.cprod_adj` : **the adjoint of a coupled product** reverses the order:
  `h((B̃ Ã)^c (v ⊗ w₂)) w = s h₂ w₂ ((A B)^c (t v ⊗ w))`, with `s` the exchange number of `b ⊗ a → c`. The
  couplings commute with `t`, so the sign comes only from the order.
* `IsON`, `IsCoupAdj`, `Sys.adj_red` : between conventions orthonormal for the Hermitian forms, **the reduced element of
  the adjoint is `λ` times that of the operator**, `λ` the Hermitian adjoint number of the couplings `k ⊗ x → y` and
  `k ⊗ y → x` through `t` (for SU(2) hexpr's `(-1)^(K+S-S')` with the norms; its value is checked numerically).
* `RacahGeneral.cprod_adj_su2` : `s = (-1)^p`, hexpr's `(A^a B^b)^c~ = (-1)^(a+b-c) (B̃^b Ã^a)^c`.
-/

open TensorProduct Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
variable {W W₁ W₂ : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W₁] [Module ℂ W₁]
variable [AddCommGroup W₂] [Module ℂ W₂] {ω : Cor anti W} {ω₁ : Cor anti W₁} {ω₂ : Cor anti W₂}

/-- `T̃` is an adjoint of `T` for the Hermitian forms `hW`, `hW'` and the element `t`. -/
def IsAdj {k : C} {W' : Type*} [AddCommGroup W'] [Module ℂ W'] {ω' : Cor anti W'}
    (hW : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (hW' : W' →ₗ⋆[ℂ] W' →ₗ[ℂ] ℂ) (t : G) (T : TOp τ k ω ω') (T' : TOp τ k ω' ω) : Prop :=
  ∀ v w w', hW (T'.1 (v ⊗ₜ w')) w = hW' w' (T.1 ((τ k).op t v ⊗ₜ w))

/-- `t` on a real multiple. -/
lemma op_real {E : Type*} [AddCommGroup E] [Module ℂ E] (ρ : Cor anti E) (g : G) (r : ℝ) (v : E) :
    ρ.op g ((r : ℂ) • v) = (r : ℂ) • ρ.op g v := by
  rw [ρ.semilinear]
  split_ifs <;> simp

/-- **The adjoint of a coupled product reverses the order**, with the exchange number of the coupling. -/
theorem cprod_adj {a b c : C} {h : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} {h₁ : W₁ →ₗ⋆[ℂ] W₁ →ₗ[ℂ] ℂ}
    {h₂ : W₂ →ₗ⋆[ℂ] W₂ →ₗ[ℂ] ℂ} {t : G} {A : TOp τ a ω₁ ω₂} {A' : TOp τ a ω₂ ω₁} {B : TOp τ b ω ω₁}
    {B' : TOp τ b ω₁ ω} (hA : IsAdj h₁ h₂ t A A') (hB : IsAdj h h₁ t B B') (s : L a b c) (s' : L b a c)
    {sw : ℝ} (hs : S.IsSwap s' s sw) (v : X c) (w₂ : W₂) (w : W) :
    h ((cprod (S.coup b a) c s' B' A').1 (v ⊗ₜ w₂)) w
      = (sw : ℂ) * h₂ w₂ ((cprod (S.coup a b) c s A B).1 ((τ c).op t v ⊗ₜ w)) := by
  have key : ∀ Y : X b ⊗[ℂ] X a, h (uprod B' A' (Y ⊗ₜ w₂)) w
      = h₂ w₂ (uprod A B (((τ a).tprod (τ b)).op t (TensorProduct.comm ℂ (X b) (X a) Y) ⊗ₜ w)) := fun Y => by
    induction Y using TensorProduct.inductionOn with
    | add Y Y' hY hY' =>
      rw [TensorProduct.add_tmul, map_add, map_add, LinearMap.add_apply, hY, hY', map_add, map_add,
        TensorProduct.add_tmul, map_add, map_add]
    | tmul yb ya =>
      change h (B'.1 (yb ⊗ₜ A'.1 (ya ⊗ₜ w₂))) w = h₂ w₂ (uprod A B (((τ a).tprod (τ b)).op t (ya ⊗ₜ yb) ⊗ₜ w))
      rw [hB, hA, tprod_tmul]
      rfl
  have hc : TensorProduct.comm ℂ (X b) (X a) ((S.coup b a).b c s' v) = (sw : ℂ) • (S.coup a b).b c s v := by
    rw [IsSwap.comm_b (s := fun _ => sw) (fun q => by rw [S.uniq q s]; exact hs) v,
      Finset.sum_eq_single s (fun q _ hq => absurd (S.uniq q s) hq) (by simp)]
  rw [cprod_tmul, key, hc, op_real, ← (S.coup a b).hb c s t v, ← TensorProduct.smul_tmul', map_smul, map_smul,
    smul_eq_mul]
  rfl

/-! ### The reduced elements of the adjoint -/

variable {R R' : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]

/-- A convention orthonormal for the Hermitian forms: `b` is the adjoint of `a`. -/
def IsON (hW : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (hX : ∀ x, X x →ₗ⋆[ℂ] X x →ₗ[ℂ] ℂ) (D : Decomp ω τ R) : Prop :=
  ∀ x r u w, hW (D.b x r u) w = hX x u (D.a x r w)

/-- The Hermitian adjoint of the couplings `k ⊗ x → y` and `k ⊗ y → x`, through `t`: the number `λ`. -/
def IsCoupAdj (hX : ∀ x, X x →ₗ⋆[ℂ] X x →ₗ[ℂ] ℂ) (t : G) {k x y : C} (p : L k x y) (q : L k y x) (l : ℂ) : Prop :=
  ∀ v u z, hX y z ((S.coup k x).a y p ((τ k).op t v ⊗ₜ u)) = l * (starRingEnd ℂ) (hX x u ((S.coup k y).a x q (v ⊗ₜ z)))

/-- **The reduced element of the adjoint**: `r̃ = λ r`, `λ` the Hermitian adjoint number of the couplings. -/
theorem adj_red {W' : Type*} [AddCommGroup W'] [Module ℂ W'] {ω' : Cor anti W'} {hW : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
    {hW' : W' →ₗ⋆[ℂ] W' →ₗ[ℂ] ℂ} {hX : ∀ x, X x →ₗ⋆[ℂ] X x →ₗ[ℂ] ℂ} {t : G} {k x y : C}
    {T : TOp τ k ω ω'} {T' : TOp τ k ω' ω} (hT : IsAdj hW hW' t T T') {D : Decomp ω τ R} {D' : Decomp ω' τ R'}
    (hD : IsON hW hX D) (hD' : IsON hW' hX D') (herm : ∀ a b, hW a b = (starRingEnd ℂ) (hW b a))
    {s : R x} {s' : R' y} {p : L k x y} {q : L k y x} {r r' : ℝ}
    (hr : D'.a y s' ∘ₗ T.1 ∘ₗ (D.b x s).lTensor (X k) = (r : ℂ) • (S.coup k x).a y p)
    (hr' : D.a x s ∘ₗ T'.1 ∘ₗ (D'.b y s').lTensor (X k) = (r' : ℂ) • (S.coup k y).a x q)
    {l : ℂ} (hl : S.IsCoupAdj hX t p q l) (hne : ∃ v u z, hX x u ((S.coup k y).a x q (v ⊗ₜ z)) ≠ 0) :
    (r' : ℂ) = l * r := by
  obtain ⟨v, u, z, hc⟩ := hne
  have e := hT v (D.b x s u) (D'.b y s' z)
  have hL : hW (T'.1 (v ⊗ₜ D'.b y s' z)) (D.b x s u)
      = (r' : ℂ) * (starRingEnd ℂ) (hX x u ((S.coup k y).a x q (v ⊗ₜ z))) := by
    rw [herm, hD, ← LinearMap.lTensor_tmul, ← LinearMap.comp_apply T'.1, ← LinearMap.comp_apply (D.a x s), hr',
      LinearMap.smul_apply, map_smul, smul_eq_mul, map_mul, Complex.conj_ofReal]
  have hR : hW' (D'.b y s' z) (T.1 ((τ k).op t v ⊗ₜ D.b x s u))
      = (r : ℂ) * (l * (starRingEnd ℂ) (hX x u ((S.coup k y).a x q (v ⊗ₜ z)))) := by
    rw [hD', ← LinearMap.lTensor_tmul, ← LinearMap.comp_apply T.1, ← LinearMap.comp_apply (D'.a y s'), hr,
      LinearMap.smul_apply, map_smul, smul_eq_mul, hl]
  rw [hL, hR, ← mul_assoc, mul_comm (r : ℂ) l] at e
  exact mul_right_cancel₀ (by simpa using hc) e

end Sys

namespace RacahGeneral

open Su2Corep Su2Coupling

variable {W W₁ W₂ : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W₁] [Module ℂ W₁]
variable [AddCommGroup W₂] [Module ℂ W₂] {ω : Cor anti W} {ω₁ : Cor anti W₁} {ω₂ : Cor anti W₂}

/-- **For SU(2)**: the adjoint of `(A B)^c` is `(-1)^p (B̃ Ã)^c`, `p` the label of `b ⊗ a → c` (hexpr's
`(-1)^(a+b-c)`). -/
theorem cprod_adj_su2 {a b c : ℕ} {h : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} {h₁ : W₁ →ₗ⋆[ℂ] W₁ →ₗ[ℂ] ℂ}
    {h₂ : W₂ →ₗ⋆[ℂ] W₂ →ₗ[ℂ] ℂ} {t : Gr} {A : TOp spin a ω₁ ω₂} {A' : TOp spin a ω₂ ω₁} {B : TOp spin b ω ω₁}
    {B' : TOp spin b ω₁ ω} (hA : Sys.IsAdj (τ := spin) (k := a) h₁ h₂ t A A')
    (hB : Sys.IsAdj (τ := spin) (k := b) (ω := ω) (ω' := ω₁) h h₁ t B B') (s : Lab a b c)
    (s' : Lab b a c) (v : V c) (w₂ : W₂) (w : W) :
    h ((cprod (coup b a) c s' B' A').1 (v ⊗ₜ w₂)) w
      = (-1) ^ (s'.1 : ℕ) * h₂ w₂ ((cprod (coup a b) c s A B).1 ((spin c).op t v ⊗ₜ w)) := by
  obtain ⟨sw, hs⟩ := sysSU2.exists_swap s' s
  have e := sysSU2.cprod_adj hA hB s s' hs v w₂ w
  rw [swap_value s' s hs] at e
  push_cast at e
  exact e

end RacahGeneral
