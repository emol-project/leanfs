import LeanFS.G2Sym2

/-!
# The two 27s are isomorphic `g₂`-modules (stage 242, step C4c-7)

The traceless symmetric 2-tensors `W27s` (`G2Sym2`) and the 27 of `⋀³V₇` (`W27`, `G2Wedge3`) are both Racah's
`(20)`. **`iso27`**: the map `F(S) = (B S)·φ` (`FL`; `B S ∈ gl(7)` acting on `φ` by `actQ`) restricts to a linear
isomorphism `W27s ≃ W27` with `X·F(S) = F(X·S)` for `X ∈ g₂` (`FL_equiv`: `B (Xᵀ S + S X) = [B S, X]` from
`B Xᵀ = -X B`, then the bracket rule `actQ_bracket` and `X·φ = 0`).

By Schur's argument: `F` maps the strings `v_k` into `W27` (`FL_W27`; integer coordinates `FZc` from
`checks/check_iso27.py --lean`, `fm`-orthogonal to `φ` and the `χ_a`) and `F(v₀) ≠ 0`; the kernel on `W27s` and
the image are `g₂`-stable, so by `W27s_irr` and `W27_irr` the kernel is `0` (`FL_inj`) and the image is `W27`
(`FL_onto`).
-/

namespace G2Phi

open Submodule Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

def FZc : Fin 27 → Fin 35 → ℤ := ![![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 12, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 4, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 2, 0, 0, 10, 0, 8, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 10, 0, 0, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 10, 0, 32, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 10, 12, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 4, 6, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 4, 0, 2, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
  ![0, 0, 0, (-2), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, (-5), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, (-15), 0, 0, (-20), 0, 6, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, (-15), 0, (-10), 0, 0, 0, 0, 0, 5, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![(-12), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-6), 0, 0, 0, 0, 0, (-3), 0, 8, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-9), 0, 0, 0, 0, 0, 0, 0, (-3), 3, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-5), 0, 0, 0, 0, 0, 0, 0, 0, (-4), 0, 0, 0, 1, 7, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-5), 0, 0, 0, 0, 1, 0, 6, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-5), 0, 6, 0, 0],
  ![0, 0, 0, 0, 0, (-2), 0, 0, 2, 0, (-2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, (-4), 0, 2, 0, 0, 0, 0, 0, 6, 0, (-6), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![(-6), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0, (-10), 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-8), 0, 0, 0, 0, 0, 0, 0, 2, 12, 0, 0, 0, (-10), 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-20), 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, (-10), 0, 0, 0, 0, 0, 0, 0]]

theorem FZc_eq : ∀ k s, actZ (Bf * SZ k) phi (tri s).1 (tri s).2.1 (tri s).2.2 = FZc k s := by decide +kernel
theorem FZc_perp : ∀ k j, ∑ s, sg s * FZc k s * U8c j (rt s) = 0 := by decide +kernel
theorem FZc_nz : ∃ s, FZc 0 s ≠ 0 := by decide +kernel

/-- **The map `F(S) = (B S)·φ`.** -/
def FL : M7 →ₗ[ℚ] T3 := actPhi ∘ₗ LinearMap.mulLeft ℚ (q Bf)

lemma FL_apply (S : M7) : FL S = actQ (q Bf * S) phiQ := rfl

lemma BXt {X : M7} (hX : X ∈ g2) : q Bf * Xᵀ = -(X * q Bf) := by
  have hX' : Xᵀ * q Bf = -(q Bf * X) := eq_neg_of_add_eq_zero_left (soB_mem hX)
  calc q Bf * Xᵀ = q Bf * (Xᵀ * q Bf) * q Bf := by rw [Matrix.mul_assoc, Matrix.mul_assoc, BBq, Matrix.mul_one]
    _ = -(X * q Bf) := by
      rw [hX', Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, BBq, Matrix.one_mul]

/-- **`F` is `g₂`-equivariant**: `X·F(S) = F(X·S)`. -/
theorem FL_equiv {X : M7} (hX : X ∈ g2) (S : M7) : actQ X (FL S) = FL (actS X S) := by
  have e : q Bf * actS X S = q Bf * S * X - X * (q Bf * S) := by
    simp only [actS_apply, Matrix.mul_add, ← Matrix.mul_assoc, BXt hX, Matrix.neg_mul]
    abel
  funext i j k
  have hb := actQ_bracket (q Bf * S) X phiQ i j k
  have h0 : actQ (q Bf * S) (0 : T3) i j k = 0 := actQ_zero _ i j k
  rw [g2_phi hX, h0, sub_zero] at hb
  rw [FL_apply, FL_apply, e, hb]

lemma ev_FL (k : Fin 27) (s : Fin 35) : ev (FL (vS k)) s = (FZc k s : ℚ) := by
  rw [FL_apply, vS, ← q_mul]
  simp only [ev]
  rw [actQ_q, FZc_eq]

lemma FL_vS_mem (k : Fin 27) : FL (vS k) ∈ W27 := by
  refine ⟨actQ_alt _ phi_isAlt, ?_⟩
  show F8 (FL (vS k)) = 0
  funext j
  rw [Pi.zero_apply, F8_apply, fm_apply]
  have e : ∀ s, ev (U8 j) (rt s) = (U8c j (rt s) : ℚ) := fun s => by
    simp only [ev, U8]
    exact_mod_cast U8c_eq j (rt s)
  simp only [ev_FL, e]
  exact_mod_cast FZc_perp k j

/-- **`F` maps `W27s` into `W27`.** -/
lemma FL_W27 {S : M7} (hS : S ∈ W27s) : FL S ∈ W27 := by
  rw [← span_vS] at hS
  have h : span ℚ (Set.range vS) ≤ W27.comap FL := span_le.mpr (Set.range_subset_iff.mpr FL_vS_mem)
  exact h hS

lemma FL_ne : FL (vS 0) ≠ 0 := by
  obtain ⟨s, hs⟩ := FZc_nz
  intro h
  have := ev_FL 0 s
  have e0 : ev (0 : T3) s = 0 := rfl
  rw [h, e0] at this
  exact hs (by exact_mod_cast this.symm)

/-- **`F` is injective on `W27s`.** -/
theorem FL_inj : W27s ⊓ LinearMap.ker FL = ⊥ := by
  have hst : ∀ X ∈ g2, ∀ S ∈ W27s ⊓ LinearMap.ker FL, actS X S ∈ W27s ⊓ LinearMap.ker FL :=
    fun X hX S hS => ⟨W27s_stable hX hS.1, by
      show FL (actS X S) = 0
      have h0 : FL S = 0 := hS.2
      rw [← FL_equiv hX, h0]
      funext i j k
      exact actQ_zero _ i j k⟩
  rcases W27s_irr inf_le_left hst with h | h
  · exact h
  · exfalso
    have : vS 0 ∈ W27s ⊓ LinearMap.ker FL := by
      rw [h]
      exact vS_mem 0
    exact FL_ne this.2

/-- **`F` maps `W27s` onto `W27`.** -/
theorem FL_onto : W27s.map FL = W27 := by
  have hle : W27s.map FL ≤ W27 := Submodule.map_le_iff_le_comap.mpr fun S hS => FL_W27 hS
  have hst : ∀ X ∈ g2, ∀ T ∈ W27s.map FL, actQ X T ∈ W27s.map FL := by
    rintro X hX _ ⟨S, hS, rfl⟩
    exact ⟨actS X S, W27s_stable hX hS, (FL_equiv hX S).symm⟩
  rcases W27_irr hle hst with h | h
  · exfalso
    have : FL (vS 0) ∈ W27s.map FL := ⟨vS 0, vS_mem 0, rfl⟩
    rw [h, mem_bot] at this
    exact FL_ne this
  · exact h

/-- `F` restricted to `W27s → W27`. -/
def FLr : W27s →ₗ[ℚ] W27 := (FL.domRestrict W27s).codRestrict W27 fun S => FL_W27 S.2

lemma FLr_apply (S : W27s) : (FLr S : T3) = FL S := rfl

lemma FLr_bij : Function.Bijective FLr := by
  constructor
  · intro x y hxy
    have hxy' : FL x = FL y := congrArg Subtype.val hxy
    have : (x : M7) - y ∈ W27s ⊓ LinearMap.ker FL :=
      ⟨W27s.sub_mem x.2 y.2, by show FL (↑x - ↑y) = 0; rw [map_sub, hxy', sub_self]⟩
    rw [FL_inj, mem_bot, sub_eq_zero] at this
    exact Subtype.ext this
  · intro T
    have : (T : T3) ∈ W27s.map FL := by
      rw [FL_onto]
      exact T.2
    obtain ⟨S, hS, hST⟩ := this
    exact ⟨⟨S, hS⟩, Subtype.ext hST⟩

/-- **The isomorphism `W27s ≃ W27`.** -/
noncomputable def iso27 : W27s ≃ₗ[ℚ] W27 := LinearEquiv.ofBijective FLr FLr_bij

/-- **`Sym²₀V₇ ≅ (⋀³V₇)₂₇` as `g₂`-modules**: a linear isomorphism commuting with the actions. -/
theorem iso27_equiv : ∀ X (hX : X ∈ g2) (S : W27s),
    actQ X (iso27 S : T3) = (iso27 ⟨actS X S, W27s_stable hX S.2⟩ : T3) := fun X hX S => by
  show actQ X (FL S) = FL (actS X S)
  exact FL_equiv hX S

end G2Phi
