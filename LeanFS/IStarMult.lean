import LeanFS.IStarProd

/-!
# Couplings with multiplicity from maps onto the channels, and `G′ ⊗ x`, `I′ ⊗ x` for `x = T₂, G, E₂′`

* `pi_surjM`, `decompOfM` : **a complete set of couplings from maps onto the channels, with multiplicity**: maps
  `a x k : W → X x` (`k < m x`), none a combination of the others by intertwiners (`hind`), with the right total
  dimension, give couplings of `W` with the labels `Fin (m x)`.
* `hind_sigma` : for distinct channels with `D = ℝ` the condition `hind` is the real linear independence of the maps
  onto each channel; `ind0`, `ind1`, `ind2` check it for `m x ≤ 2` (`ind2` by a `2 × 2` determinant of values).
* `proj_ne` : a projection of a coupling composed with a map is nonzero if a functional vanishing on the other
  channels does not vanish on the image.
* `DGG`, `DIT`, `DIG`, `DGT`, `DGE`, `DIE` : **the six couplings** `G′ ⊗ G = G′ + 2I′`, `I′ ⊗ T₂ = E₁′ + G′ + 2I′`,
  `I′ ⊗ G = E₁′ + 2G′ + 2I′ + E₂′`, `G′ ⊗ T₂ = G′ + I′ + E₂′`, `G′ ⊗ E₂′ = H + T₂`, `I′ ⊗ E₂′ = T₁ + H + G`. The maps
  are transvectants, the second copy of a channel through `(·, f12)₇` or `(·, f12)₉`; the maps onto `E₂′`, `T₂`, `G`
  are projections of `brI 7`, `brI 6`, nonzero by the functionals `φ7`, `φT`, `φG` (values at a few points). The
  values are computed by `tools/i4b_gen.py`, which writes this file.
-/

open MvPolynomial ComplexConjugate TensorProduct

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)]
  [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)} {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor anti W}

section Mult

variable {I : Type*} [Fintype I] [DecidableEq I] {c : I → C}

/-- **Maps onto irreducible channels, none a combination of the others by intertwiners, are jointly
surjective.** -/
lemma pi_surjM (hτ : ∀ x, Irreducible (τ x)) (a : ∀ i, W →ₗ[ℂ] X (c i)) (ha : ∀ i, Comm ω (τ (c i)) (a i))
    (hind : ∀ j (ψ : ∀ i, X (c i) →ₗ[ℂ] X (c j)), (∀ i, Comm (τ (c i)) (τ (c j)) (ψ i)) → ψ j = 0 →
      ¬ ∀ w, a j w = ∑ i, ψ i (a i w)) (s : Finset I) :
    ∀ v : ∀ i, X (c i), ∃ w, ∀ i ∈ s, a i w = v i := by
  induction s using Finset.induction_on with
  | empty => exact fun v => ⟨0, by simp⟩
  | insert j s hj ih =>
    let K : Submodule ℂ W :=
      { carrier := {w | ∀ i ∈ s, a i w = 0}
        add_mem' := fun hx hy i hi => by rw [map_add, hx i hi, hy i hi, add_zero]
        zero_mem' := fun i _ => map_zero _
        smul_mem' := fun c x hx i hi => by rw [map_smul, hx i hi, smul_zero] }
    have hK : ∀ g, ∀ w ∈ K, ω.op g w ∈ K := fun g w hw i hi => by
      rw [ha, show a i w = 0 from hw i hi, map_zero]
    have hImg : K.map (a j) = ⊤ := by
      rcases (hτ (c j)).2 (K.map (a j)) (by
        rintro g _ ⟨w, hw, rfl⟩
        exact ⟨ω.op g w, hK g w hw, ha j g w⟩) with h | h
      · exfalso
        have hvan : ∀ w w', (∀ k ∈ s, a k w = a k w') → a j w = a j w' := fun w w' hww => by
          have : w - w' ∈ K := fun k hk => by rw [map_sub, hww k hk, sub_self]
          have h1 : a j (w - w') ∈ K.map (a j) := ⟨_, this, rfl⟩
          rw [h, Submodule.mem_bot, map_sub, sub_eq_zero] at h1
          exact h1
        let sel : ∀ i, X (c i) → W := fun i v => Classical.choose (ih (Pi.single i v))
        have hsel : ∀ i v, ∀ k ∈ s, a k (sel i v) = Pi.single (M := fun i => X (c i)) i v k :=
          fun i v => Classical.choose_spec (ih (Pi.single i v))
        let ψ : ∀ i, X (c i) →ₗ[ℂ] X (c j) := fun i =>
          { toFun := fun v => a j (sel i v)
            map_add' := fun v v' => by
              rw [← map_add]
              exact hvan _ _ fun k hk => by
                rw [map_add, hsel _ _ k hk, hsel _ _ k hk, hsel _ _ k hk, Pi.single_add, Pi.add_apply]
            map_smul' := fun r v => by
              rw [RingHom.id_apply, ← map_smul]
              exact hvan _ _ fun k hk => by
                rw [map_smul, hsel _ _ k hk, hsel _ _ k hk, Pi.single_smul, Pi.smul_apply] }
        have hψ : ∀ i, Comm (τ (c i)) (τ (c j)) (ψ i) := fun i g v => by
          change a j (sel i ((τ (c i)).op g v)) = (τ (c j)).op g (a j (sel i v))
          rw [← ha]
          refine hvan _ _ fun k hk => ?_
          rw [ha, hsel _ _ k hk, hsel _ _ k hk]
          by_cases hki : k = i
          · subst hki
            simp
          · simp [Pi.single_eq_of_ne hki]
        have hsum : ∀ w, a j w = ∑ i ∈ s, ψ i (a i w) := fun w => by
          change a j w = ∑ i ∈ s, a j (sel i (a i w))
          rw [← map_sum]
          refine hvan _ _ fun k hk => ?_
          rw [map_sum, Finset.sum_eq_single k (fun i _ hik => by rw [hsel _ _ k hk, Pi.single_eq_of_ne' hik])
            (fun h' => absurd hk h'), hsel _ _ k hk, Pi.single_eq_same]
        let ψ' : ∀ i, X (c i) →ₗ[ℂ] X (c j) := fun i => if i ∈ s then ψ i else 0
        refine hind j ψ' (fun i => ?_) (by simp only [ψ', hj, ↓reduceIte]) fun w => ?_
        · by_cases hi : i ∈ s
          · simp only [ψ', hi, ↓reduceIte]
            exact hψ i
          · simp only [ψ', hi, ↓reduceIte]
            exact Comm.zero
        · rw [hsum w, ← Finset.sum_subset (Finset.subset_univ s) (f := fun i => ψ' i (a i w))
            (fun i _ hi => by simp only [ψ', hi, ↓reduceIte, LinearMap.zero_apply])]
          exact Finset.sum_congr rfl fun i hi => by simp only [ψ', hi, ↓reduceIte]
      · exact h
    intro v
    obtain ⟨w₀, hw₀⟩ := ih v
    obtain ⟨k, hk, hkv⟩ : ∃ k ∈ K, a j k = v j - a j w₀ := by
      have : v j - a j w₀ ∈ K.map (a j) := hImg ▸ Submodule.mem_top
      exact this
    refine ⟨w₀ + k, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [map_add, hkv, add_sub_cancel]
    · rw [map_add, hw₀ i hi, show a i k = 0 from hk i hi, add_zero]

end Mult

/-- **A projection of a coupling composed with a map is nonzero** if a functional vanishing on the other channels
does not vanish on the image. -/
lemma proj_ne {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
    (D : Decomp ω τ R) (x : C) (r : R x) {W' : Type*} [AddCommMonoid W'] [Module ℂ W'] (t : W' →ₗ[ℂ] W)
    (φ : W →ₗ[ℂ] ℂ) (hφ : ∀ i : Σ y, R y, i ≠ ⟨x, r⟩ → ∀ v, φ (D.b i.1 i.2 v) = 0) (w : W')
    (hw : φ (t w) ≠ 0) : D.a x r ∘ₗ t ≠ 0 := fun h => hw (by
  rw [← D.complete (t w), map_sum, Finset.sum_eq_single ⟨x, r⟩ (fun i _ hi => hφ i hi _)
    (fun h' => absurd (Finset.mem_univ _) h')]
  change φ (D.b x r ((D.a x r ∘ₗ t) w)) = 0
  rw [h, LinearMap.zero_apply, map_zero, map_zero])

variable [DecidableEq C] [Fintype C] {m : C → ℕ}

/-- **A complete set of couplings from maps onto the channels, with multiplicity**: `a x k : W → X x`, `k < m x`,
none a combination of the others by intertwiners, with the right total dimension. -/
noncomputable def decompOfM [∀ x, FiniteDimensional ℂ (X x)] [FiniteDimensional ℂ W] (hτ : ∀ x, Irreducible (τ x))
    (a : ∀ x, Fin (m x) → (W →ₗ[ℂ] X x)) (ha : ∀ x k, Comm ω (τ x) (a x k))
    (hind : ∀ (j : Σ x, Fin (m x)) (ψ : ∀ i : Σ x, Fin (m x), X i.1 →ₗ[ℂ] X j.1),
      (∀ i, Comm (τ i.1) (τ j.1) (ψ i)) → ψ j = 0 → ¬ ∀ w, a j.1 j.2 w = ∑ i, ψ i (a i.1 i.2 w))
    (hdim : ∑ i : Σ x, Fin (m x), Module.finrank ℂ (X i.1) = Module.finrank ℂ W) :
    Decomp ω τ (fun x => Fin (m x)) :=
  let A : W →ₗ[ℂ] ∀ i : Σ x, Fin (m x), X i.1 := LinearMap.pi fun i => a i.1 i.2
  have hs : Function.Surjective A := fun v => by
    obtain ⟨w, hw⟩ := pi_surjM (c := Sigma.fst) (fun x => hτ x) (fun i => a i.1 i.2) (fun i => ha i.1 i.2) hind
      Finset.univ v
    exact ⟨w, funext fun i => hw i (Finset.mem_univ i)⟩
  have hb : Function.Bijective A := ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_pi_fintype, hdim])).mpr hs, hs⟩
  let e := LinearEquiv.ofBijective A hb
  have he : ∀ i v (j : Σ x, Fin (m x)), a j.1 j.2 (e.symm (Pi.single i v)) =
      Pi.single (M := fun i : Σ x, Fin (m x) => X i.1) i v j := fun i v j =>
    congrFun (e.apply_symm_apply (Pi.single i v)) j
  { a := a
    b := fun x k => e.symm.toLinearMap ∘ₗ LinearMap.single ℂ (fun i : Σ x, Fin (m x) => X i.1) ⟨x, k⟩
    ha := ha
    hb := fun x k g v => by
      apply e.injective
      funext j
      change a j.1 j.2 (e.symm (Pi.single ⟨x, k⟩ ((τ x).op g v))) =
        a j.1 j.2 (ω.op g (e.symm (Pi.single ⟨x, k⟩ v)))
      rw [ha, he, he]
      by_cases hji : j = ⟨x, k⟩
      · subst hji
        simp
      · simp [Pi.single_eq_of_ne hji]
    complete := fun w => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_single, ← map_sum]
      rw [show (∑ i : Σ x, Fin (m x), Pi.single i (a i.1 i.2 w)) = A w from Finset.univ_sum_single (A w)]
      exact e.symm_apply_apply w
    orth := fun x r s v => by
      refine (he ⟨x, s⟩ v ⟨x, r⟩).trans ?_
      by_cases h : r = s
      · subst h
        simp
      · have hne : (⟨x, r⟩ : Σ x, Fin (m x)) ≠ ⟨x, s⟩ := fun e => h (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
        simp only [h, ↓reduceIte]
        exact Pi.single_eq_of_ne (M := fun i : Σ x, Fin (m x) => X i.1) hne v }

omit [DecidableEq C] in
/-- **For distinct channels with `D = ℝ`, the condition of `decompOfM` is the real linear independence of the maps
onto each channel.** -/
lemma hind_sigma {W' : Type*} [AddCommMonoid W'] [Module ℂ W'] (hτ : Distinct τ)
    (hD : ∀ x (f : X x →ₗ[ℂ] X x), Comm (τ x) (τ x) f → ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v)
    (a : ∀ x, Fin (m x) → (W' →ₗ[ℂ] X x))
    (hlin : ∀ x (r : Fin (m x) → ℝ), (∀ w, ∑ k, (r k : ℂ) • a x k w = 0) → r = 0) :
    ∀ (j : Σ x, Fin (m x)) (ψ : ∀ i : Σ x, Fin (m x), X i.1 →ₗ[ℂ] X j.1),
      (∀ i, Comm (τ i.1) (τ j.1) (ψ i)) → ψ j = 0 → ¬ ∀ w, a j.1 j.2 w = ∑ i, ψ i (a i.1 i.2 w) := by
  rintro ⟨x, l⟩ ψ hψ hj hrel
  have hz : ∀ (y : C) (k : Fin (m y)), y ≠ x → ψ ⟨y, k⟩ = 0 := fun y k hyx =>
    (schur (hτ.1 y) (hτ.1 x) _ (hψ ⟨y, k⟩)).resolve_right (hτ.2 y x hyx _ (hψ ⟨y, k⟩))
  have hr : ∀ k : Fin (m x), ∃ r : ℝ, ∀ v, ψ ⟨x, k⟩ v = (r : ℂ) • v := fun k => hD x _ (hψ ⟨x, k⟩)
  choose r hr using hr
  have hsum : ∀ w, ∑ i : Σ y, Fin (m y), ψ i (a i.1 i.2 w) = ∑ k, (r k : ℂ) • a x k w := fun w => by
    rw [Fintype.sum_sigma, Finset.sum_eq_single x (fun y _ hyx => Finset.sum_eq_zero fun k _ => by
      rw [hz y k hyx, LinearMap.zero_apply]) (fun h => absurd (Finset.mem_univ x) h)]
    exact Finset.sum_congr rfl fun k _ => hr k _
  have hrel' : ∀ w, a x l w = ∑ k, (r k : ℂ) • a x k w := fun w => (hrel w).trans (hsum w)
  have h0 := hlin x (fun k => r k - if k = l then 1 else 0) (fun w => by
    have e : ∑ k, (((r k - if k = l then 1 else 0 : ℝ)) : ℂ) • a x k w =
        ∑ k, ((r k : ℂ) • a x k w - if k = l then a x k w else 0) :=
      Finset.sum_congr rfl fun k _ => by split_ifs <;> simp [sub_smul]
    rw [Finset.sum_sub_distrib] at e
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at e
    rw [e, ← hrel', sub_self])
  have hl : r l = 1 := by
    have := congrFun h0 l
    simp only [↓reduceIte, Pi.zero_apply] at this
    linarith
  have := (hτ.1 x).1
  obtain ⟨v, hv⟩ := exists_ne (0 : X x)
  have := hr l v
  rw [hj, LinearMap.zero_apply, hl, Complex.ofReal_one, one_smul] at this
  exact hv this.symm

omit [DecidableEq C] [Fintype C] in
lemma ind0 {W' : Type*} [AddCommMonoid W'] [Module ℂ W'] {x : C} {n : ℕ} (g : Fin n → (W' →ₗ[ℂ] X x)) (hn : n = 0) :
    ∀ r : Fin n → ℝ, (∀ w, ∑ k, (r k : ℂ) • g k w = 0) → r = 0 := by
  subst hn
  exact fun _ _ => Subsingleton.elim _ _

omit [DecidableEq C] [Fintype C] in
lemma ind1 {W' : Type*} [AddCommMonoid W'] [Module ℂ W'] {x : C} {n : ℕ} (g : Fin n → (W' →ₗ[ℂ] X x))
    (hn : n = 1) (h : g ⟨0, by omega⟩ ≠ 0) :
    ∀ r : Fin n → ℝ, (∀ w, ∑ k, (r k : ℂ) • g k w = 0) → r = 0 := by
  subst hn
  intro r hr
  refine funext fun k => ?_
  obtain rfl : k = 0 := Subsingleton.elim _ _
  rw [Pi.zero_apply]
  by_contra h0
  refine h (LinearMap.ext fun w => ?_)
  have := hr w
  rw [Fin.sum_univ_one, smul_eq_zero] at this
  rw [LinearMap.zero_apply]
  exact this.resolve_left (by exact_mod_cast h0)

omit [DecidableEq C] [Fintype C] in
lemma ind2 {W' : Type*} [AddCommMonoid W'] [Module ℂ W'] {x : C} {n : ℕ} (g : Fin n → (W' →ₗ[ℂ] X x))
    (ℓ : X x →ₗ[ℂ] ℂ) (w₁ w₂ : W') (hn : n = 2)
    (h : ℓ (g ⟨0, by omega⟩ w₁) * ℓ (g ⟨1, by omega⟩ w₂) - ℓ (g ⟨0, by omega⟩ w₂) * ℓ (g ⟨1, by omega⟩ w₁) ≠ 0) :
    ∀ r : Fin n → ℝ, (∀ w, ∑ k, (r k : ℂ) • g k w = 0) → r = 0 := by
  subst hn
  replace h : ℓ (g 0 w₁) * ℓ (g 1 w₂) - ℓ (g 0 w₂) * ℓ (g 1 w₁) ≠ 0 := h
  intro r hr
  have e₁ := congrArg ℓ (hr w₁)
  have e₂ := congrArg ℓ (hr w₂)
  simp only [Fin.sum_univ_two, map_add, map_smul, smul_eq_mul, map_zero] at e₁ e₂
  have h0 : (r 0 : ℂ) = 0 := by
    have : (r 0 : ℂ) * (ℓ (g 0 w₁) * ℓ (g 1 w₂) - ℓ (g 0 w₂) * ℓ (g 1 w₁)) = 0 := by
      linear_combination ℓ (g 1 w₂) * e₁ - ℓ (g 1 w₁) * e₂
    exact (mul_eq_zero.mp this).resolve_right h
  have h1 : (r 1 : ℂ) = 0 := by
    have : (r 1 : ℂ) * (ℓ (g 0 w₁) * ℓ (g 1 w₂) - ℓ (g 0 w₂) * ℓ (g 1 w₁)) = 0 := by
      linear_combination ℓ (g 0 w₁) * e₂ - ℓ (g 0 w₂) * e₁
    exact (mul_eq_zero.mp this).resolve_right h
  funext k
  fin_cases k
  · simpa using h0
  · simpa using h1

end Corep

namespace IStar

open Corep Su2Corep SpinRestrict Trv

/-! ### Helpers -/

/-- Expand transvectants and evaluate. -/
macro "trv_num" : tactic =>
  `(tactic| (simp only [Trv.trv_succ, Trv.trv_zero]; norm_num [f12, MvPolynomial.pderiv_X, smul_eq_C_mul]))

/-- Evaluation at a point. -/
noncomputable def evAt (n : ℕ) (p : Fin 2 → ℂ) : V n →ₗ[ℂ] ℂ := (aeval p).toLinearMap ∘ₗ (V n).subtype

lemma evAt_apply (n : ℕ) (p : Fin 2 → ℂ) (v : V n) : evAt n p v = eval p v.1 := by
  simp [evAt]

/-- Evaluation at `x = y = 1`. -/
noncomputable abbrev ev (n : ℕ) : V n →ₗ[ℂ] ℂ := evAt n ![1, 1]

lemma ev_apply (n : ℕ) (v : V n) : ev n v = eval ![1, 1] v.1 := evAt_apply n _ v

lemma ne_of_ev {E : Type*} [AddCommGroup E] [Module ℂ E] {n : ℕ} (g : E →ₗ[ℂ] V n) (w : E) (h : ev n (g w) ≠ 0) :
    g ≠ 0 := fun h0 => h (by rw [h0, LinearMap.zero_apply, map_zero])

lemma vanish_span {n k : ℕ} (φ : V n →ₗ[ℂ] ℂ) (e : Fin k → V n) (h : ∀ i, φ (e i) = 0) {v : V n}
    (hv : v ∈ Submodule.span ℂ (Set.range e)) : φ v = 0 :=
  (Submodule.span_le (p := LinearMap.ker φ)).mpr (by rintro _ ⟨i, rfl⟩; exact h i) hv

/-- `spin n/2 ⊗ p → spin n/2 ⊗ spin m/2` for a subspace `p`. -/
noncomputable def inS (n : ℕ) {m : ℕ} (p : Submodule ℂ (V m)) : V n ⊗[ℂ] p →ₗ[ℂ] V n ⊗[ℂ] V m :=
  TensorProduct.map LinearMap.id p.subtype

lemma comm_inS (n : ℕ) {m : ℕ} (p : Submodule ℂ (V m)) (hp : ∀ g, ∀ v ∈ p, (spinH Istar m).op g v ∈ p) :
    Comm ((spinH Istar n).tprod (subCor (spinH Istar m) p hp)) ((spinH Istar n).tprod (spinH Istar m)) (inS n p) :=
  comm_of_tmul fun g u w => by
    rw [inS, TensorProduct.map_tmul, TensorProduct.map_tmul, tprod_tmul]
    rfl

lemma dimM (m : Ch → ℕ) : ∑ i : Σ x, Fin (m x), Module.finrank ℂ (XI i.1) = ∑ x, m x * dimI x := by
  rw [Fintype.sum_sigma]
  simp only [finrank_XI, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma dim_tens {m n : ℕ} (p : Submodule ℂ (V m)) {d : ℕ} (hp : Module.finrank ℂ p = d) :
    Module.finrank ℂ (V n ⊗[ℂ] p) = (n + 1) * d := by
  have : Module.Free ℂ p := Module.Free.of_divisionRing ℂ p
  rw [Module.finrank_tensorProduct, finrank_V, hp]

/-- Test vectors `xⁿ⁻ᵏ yᵏ ⊗ e j`. -/
noncomputable def tvG (n : ℕ) (k : Fin (n + 1)) (j : Fin 4) : V n ⊗[ℂ] pG :=
  mono n k ⊗ₜ ⟨eG j, Submodule.subset_span ⟨j, rfl⟩⟩
noncomputable def tvT (n : ℕ) (k : Fin (n + 1)) (j : Fin 3) : V n ⊗[ℂ] pT2 :=
  mono n k ⊗ₜ ⟨eT2 j, Submodule.subset_span ⟨j, rfl⟩⟩
noncomputable def tvE (n : ℕ) (k : Fin (n + 1)) (j : Fin 2) : V n ⊗[ℂ] pE2 :=
  mono n k ⊗ₜ ⟨eE2 j, Submodule.subset_span ⟨j, rfl⟩⟩

/-- The couplings of spins `3` and `7/2`. -/
noncomputable abbrev D6 := brI 6 (by norm_num)
noncomputable abbrev D7 := brI 7 (by norm_num)

/-! ### Functionals vanishing on the other channels -/

/-- A functional on `V 7` vanishing on the image of `bI₇`. -/
noncomputable def φ7 : V 7 →ₗ[ℂ] ℂ :=
  ((-1930) : ℂ) • evAt 7 ![1, 0] + ((-5640) : ℂ) • evAt 7 ![0, 1] + (280 : ℂ) • evAt 7 ![1, 1] + (260 : ℂ) • evAt 7 ![1,
    -1] + ((-35) : ℂ) • evAt 7 ![1, 2] + ((-19) : ℂ) • evAt 7 ![1, -2] + (4 : ℂ) • evAt 7 ![1, 3]
lemma φ7_apply (v : V 7) :
    φ7 v = (-1930) * eval ![1, 0] v.1 + (-5640) * eval ![0, 1] v.1 + 280 * eval ![1, 1] v.1 + 260 * eval ![1, -1] v.1 +
      (-35) * eval ![1, 2] v.1 + (-19) * eval ![1, -2] v.1 + 4 * eval ![1, 3] v.1 := by
  simp only [φ7, LinearMap.add_apply, LinearMap.smul_apply, evAt_apply, smul_eq_mul]

/-- A functional on `V 6` vanishing on `G`. -/
noncomputable def φT : V 6 →ₗ[ℂ] ℂ :=
  ((-4) : ℂ) • evAt 6 ![1, 0] + (4 : ℂ) • evAt 6 ![0, 1] + ((-1) : ℂ) • evAt 6 ![1, 1] + (1 : ℂ) • evAt 6 ![1, -1]
lemma φT_apply (v : V 6) :
    φT v = (-4) * eval ![1, 0] v.1 + 4 * eval ![0, 1] v.1 + (-1) * eval ![1, 1] v.1 + 1 * eval ![1, -1] v.1 := by
  simp only [φT, LinearMap.add_apply, LinearMap.smul_apply, evAt_apply, smul_eq_mul]

/-- A functional on `V 6` vanishing on `T₂`. -/
noncomputable def φG : V 6 →ₗ[ℂ] ℂ :=
  ((-2) : ℂ) • evAt 6 ![1, 0] + ((-2) : ℂ) • evAt 6 ![0, 1] + (1 : ℂ) • evAt 6 ![1, 1] + (1 : ℂ) • evAt 6 ![1, -1]
lemma φG_apply (v : V 6) :
    φG v = (-2) * eval ![1, 0] v.1 + (-2) * eval ![0, 1] v.1 + 1 * eval ![1, 1] v.1 + 1 * eval ![1, -1] v.1 := by
  simp only [φG, LinearMap.add_apply, LinearMap.smul_apply, evAt_apply, smul_eq_mul]

lemma φT_0 : φT (eG 0) = 0 := by
  rw [φT_apply, show (eG 0).1 = X 0 ^ 4 * X 1 ^ 2 from rfl]; norm_num [smul_eq_C_mul]
lemma φT_1 : φT (eG 1) = 0 := by
  rw [φT_apply, show (eG 1).1 = X 0 ^ 2 * X 1 ^ 4 from rfl]; norm_num [smul_eq_C_mul]
lemma φT_2 : φT (eG 2) = 0 := by
  rw [φT_apply, show (eG 2).1 = (2 : ℂ) • (X 0 ^ 5 * X 1 ^ 1) + X 0 ^ 0 * X 1 ^ 6 from rfl]; norm_num [smul_eq_C_mul]
lemma φT_3 : φT (eG 3) = 0 := by
  rw [φT_apply, show (eG 3).1 = X 0 ^ 6 * X 1 ^ 0 + (-2 : ℂ) • (X 0 ^ 1 * X 1 ^ 5) from rfl]; norm_num [smul_eq_C_mul]
lemma φT_span (v : pG) : φT v.1 = 0 :=
  vanish_span φT eG (fun i => by fin_cases i; exacts [φT_0, φT_1, φT_2, φT_3]) v.2

lemma φG_0 : φG (eT2 0) = 0 := by
  rw [φG_apply, show (eT2 0).1 = X 0 ^ 3 * X 1 ^ 3 from rfl]; norm_num [smul_eq_C_mul]
lemma φG_1 : φG (eT2 1) = 0 := by
  rw [φG_apply, show (eT2 1).1 = (3 : ℂ) • (X 0 ^ 5 * X 1 ^ 1) + (-1 : ℂ) • (X 0 ^ 0 * X 1 ^ 6) from rfl]
  norm_num [smul_eq_C_mul]
lemma φG_2 : φG (eT2 2) = 0 := by
  rw [φG_apply, show (eT2 2).1 = X 0 ^ 6 * X 1 ^ 0 + (3 : ℂ) • (X 0 ^ 1 * X 1 ^ 5) from rfl]; norm_num [smul_eq_C_mul]
lemma φG_span (v : pT2) : φG v.1 = 0 :=
  vanish_span φG eT2 (fun i => by fin_cases i; exacts [φG_0, φG_1, φG_2]) v.2

lemma φ7_bI_0 : φ7 (bI₇ (mono 5 0)) = 0 := by
  rw [φ7_apply, show (bI₇ (mono 5 0)).1 = trv 5 f12 (X 0 ^ 5 * X 1 ^ 0) from rfl]; trv_num
lemma φ7_bI_1 : φ7 (bI₇ (mono 5 1)) = 0 := by
  rw [φ7_apply, show (bI₇ (mono 5 1)).1 = trv 5 f12 (X 0 ^ 4 * X 1 ^ 1) from rfl]; trv_num
lemma φ7_bI_2 : φ7 (bI₇ (mono 5 2)) = 0 := by
  rw [φ7_apply, show (bI₇ (mono 5 2)).1 = trv 5 f12 (X 0 ^ 3 * X 1 ^ 2) from rfl]; trv_num
lemma φ7_bI_3 : φ7 (bI₇ (mono 5 3)) = 0 := by
  rw [φ7_apply, show (bI₇ (mono 5 3)).1 = trv 5 f12 (X 0 ^ 2 * X 1 ^ 3) from rfl]; trv_num
lemma φ7_bI_4 : φ7 (bI₇ (mono 5 4)) = 0 := by
  rw [φ7_apply, show (bI₇ (mono 5 4)).1 = trv 5 f12 (X 0 ^ 1 * X 1 ^ 4) from rfl]; trv_num
lemma φ7_bI_5 : φ7 (bI₇ (mono 5 5)) = 0 := by
  rw [φ7_apply, show (bI₇ (mono 5 5)).1 = trv 5 f12 (X 0 ^ 0 * X 1 ^ 5) from rfl]; trv_num
lemma φ7_bI (v : V 5) : φ7 (bI₇ v) = 0 :=
  vanish_span (φ7 ∘ₗ bI₇) (mono 5) (fun i => by
    fin_cases i; exacts [φ7_bI_0, φ7_bI_1, φ7_bI_2, φ7_bI_3, φ7_bI_4, φ7_bI_5]) (mono_span 5 v)

lemma hφ7 : ∀ i : Σ y, {j : Fin (kI 7) // cI 7 j = y}, i ≠ ⟨.e2, ⟨(1 : Fin 2), rfl⟩⟩ →
    ∀ v, φ7 (D7.b i.1 i.2 v) = 0 := by
  rintro ⟨y, j, rfl⟩ hne v
  fin_cases j
  · exact φ7_bI v
  · exact absurd rfl hne

lemma hφT : ∀ i : Σ y, {j : Fin (kI 6) // cI 6 j = y}, i ≠ ⟨.t2, ⟨(0 : Fin 2), rfl⟩⟩ →
    ∀ v, φT (D6.b i.1 i.2 v) = 0 := by
  rintro ⟨y, j, rfl⟩ hne v
  fin_cases j
  · exact absurd rfl hne
  · exact φT_span v

lemma hφG : ∀ i : Σ y, {j : Fin (kI 6) // cI 6 j = y}, i ≠ ⟨.g, ⟨(1 : Fin 2), rfl⟩⟩ →
    ∀ v, φG (D6.b i.1 i.2 v) = 0 := by
  rintro ⟨y, j, rfl⟩ hne v
  fin_cases j
  · exact φG_span v
  · exact absurd rfl hne

/-! ### `G′ ⊗ G = G′ + 2I′` -/

/-- The multiplicities of the channels in `G′ ⊗ G`. -/
def mGG : Ch → ℕ
  | .g' => 1
  | .i' => 2
  | _ => 0

/-- The maps of `G′ ⊗ G` onto its channels (transvectants, with `f12`). -/
noncomputable def bGG_g : V 3 ⊗[ℂ] pG →ₗ[ℂ] V 3 :=
  trvB 3 3 6 3 rfl ∘ₗ inS 3 pG
noncomputable def bGG_i0 : V 3 ⊗[ℂ] pG →ₗ[ℂ] V 5 :=
  trvB 2 3 6 5 rfl ∘ₗ inS 3 pG
noncomputable def bGG_i1 : V 3 ⊗[ℂ] pG →ₗ[ℂ] V 5 :=
  trvV 7 f12_hom 7 5 rfl ∘ₗ trvB 1 3 6 7 rfl ∘ₗ inS 3 pG

noncomputable def aGG : ∀ x, Fin (mGG x) → (V 3 ⊗[ℂ] pG →ₗ[ℂ] XI x)
  | .g' => ![bGG_g]
  | .i' => ![bGG_i0, bGG_i1]
  | .a | .e1 | .t1 | .h | .t2 | .g | .e2 => finZeroElim

lemma comm_aGG : ∀ x k, Comm ((spinH Istar 3).tprod cG) (τI x) (aGG x k)
  | .g', k => by
    fin_cases k
    exacts [(comm_trvB 3 3 6 3 rfl).comp (comm_inS 3 pG inv_G)]
  | .i', k => by
    fin_cases k
    exacts [(comm_trvB 2 3 6 5 rfl).comp (comm_inS 3 pG inv_G), (comm_f12 7 7 5 rfl).comp ((comm_trvB 1 3 6 7 rfl).comp
      (comm_inS 3 pG inv_G))]
  | .a, k | .e1, k | .t1, k | .h, k | .t2, k | .g, k | .e2, k => k.elim0

lemma ne_bGG_g : bGG_g ≠ 0 := ne_of_ev _ (tvG 3 1 0) (by
    rw [ev_apply, show (bGG_g (tvG 3 1 0)).1 = trv 3 (X 0 ^ 4 * X 1 ^ 2) (X 0 ^ 2 * X 1 ^ 1) from rfl]
    trv_num)
lemma vbGG_i0_0 : ev 5 (bGG_i0 (tvG 3 0 0)) = 12 := by
  rw [ev_apply, show (bGG_i0 (tvG 3 0 0)).1 = trv 2 (X 0 ^ 4 * X 1 ^ 2) (X 0 ^ 3 * X 1 ^ 0) from rfl]; trv_num
lemma vbGG_i0_1 : ev 5 (bGG_i0 (tvG 3 1 0)) = (-28) := by
  rw [ev_apply, show (bGG_i0 (tvG 3 1 0)).1 = trv 2 (X 0 ^ 4 * X 1 ^ 2) (X 0 ^ 2 * X 1 ^ 1) from rfl]; trv_num
lemma vbGG_i1_0 : ev 5 (bGG_i1 (tvG 3 0 0)) = 8622028800 := by
  rw [ev_apply, show (bGG_i1 (tvG 3 0 0)).1 = trv 7 f12 (trv 1 (X 0 ^ 4 * X 1 ^ 2) (X 0 ^ 3 * X 1 ^ 0)) from rfl]
  trv_num
lemma vbGG_i1_1 : ev 5 (bGG_i1 (tvG 3 1 0)) = 0 := by
  rw [ev_apply, show (bGG_i1 (tvG 3 1 0)).1 = trv 7 f12 (trv 1 (X 0 ^ 4 * X 1 ^ 2) (X 0 ^ 2 * X 1 ^ 1)) from rfl]
  trv_num
lemma dGG_i : ev 5 (bGG_i0 (tvG 3 0 0)) * ev 5 (bGG_i1 (tvG 3 1 0)) -
    ev 5 (bGG_i0 (tvG 3 1 0)) * ev 5 (bGG_i1 (tvG 3 0 0)) ≠ 0 := by
  rw [vbGG_i0_0, vbGG_i1_1, vbGG_i0_1, vbGG_i1_0]; norm_num

lemma lin_aGG : ∀ x (r : Fin (mGG x) → ℝ), (∀ w, ∑ k, (r k : ℂ) • aGG x k w = 0) → r = 0 := by
  intro x
  cases x
  case g' => exact ind1 (X := XI) (aGG .g') rfl ne_bGG_g
  case i' => exact ind2 (X := XI) (aGG .i') (ev 5) (tvG 3 0 0) (tvG 3 1 0) rfl dGG_i
  all_goals exact ind0 (X := XI) _ rfl

/-- **G′ ⊗ G = G′ + 2I′**. -/
noncomputable def DGG : Decomp ((spinH Istar 3).tprod cG) τI (fun x => Fin (mGG x)) :=
  decompOfM (ω := (spinH Istar 3).tprod cG) irrI aGG comm_aGG
    (hind_sigma distinct (fun x _ hf => endo_real x hf) aGG lin_aGG) (by rw [dimM, dim_tens pG finrank_G]; rfl)

/-! ### `I′ ⊗ T₂ = E₁′ + G′ + 2I′` -/

/-- The multiplicities of the channels in `I′ ⊗ T₂`. -/
def mIT : Ch → ℕ
  | .e1 => 1
  | .g' => 1
  | .i' => 2
  | _ => 0

/-- The maps of `I′ ⊗ T₂` onto its channels (transvectants, with `f12`). -/
noncomputable def bIT_e1 : V 5 ⊗[ℂ] pT2 →ₗ[ℂ] V 1 :=
  trvB 5 5 6 1 rfl ∘ₗ inS 5 pT2
noncomputable def bIT_g : V 5 ⊗[ℂ] pT2 →ₗ[ℂ] V 3 :=
  trvB 4 5 6 3 rfl ∘ₗ inS 5 pT2
noncomputable def bIT_i0 : V 5 ⊗[ℂ] pT2 →ₗ[ℂ] V 5 :=
  trvB 3 5 6 5 rfl ∘ₗ inS 5 pT2
noncomputable def bIT_i1 : V 5 ⊗[ℂ] pT2 →ₗ[ℂ] V 5 :=
  trvV 7 f12_hom 7 5 rfl ∘ₗ trvB 2 5 6 7 rfl ∘ₗ inS 5 pT2

noncomputable def aIT : ∀ x, Fin (mIT x) → (V 5 ⊗[ℂ] pT2 →ₗ[ℂ] XI x)
  | .e1 => ![bIT_e1]
  | .g' => ![bIT_g]
  | .i' => ![bIT_i0, bIT_i1]
  | .a | .t1 | .h | .t2 | .g | .e2 => finZeroElim

lemma comm_aIT : ∀ x k, Comm ((spinH Istar 5).tprod cT2) (τI x) (aIT x k)
  | .e1, k => by
    fin_cases k
    exacts [(comm_trvB 5 5 6 1 rfl).comp (comm_inS 5 pT2 inv_T2)]
  | .g', k => by
    fin_cases k
    exacts [(comm_trvB 4 5 6 3 rfl).comp (comm_inS 5 pT2 inv_T2)]
  | .i', k => by
    fin_cases k
    exacts [(comm_trvB 3 5 6 5 rfl).comp (comm_inS 5 pT2 inv_T2), (comm_f12 7 7 5 rfl).comp ((comm_trvB 2 5 6 7
      rfl).comp (comm_inS 5 pT2 inv_T2))]
  | .a, k | .t1, k | .h, k | .t2, k | .g, k | .e2, k => k.elim0

lemma ne_bIT_e1 : bIT_e1 ≠ 0 := ne_of_ev _ (tvT 5 2 0) (by
    rw [ev_apply, show (bIT_e1 (tvT 5 2 0)).1 = trv 5 (X 0 ^ 3 * X 1 ^ 3) (X 0 ^ 3 * X 1 ^ 2) from rfl]
    trv_num)
lemma ne_bIT_g : bIT_g ≠ 0 := ne_of_ev _ (tvT 5 1 0) (by
    rw [ev_apply, show (bIT_g (tvT 5 1 0)).1 = trv 4 (X 0 ^ 3 * X 1 ^ 3) (X 0 ^ 4 * X 1 ^ 1) from rfl]
    trv_num)
lemma vbIT_i0_0 : ev 5 (bIT_i0 (tvT 5 0 0)) = 360 := by
  rw [ev_apply, show (bIT_i0 (tvT 5 0 0)).1 = trv 3 (X 0 ^ 3 * X 1 ^ 3) (X 0 ^ 5 * X 1 ^ 0) from rfl]; trv_num
lemma vbIT_i0_1 : ev 5 (bIT_i0 (tvT 5 1 0)) = (-504) := by
  rw [ev_apply, show (bIT_i0 (tvT 5 1 0)).1 = trv 3 (X 0 ^ 3 * X 1 ^ 3) (X 0 ^ 4 * X 1 ^ 1) from rfl]; trv_num
lemma vbIT_i1_0 : ev 5 (bIT_i1 (tvT 5 0 0)) = 172440576000 := by
  rw [ev_apply, show (bIT_i1 (tvT 5 0 0)).1 = trv 7 f12 (trv 2 (X 0 ^ 3 * X 1 ^ 3) (X 0 ^ 5 * X 1 ^ 0)) from rfl]
  trv_num
lemma vbIT_i1_1 : ev 5 (bIT_i1 (tvT 5 1 0)) = 0 := by
  rw [ev_apply, show (bIT_i1 (tvT 5 1 0)).1 = trv 7 f12 (trv 2 (X 0 ^ 3 * X 1 ^ 3) (X 0 ^ 4 * X 1 ^ 1)) from rfl]
  trv_num
lemma dIT_i : ev 5 (bIT_i0 (tvT 5 0 0)) * ev 5 (bIT_i1 (tvT 5 1 0)) -
    ev 5 (bIT_i0 (tvT 5 1 0)) * ev 5 (bIT_i1 (tvT 5 0 0)) ≠ 0 := by
  rw [vbIT_i0_0, vbIT_i1_1, vbIT_i0_1, vbIT_i1_0]; norm_num

lemma lin_aIT : ∀ x (r : Fin (mIT x) → ℝ), (∀ w, ∑ k, (r k : ℂ) • aIT x k w = 0) → r = 0 := by
  intro x
  cases x
  case e1 => exact ind1 (X := XI) (aIT .e1) rfl ne_bIT_e1
  case g' => exact ind1 (X := XI) (aIT .g') rfl ne_bIT_g
  case i' => exact ind2 (X := XI) (aIT .i') (ev 5) (tvT 5 0 0) (tvT 5 1 0) rfl dIT_i
  all_goals exact ind0 (X := XI) _ rfl

/-- **I′ ⊗ T₂ = E₁′ + G′ + 2I′**. -/
noncomputable def DIT : Decomp ((spinH Istar 5).tprod cT2) τI (fun x => Fin (mIT x)) :=
  decompOfM (ω := (spinH Istar 5).tprod cT2) irrI aIT comm_aIT
    (hind_sigma distinct (fun x _ hf => endo_real x hf) aIT lin_aIT) (by rw [dimM, dim_tens pT2 finrank_T2]; rfl)

/-! ### `I′ ⊗ G = E₁′ + 2G′ + 2I′ + E₂′` -/

/-- The multiplicities of the channels in `I′ ⊗ G`. -/
def mIG : Ch → ℕ
  | .e1 => 1
  | .g' => 2
  | .i' => 2
  | .e2 => 1
  | _ => 0

/-- The maps of `I′ ⊗ G` onto its channels (transvectants, with `f12`). -/
noncomputable def bIG_e1 : V 5 ⊗[ℂ] pG →ₗ[ℂ] V 1 :=
  trvB 5 5 6 1 rfl ∘ₗ inS 5 pG
noncomputable def bIG_g0 : V 5 ⊗[ℂ] pG →ₗ[ℂ] V 3 :=
  trvB 4 5 6 3 rfl ∘ₗ inS 5 pG
noncomputable def bIG_g1 : V 5 ⊗[ℂ] pG →ₗ[ℂ] V 3 :=
  trvV 9 f12_hom 9 3 rfl ∘ₗ trvB 1 5 6 9 rfl ∘ₗ inS 5 pG
noncomputable def bIG_i0 : V 5 ⊗[ℂ] pG →ₗ[ℂ] V 5 :=
  trvB 3 5 6 5 rfl ∘ₗ inS 5 pG
noncomputable def bIG_i1 : V 5 ⊗[ℂ] pG →ₗ[ℂ] V 5 :=
  trvV 7 f12_hom 7 5 rfl ∘ₗ trvB 2 5 6 7 rfl ∘ₗ inS 5 pG
noncomputable def bIG_e2 : V 5 ⊗[ℂ] pG →ₗ[ℂ] XI .e2 :=
  D7.a .e2 ⟨(1 : Fin 2), rfl⟩ ∘ₗ trvB 2 5 6 7 rfl ∘ₗ inS 5 pG

noncomputable def aIG : ∀ x, Fin (mIG x) → (V 5 ⊗[ℂ] pG →ₗ[ℂ] XI x)
  | .e1 => ![bIG_e1]
  | .g' => ![bIG_g0, bIG_g1]
  | .i' => ![bIG_i0, bIG_i1]
  | .e2 => ![bIG_e2]
  | .a | .t1 | .h | .t2 | .g => finZeroElim

lemma comm_aIG : ∀ x k, Comm ((spinH Istar 5).tprod cG) (τI x) (aIG x k)
  | .e1, k => by
    fin_cases k
    exacts [(comm_trvB 5 5 6 1 rfl).comp (comm_inS 5 pG inv_G)]
  | .g', k => by
    fin_cases k
    exacts [(comm_trvB 4 5 6 3 rfl).comp (comm_inS 5 pG inv_G), (comm_f12 9 9 3 rfl).comp ((comm_trvB 1 5 6 9 rfl).comp
      (comm_inS 5 pG inv_G))]
  | .i', k => by
    fin_cases k
    exacts [(comm_trvB 3 5 6 5 rfl).comp (comm_inS 5 pG inv_G), (comm_f12 7 7 5 rfl).comp ((comm_trvB 2 5 6 7 rfl).comp
      (comm_inS 5 pG inv_G))]
  | .e2, k => by
    fin_cases k
    exacts [(D7.ha .e2 ⟨(1 : Fin 2), rfl⟩).comp ((comm_trvB 2 5 6 7 rfl).comp (comm_inS 5 pG inv_G))]
  | .a, k | .t1, k | .h, k | .t2, k | .g, k => k.elim0

lemma ne_bIG_e1 : bIG_e1 ≠ 0 := ne_of_ev _ (tvG 5 3 0) (by
    rw [ev_apply, show (bIG_e1 (tvG 5 3 0)).1 = trv 5 (X 0 ^ 4 * X 1 ^ 2) (X 0 ^ 2 * X 1 ^ 3) from rfl]
    trv_num)
lemma vbIG_g0_0 : ev 3 (bIG_g0 (tvG 5 0 0)) = 0 := by
  rw [ev_apply, show (bIG_g0 (tvG 5 0 0)).1 = trv 4 (X 0 ^ 4 * X 1 ^ 2) (X 0 ^ 5 * X 1 ^ 0) from rfl]; trv_num
lemma vbIG_g0_1 : ev 3 (bIG_g0 (tvG 5 2 0)) = 1728 := by
  rw [ev_apply, show (bIG_g0 (tvG 5 2 0)).1 = trv 4 (X 0 ^ 4 * X 1 ^ 2) (X 0 ^ 3 * X 1 ^ 2) from rfl]; trv_num
set_option maxHeartbeats 1000000 in
lemma vbIG_g1_0 : ev 3 (bIG_g1 (tvG 5 0 0)) = 24141680640000 := by
  rw [ev_apply, show (bIG_g1 (tvG 5 0 0)).1 = trv 9 f12 (trv 1 (X 0 ^ 4 * X 1 ^ 2) (X 0 ^ 5 * X 1 ^ 0)) from rfl]
  trv_num
set_option maxHeartbeats 1000000 in
lemma vbIG_g1_1 : ev 3 (bIG_g1 (tvG 5 2 0)) = 689762304000 := by
  rw [ev_apply, show (bIG_g1 (tvG 5 2 0)).1 = trv 9 f12 (trv 1 (X 0 ^ 4 * X 1 ^ 2) (X 0 ^ 3 * X 1 ^ 2)) from rfl]
  trv_num
lemma dIG_g : ev 3 (bIG_g0 (tvG 5 0 0)) * ev 3 (bIG_g1 (tvG 5 2 0)) -
    ev 3 (bIG_g0 (tvG 5 2 0)) * ev 3 (bIG_g1 (tvG 5 0 0)) ≠ 0 := by
  rw [vbIG_g0_0, vbIG_g1_1, vbIG_g0_1, vbIG_g1_0]; norm_num
lemma vbIG_i0_0 : ev 5 (bIG_i0 (tvG 5 0 0)) = 0 := by
  rw [ev_apply, show (bIG_i0 (tvG 5 0 0)).1 = trv 3 (X 0 ^ 4 * X 1 ^ 2) (X 0 ^ 5 * X 1 ^ 0) from rfl]; trv_num
lemma vbIG_i0_1 : ev 5 (bIG_i0 (tvG 5 1 0)) = (-288) := by
  rw [ev_apply, show (bIG_i0 (tvG 5 1 0)).1 = trv 3 (X 0 ^ 4 * X 1 ^ 2) (X 0 ^ 4 * X 1 ^ 1) from rfl]; trv_num
lemma vbIG_i1_0 : ev 5 (bIG_i1 (tvG 5 0 0)) = (-335301120000) := by
  rw [ev_apply, show (bIG_i1 (tvG 5 0 0)).1 = trv 7 f12 (trv 2 (X 0 ^ 4 * X 1 ^ 2) (X 0 ^ 5 * X 1 ^ 0)) from rfl]
  trv_num
lemma vbIG_i1_1 : ev 5 (bIG_i1 (tvG 5 1 0)) = (-57480192000) := by
  rw [ev_apply, show (bIG_i1 (tvG 5 1 0)).1 = trv 7 f12 (trv 2 (X 0 ^ 4 * X 1 ^ 2) (X 0 ^ 4 * X 1 ^ 1)) from rfl]
  trv_num
lemma dIG_i : ev 5 (bIG_i0 (tvG 5 0 0)) * ev 5 (bIG_i1 (tvG 5 1 0)) -
    ev 5 (bIG_i0 (tvG 5 1 0)) * ev 5 (bIG_i1 (tvG 5 0 0)) ≠ 0 := by
  rw [vbIG_i0_0, vbIG_i1_1, vbIG_i0_1, vbIG_i1_0]; norm_num
lemma ne_bIG_e2 : bIG_e2 ≠ 0 :=
  proj_ne D7 .e2 ⟨(1 : Fin 2), rfl⟩ (trvB 2 5 6 7 rfl ∘ₗ inS 5 pG) φ7 hφ7 (tvG 5 0 0) (by
    rw [φ7_apply, show ((trvB 2 5 6 7 rfl ∘ₗ inS 5 pG) (tvG 5 0 0)).1 = trv 2 (X 0 ^ 4 * X 1 ^ 2) (X 0 ^ 5 * X 1 ^ 0)
      from rfl]
    trv_num)

lemma lin_aIG : ∀ x (r : Fin (mIG x) → ℝ), (∀ w, ∑ k, (r k : ℂ) • aIG x k w = 0) → r = 0 := by
  intro x
  cases x
  case e1 => exact ind1 (X := XI) (aIG .e1) rfl ne_bIG_e1
  case g' => exact ind2 (X := XI) (aIG .g') (ev 3) (tvG 5 0 0) (tvG 5 2 0) rfl dIG_g
  case i' => exact ind2 (X := XI) (aIG .i') (ev 5) (tvG 5 0 0) (tvG 5 1 0) rfl dIG_i
  case e2 => exact ind1 (X := XI) (aIG .e2) rfl ne_bIG_e2
  all_goals exact ind0 (X := XI) _ rfl

/-- **I′ ⊗ G = E₁′ + 2G′ + 2I′ + E₂′**. -/
noncomputable def DIG : Decomp ((spinH Istar 5).tprod cG) τI (fun x => Fin (mIG x)) :=
  decompOfM (ω := (spinH Istar 5).tprod cG) irrI aIG comm_aIG
    (hind_sigma distinct (fun x _ hf => endo_real x hf) aIG lin_aIG) (by rw [dimM, dim_tens pG finrank_G]; rfl)

/-! ### `G′ ⊗ T₂ = G′ + I′ + E₂′` -/

/-- The multiplicities of the channels in `G′ ⊗ T₂`. -/
def mGT : Ch → ℕ
  | .g' => 1
  | .i' => 1
  | .e2 => 1
  | _ => 0

/-- The maps of `G′ ⊗ T₂` onto its channels (transvectants, with `f12`). -/
noncomputable def bGT_g : V 3 ⊗[ℂ] pT2 →ₗ[ℂ] V 3 :=
  trvB 3 3 6 3 rfl ∘ₗ inS 3 pT2
noncomputable def bGT_i : V 3 ⊗[ℂ] pT2 →ₗ[ℂ] V 5 :=
  trvB 2 3 6 5 rfl ∘ₗ inS 3 pT2
noncomputable def bGT_e2 : V 3 ⊗[ℂ] pT2 →ₗ[ℂ] XI .e2 :=
  D7.a .e2 ⟨(1 : Fin 2), rfl⟩ ∘ₗ trvB 1 3 6 7 rfl ∘ₗ inS 3 pT2

noncomputable def aGT : ∀ x, Fin (mGT x) → (V 3 ⊗[ℂ] pT2 →ₗ[ℂ] XI x)
  | .g' => ![bGT_g]
  | .i' => ![bGT_i]
  | .e2 => ![bGT_e2]
  | .a | .e1 | .t1 | .h | .t2 | .g => finZeroElim

lemma comm_aGT : ∀ x k, Comm ((spinH Istar 3).tprod cT2) (τI x) (aGT x k)
  | .g', k => by
    fin_cases k
    exacts [(comm_trvB 3 3 6 3 rfl).comp (comm_inS 3 pT2 inv_T2)]
  | .i', k => by
    fin_cases k
    exacts [(comm_trvB 2 3 6 5 rfl).comp (comm_inS 3 pT2 inv_T2)]
  | .e2, k => by
    fin_cases k
    exacts [(D7.ha .e2 ⟨(1 : Fin 2), rfl⟩).comp ((comm_trvB 1 3 6 7 rfl).comp (comm_inS 3 pT2 inv_T2))]
  | .a, k | .e1, k | .t1, k | .h, k | .t2, k | .g, k => k.elim0

lemma ne_bGT_g : bGT_g ≠ 0 := ne_of_ev _ (tvT 3 0 0) (by
    rw [ev_apply, show (bGT_g (tvT 3 0 0)).1 = trv 3 (X 0 ^ 3 * X 1 ^ 3) (X 0 ^ 3 * X 1 ^ 0) from rfl]
    trv_num)
lemma ne_bGT_i : bGT_i ≠ 0 := ne_of_ev _ (tvT 3 0 0) (by
    rw [ev_apply, show (bGT_i (tvT 3 0 0)).1 = trv 2 (X 0 ^ 3 * X 1 ^ 3) (X 0 ^ 3 * X 1 ^ 0) from rfl]
    trv_num)
lemma ne_bGT_e2 : bGT_e2 ≠ 0 :=
  proj_ne D7 .e2 ⟨(1 : Fin 2), rfl⟩ (trvB 1 3 6 7 rfl ∘ₗ inS 3 pT2) φ7 hφ7 (tvT 3 0 0) (by
    rw [φ7_apply, show ((trvB 1 3 6 7 rfl ∘ₗ inS 3 pT2) (tvT 3 0 0)).1 = trv 1 (X 0 ^ 3 * X 1 ^ 3) (X 0 ^ 3 * X 1 ^ 0)
      from rfl]
    trv_num)

lemma lin_aGT : ∀ x (r : Fin (mGT x) → ℝ), (∀ w, ∑ k, (r k : ℂ) • aGT x k w = 0) → r = 0 := by
  intro x
  cases x
  case g' => exact ind1 (X := XI) (aGT .g') rfl ne_bGT_g
  case i' => exact ind1 (X := XI) (aGT .i') rfl ne_bGT_i
  case e2 => exact ind1 (X := XI) (aGT .e2) rfl ne_bGT_e2
  all_goals exact ind0 (X := XI) _ rfl

/-- **G′ ⊗ T₂ = G′ + I′ + E₂′**. -/
noncomputable def DGT : Decomp ((spinH Istar 3).tprod cT2) τI (fun x => Fin (mGT x)) :=
  decompOfM (ω := (spinH Istar 3).tprod cT2) irrI aGT comm_aGT
    (hind_sigma distinct (fun x _ hf => endo_real x hf) aGT lin_aGT) (by rw [dimM, dim_tens pT2 finrank_T2]; rfl)

/-! ### `G′ ⊗ E₂′ = H + T₂` -/

/-- The multiplicities of the channels in `G′ ⊗ E₂′`. -/
def mGE : Ch → ℕ
  | .h => 1
  | .t2 => 1
  | _ => 0

/-- The maps of `G′ ⊗ E₂′` onto its channels (transvectants, with `f12`). -/
noncomputable def bGE_h : V 3 ⊗[ℂ] pE2 →ₗ[ℂ] V 4 :=
  trvB 3 3 7 4 rfl ∘ₗ inS 3 pE2
noncomputable def bGE_t2 : V 3 ⊗[ℂ] pE2 →ₗ[ℂ] XI .t2 :=
  D6.a .t2 ⟨(0 : Fin 2), rfl⟩ ∘ₗ trvB 2 3 7 6 rfl ∘ₗ inS 3 pE2

noncomputable def aGE : ∀ x, Fin (mGE x) → (V 3 ⊗[ℂ] pE2 →ₗ[ℂ] XI x)
  | .h => ![bGE_h]
  | .t2 => ![bGE_t2]
  | .a | .e1 | .t1 | .g' | .i' | .g | .e2 => finZeroElim

lemma comm_aGE : ∀ x k, Comm ((spinH Istar 3).tprod cE2) (τI x) (aGE x k)
  | .h, k => by
    fin_cases k
    exacts [(comm_trvB 3 3 7 4 rfl).comp (comm_inS 3 pE2 inv_E2)]
  | .t2, k => by
    fin_cases k
    exacts [(D6.ha .t2 ⟨(0 : Fin 2), rfl⟩).comp ((comm_trvB 2 3 7 6 rfl).comp (comm_inS 3 pE2 inv_E2))]
  | .a, k | .e1, k | .t1, k | .g', k | .i', k | .g, k | .e2, k => k.elim0

lemma ne_bGE_h : bGE_h ≠ 0 := ne_of_ev _ (tvE 3 0 0) (by
    rw [ev_apply, show (bGE_h (tvE 3 0 0)).1 = trv 3 (X 0 ^ 7 * X 1 ^ 0 + (-7 : ℂ) • (X 0 ^ 2 * X 1 ^ 5)) (X 0 ^ 3 * X 1
      ^ 0) from rfl]
    trv_num)
lemma ne_bGE_t2 : bGE_t2 ≠ 0 :=
  proj_ne D6 .t2 ⟨(0 : Fin 2), rfl⟩ (trvB 2 3 7 6 rfl ∘ₗ inS 3 pE2) φT hφT (tvE 3 0 0) (by
    rw [φT_apply, show ((trvB 2 3 7 6 rfl ∘ₗ inS 3 pE2) (tvE 3 0 0)).1 = trv 2 (X 0 ^ 7 * X 1 ^ 0 + (-7 : ℂ) • (X 0 ^ 2
      * X 1 ^ 5)) (X 0 ^ 3 * X 1 ^ 0) from rfl]
    trv_num)

lemma lin_aGE : ∀ x (r : Fin (mGE x) → ℝ), (∀ w, ∑ k, (r k : ℂ) • aGE x k w = 0) → r = 0 := by
  intro x
  cases x
  case h => exact ind1 (X := XI) (aGE .h) rfl ne_bGE_h
  case t2 => exact ind1 (X := XI) (aGE .t2) rfl ne_bGE_t2
  all_goals exact ind0 (X := XI) _ rfl

/-- **G′ ⊗ E₂′ = H + T₂**. -/
noncomputable def DGE : Decomp ((spinH Istar 3).tprod cE2) τI (fun x => Fin (mGE x)) :=
  decompOfM (ω := (spinH Istar 3).tprod cE2) irrI aGE comm_aGE
    (hind_sigma distinct (fun x _ hf => endo_real x hf) aGE lin_aGE) (by rw [dimM, dim_tens pE2 finrank_E2]; rfl)

/-! ### `I′ ⊗ E₂′ = T₁ + H + G` -/

/-- The multiplicities of the channels in `I′ ⊗ E₂′`. -/
def mIE : Ch → ℕ
  | .t1 => 1
  | .h => 1
  | .g => 1
  | _ => 0

/-- The maps of `I′ ⊗ E₂′` onto its channels (transvectants, with `f12`). -/
noncomputable def bIE_t1 : V 5 ⊗[ℂ] pE2 →ₗ[ℂ] V 2 :=
  trvB 5 5 7 2 rfl ∘ₗ inS 5 pE2
noncomputable def bIE_h : V 5 ⊗[ℂ] pE2 →ₗ[ℂ] V 4 :=
  trvB 4 5 7 4 rfl ∘ₗ inS 5 pE2
noncomputable def bIE_g : V 5 ⊗[ℂ] pE2 →ₗ[ℂ] XI .g :=
  D6.a .g ⟨(1 : Fin 2), rfl⟩ ∘ₗ trvB 3 5 7 6 rfl ∘ₗ inS 5 pE2

noncomputable def aIE : ∀ x, Fin (mIE x) → (V 5 ⊗[ℂ] pE2 →ₗ[ℂ] XI x)
  | .t1 => ![bIE_t1]
  | .h => ![bIE_h]
  | .g => ![bIE_g]
  | .a | .e1 | .g' | .i' | .t2 | .e2 => finZeroElim

lemma comm_aIE : ∀ x k, Comm ((spinH Istar 5).tprod cE2) (τI x) (aIE x k)
  | .t1, k => by
    fin_cases k
    exacts [(comm_trvB 5 5 7 2 rfl).comp (comm_inS 5 pE2 inv_E2)]
  | .h, k => by
    fin_cases k
    exacts [(comm_trvB 4 5 7 4 rfl).comp (comm_inS 5 pE2 inv_E2)]
  | .g, k => by
    fin_cases k
    exacts [(D6.ha .g ⟨(1 : Fin 2), rfl⟩).comp ((comm_trvB 3 5 7 6 rfl).comp (comm_inS 5 pE2 inv_E2))]
  | .a, k | .e1, k | .g', k | .i', k | .t2, k | .e2, k => k.elim0

lemma ne_bIE_t1 : bIE_t1 ≠ 0 := ne_of_ev _ (tvE 5 0 0) (by
    rw [ev_apply, show (bIE_t1 (tvE 5 0 0)).1 = trv 5 (X 0 ^ 7 * X 1 ^ 0 + (-7 : ℂ) • (X 0 ^ 2 * X 1 ^ 5)) (X 0 ^ 5 * X
      1 ^ 0) from rfl]
    trv_num)
lemma ne_bIE_h : bIE_h ≠ 0 := ne_of_ev _ (tvE 5 0 0) (by
    rw [ev_apply, show (bIE_h (tvE 5 0 0)).1 = trv 4 (X 0 ^ 7 * X 1 ^ 0 + (-7 : ℂ) • (X 0 ^ 2 * X 1 ^ 5)) (X 0 ^ 5 * X 1
      ^ 0) from rfl]
    trv_num)
lemma ne_bIE_g : bIE_g ≠ 0 :=
  proj_ne D6 .g ⟨(1 : Fin 2), rfl⟩ (trvB 3 5 7 6 rfl ∘ₗ inS 5 pE2) φG hφG (tvE 5 0 0) (by
    rw [φG_apply, show ((trvB 3 5 7 6 rfl ∘ₗ inS 5 pE2) (tvE 5 0 0)).1 = trv 3 (X 0 ^ 7 * X 1 ^ 0 + (-7 : ℂ) • (X 0 ^ 2
      * X 1 ^ 5)) (X 0 ^ 5 * X 1 ^ 0) from rfl]
    trv_num)

lemma lin_aIE : ∀ x (r : Fin (mIE x) → ℝ), (∀ w, ∑ k, (r k : ℂ) • aIE x k w = 0) → r = 0 := by
  intro x
  cases x
  case t1 => exact ind1 (X := XI) (aIE .t1) rfl ne_bIE_t1
  case h => exact ind1 (X := XI) (aIE .h) rfl ne_bIE_h
  case g => exact ind1 (X := XI) (aIE .g) rfl ne_bIE_g
  all_goals exact ind0 (X := XI) _ rfl

/-- **I′ ⊗ E₂′ = T₁ + H + G**. -/
noncomputable def DIE : Decomp ((spinH Istar 5).tprod cE2) τI (fun x => Fin (mIE x)) :=
  decompOfM (ω := (spinH Istar 5).tprod cE2) irrI aIE comm_aIE
    (hind_sigma distinct (fun x _ hf => endo_real x hf) aIE lin_aIE) (by rw [dimM, dim_tens pE2 finrank_E2]; rfl)

end IStar
