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

@BODY_PHI@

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

@BODY_PROD@

end IStar
