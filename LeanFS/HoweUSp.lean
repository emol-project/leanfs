import LeanFS.HoweSpIrr

/-!
# Howe duality, the symplectic side: `P_m` is irreducible under the compact form `USp` (stages 211b, 212)

`HoweSpIrr` proves that `P_m` is irreducible under the complex group `SpG β`. Physical time reversal `t` (antilinear,
`t² = -1`, `β(t u, t w) = conj β(u, w)`) picks the compact form `USp = {g ∈ SpG β | g t = t g}`. Its elements are
not unipotent, so the transvections of `HoweSpIrr` are not available; instead:

* `rk1`, **`map_rk1`** : for `P m = -β(w, m) a`, **`⋀(1 + μ P) = 1 + μ N`** with `N x = -a ∧ ι(w) x`.
* `pairL`, `pairG` : for `β(a, b) = 1`, the map that is `λ` on `a` and `λ̄` on `b`,
  `u ↦ u - (λ - 1) β(b, u) a + (λ̄ - 1) β(a, u) b`; it preserves `β` when `λ λ̄ = 1` (`pairL_pres`),
  `pairL μ ∘ pairL λ = pairL (λ μ)` (`pairL_pairL`), and it commutes with `t` when `t a = c b`, `c` real (`pairL_tr`).
* **`map_pairL_sub`** : **`⋀(g_i) - ⋀(g_{-i}) = -2i D_{a,b}`** (`usp_pair_sub` for `b = t a / β(a, t a)`), so a
  `USp`-invariant subspace is invariant under `D_{a, t a}` whenever `β(a, t a) ≠ 0` (`usp_dpair`).
* `dpairB` : `D_{u,w}` as a bilinear map; **`usp_span`** : for a Darboux basis with `t eᵢ = fᵢ` the `D_{a, t a}` of
  `a = eᵢ, eᵢ + eⱼ, eᵢ + i eⱼ, eᵢ + fⱼ, eᵢ + i fⱼ` span every `D_{u,w}`; **`usp_dpInv`** : **a `USp`-invariant subspace is invariant under
  all of `sp`**.
* **`irr_primS_usp`** : **`P_m` is irreducible under `USp`** (`irr_primS_of`; the permutations and `eᵢ ↦ fᵢ` of the
  Darboux basis commute with `t`, `usp_perm`, `usp_flip`).
* **`hom_primS_eq_zero_usp`** : **the `P_m` are pairwise non-isomorphic under `USp`**: a map that commutes with
  `USp` commutes with every `D_{u,w}` (`homStab`, `usp_span`), and `hom_primS_eq_zero_of` applies.

Numbers: `checks/check_howe_usp.py`.
-/

open ComplexConjugate

namespace Corep

section USp

variable {E : Type} [AddCommGroup E] [Module ℂ E] {β : Bil E}

/-! ### Rank one maps -/

/-- `m ↦ -β(w, m) a`. -/
noncomputable def rk1 (β : Bil E) (a w : E) : E →ₗ[ℂ] E := -((LinearMap.toSpanSingleton ℂ E a) ∘ₗ β w)

lemma rk1_apply (a w m : E) : rk1 β a w m = -(β w m • a) := rfl

lemma iw_algebraMap (w : E) (r : ℂ) : iw β w (algebraMap ℂ (ExteriorAlgebra ℂ E) r) = 0 := by
  simp [iw, CliffordAlgebra.contractLeft_algebraMap]

lemma iw_smul (c : ℂ) (w : E) (x : ExteriorAlgebra ℂ E) : iw β (c • w) x = c • iw β w x := by
  simp [iw]

/-- **`⋀(1 + μ P) = 1 + μ N`** for the rank one map `P m = -β(w, m) a`: `N x = -a ∧ ι(w) x`. -/
theorem map_rk1 (a w : E) (μ : ℂ) (x : ExteriorAlgebra ℂ E) :
    ExteriorAlgebra.map (LinearMap.id + μ • rk1 β a w) x = x - μ • (ExteriorAlgebra.ι ℂ a * iw β w x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes, iw_algebraMap, mul_zero, smul_zero, sub_zero]
  | add x y hx hy => rw [map_add, hx, hy, map_add, mul_add, smul_add]; abel
  | ι_mul x m hx =>
    change ExteriorAlgebra.map (LinearMap.id + μ • rk1 β a w) (ExteriorAlgebra.ι ℂ m * x) =
      ExteriorAlgebra.ι ℂ m * x - μ • (ExteriorAlgebra.ι ℂ a * iw β w (ExteriorAlgebra.ι ℂ m * x))
    rw [map_mul, ExteriorAlgebra.map_apply_ι, hx, iw_ι_mul, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smul_apply, rk1_apply]
    have h0 : ExteriorAlgebra.ι ℂ a * (ExteriorAlgebra.ι ℂ a * iw β w x) = 0 := by
      rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
    have h1 : ExteriorAlgebra.ι ℂ m * (ExteriorAlgebra.ι ℂ a * iw β w x) =
        -(ExteriorAlgebra.ι ℂ a * (ExteriorAlgebra.ι ℂ m * iw β w x)) := by
      rw [← mul_assoc, ι_swap m a, neg_mul, mul_assoc]
    simp only [map_add, map_neg, map_smul, add_mul, neg_mul, smul_mul_assoc, mul_sub, mul_smul_comm, h0, h1,
      smul_sub, smul_neg, smul_zero]
    module

/-! ### The pair elements -/

/-- For `β(a, b) = 1`: `u ↦ u - (λ - 1) β(b, u) a + (λ̄ - 1) β(a, u) b`, `λ` on `a` and `λ̄` on `b`. -/
noncomputable def pairL (β : Bil E) (a b : E) (lam : ℂ) : E →ₗ[ℂ] E :=
  LinearMap.id + (lam - 1) • rk1 β a b + (conj lam - 1) • rk1 β b (-a)

lemma pairL_apply (a b : E) (lam : ℂ) (u : E) :
    pairL β a b lam u = u - ((lam - 1) * β b u) • a + ((conj lam - 1) * β a u) • b := by
  simp only [pairL, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, rk1_apply, map_neg,
    LinearMap.neg_apply]
  module

variable (hβ : ∀ u w, β w u = -β u w)

include hβ in
lemma pairL_comp (a b : E) (lam : ℂ) :
    pairL β a b lam =
      (LinearMap.id + (lam - 1) • rk1 β a b) ∘ₗ (LinearMap.id + (conj lam - 1) • rk1 β b (-a)) := by
  refine LinearMap.ext fun u => ?_
  rw [pairL_apply]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, rk1_apply,
    map_add, map_neg, map_smul, LinearMap.neg_apply, self_zero hβ b]
  module

variable {a b : E} (hab : β a b = 1)

include hβ hab in
/-- **The pair element preserves `β`** when `λ λ̄ = 1`. -/
lemma pairL_pres (lam : ℂ) (hl : lam * conj lam = 1) (u w : E) :
    β (pairL β a b lam u) (pairL β a b lam w) = β u w := by
  have hba : β b a = -1 := by rw [hβ a b, hab]
  simp only [pairL_apply, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, self_zero hβ a, self_zero hβ b, hab, hba, hβ a u, hβ b u]
  linear_combination (β b w * β a u - β b u * β a w) * hl

include hβ hab in
lemma pairL_pairL (lam mu : ℂ) (u : E) : pairL β a b mu (pairL β a b lam u) = pairL β a b (lam * mu) u := by
  have hba : β b a = -1 := by rw [hβ a b, hab]
  simp only [pairL_apply, map_add, map_sub, map_smul, self_zero hβ a, self_zero hβ b, hab, hba,
    map_mul]
  module

lemma pairL_one (u : E) : pairL β a b 1 u = u := by
  simp [pairL_apply]

/-- **The pair element** as a linear equivalence, `λ λ̄ = 1`. -/
noncomputable def pairG (lam : ℂ) (hl : lam * conj lam = 1) : E ≃ₗ[ℂ] E :=
  LinearEquiv.ofLinearMap (pairL β a b lam) (pairL β a b (conj lam))
    (LinearMap.ext fun u => by
      rw [LinearMap.comp_apply, pairL_pairL hβ hab, mul_comm, hl, pairL_one]; rfl)
    (LinearMap.ext fun u => by
      rw [LinearMap.comp_apply, pairL_pairL hβ hab, hl, pairL_one]; rfl)

lemma pairG_apply (lam : ℂ) (hl : lam * conj lam = 1) (u : E) :
    pairG hβ hab lam hl u = pairL β a b lam u := rfl

lemma pairG_mem (lam : ℂ) (hl : lam * conj lam = 1) : pairG hβ hab lam hl ∈ SpG β :=
  fun u w => pairL_pres hβ hab lam hl u w

variable {t : E →ₗ⋆[ℂ] E} (htt : ∀ u, t (t u) = -u) (htβ : ∀ u w, β (t u) (t w) = conj (β u w))

include htt htβ in
/-- **The pair element commutes with time reversal** when `t a = c b` with `c` real. -/
lemma pairL_tr {c : ℂ} (hc : conj c = c) (hc0 : c ≠ 0) (hb : t a = c • b) (lam : ℂ) (u : E) :
    pairL β a b lam (t u) = t (pairL β a b lam u) := by
  have h1 : β b (t u) = c⁻¹ * conj (β a u) := by
    have := htβ a u
    rw [hb, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
    rw [← this]; field_simp
  have h3 : t b = -(c⁻¹ • a) := by
    have h := htt a
    rw [hb, map_smulₛₗ, hc] at h
    have : t b = c⁻¹ • (c • t b) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [this, h, smul_neg]
  have ha : a = -(c • t b) := by rw [h3, smul_neg, smul_smul, mul_inv_cancel₀ hc0, one_smul, neg_neg]
  have h2 : β a (t u) = -(c * conj (β b u)) := by
    conv_lhs => rw [ha]
    rw [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, htβ, smul_eq_mul]
  rw [pairL_apply, pairL_apply, h1, h2, map_add, map_sub, map_smulₛₗ, map_smulₛₗ, h3, hb]
  simp only [map_mul, map_sub, map_one, Complex.conj_conj]
  module

/-- **The compact form**: the elements of `SpG β` that commute with time reversal. -/
def USp (β : Bil E) (t : E →ₗ⋆[ℂ] E) : Set (E ≃ₗ[ℂ] E) := {g | g ∈ SpG β ∧ ∀ u, g (t u) = t (g u)}

lemma usp_symm {g : E ≃ₗ[ℂ] E} (hg : g ∈ USp β t) : g.symm ∈ USp β t :=
  ⟨(SpG β).inv_mem hg.1, fun u => g.injective (by
    rw [LinearEquiv.apply_symm_apply, hg.2, LinearEquiv.apply_symm_apply])⟩

lemma I_conj : Complex.I * conj Complex.I = 1 := by
  rw [Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg]

lemma negI_conj : -Complex.I * conj (-Complex.I) = 1 := by
  rw [map_neg, Complex.conj_I, neg_neg, neg_mul, Complex.I_mul_I, neg_neg]

include hβ in
/-- **`⋀(g_i) - ⋀(g_{-i}) = -2i D_{a,b}`.** -/
theorem map_pairL_sub (x : ExteriorAlgebra ℂ E) :
    ExteriorAlgebra.map (pairL β a b Complex.I) x - ExteriorAlgebra.map (pairL β a b (-Complex.I)) x =
      -(2 * Complex.I) • dpair β a b x := by
  rw [pairL_comp hβ, pairL_comp hβ, ← ExteriorAlgebra.map_comp_map, ← ExteriorAlgebra.map_comp_map,
    AlgHom.comp_apply, AlgHom.comp_apply]
  simp only [map_rk1, dpair_apply, map_neg, Complex.conj_I, neg_neg, iw_neg, map_sub, map_smul, 
    mul_neg, smul_neg]
  module

lemma dpair_add_left (u u' w : E) : dpair β (u + u') w = dpair β u w + dpair β u' w :=
  LinearMap.ext fun x => by
    simp only [dpair_apply, LinearMap.add_apply, map_add, iw_add, add_mul, mul_add]; abel

lemma dpair_smul_left (c : ℂ) (u w : E) : dpair β (c • u) w = c • dpair β u w :=
  LinearMap.ext fun x => by
    simp only [dpair_apply, LinearMap.smul_apply, map_smul, iw_smul, smul_mul_assoc, mul_smul_comm, smul_add]

lemma dpair_comm (u w : E) : dpair β u w = dpair β w u :=
  LinearMap.ext fun x => by rw [dpair_apply, dpair_apply, add_comm]

include hβ htt htβ in
/-- **Two elements of `USp` whose difference on `⋀E` is a multiple of `D_{a, t a}`**, when `β(a, t a) ≠ 0`: the pair
elements with `λ = ±i`, `⋀(g₁) - ⋀(g₂) = -2i β(a, t a)⁻¹ D_{a, t a}`. -/
theorem usp_pair_sub (a : E) (hc0 : β a (t a) ≠ 0) : ∃ g₁ ∈ USp β t, ∃ g₂ ∈ USp β t, ∀ x : ExteriorAlgebra ℂ E,
    ExteriorAlgebra.map (g₁ : E →ₗ[ℂ] E) x - ExteriorAlgebra.map (g₂ : E →ₗ[ℂ] E) x =
      (-(2 * Complex.I) * (β a (t a))⁻¹) • dpair β a (t a) x := by
  set c := β a (t a) with hcdef
  have hc : conj c = c := by
    rw [hcdef, ← htβ, htt, map_neg, hβ a (t a), neg_neg]
  obtain ⟨b, hbdef⟩ : ∃ b, b = c⁻¹ • t a := ⟨_, rfl⟩
  have hab : β a b = 1 := by rw [hbdef, map_smul, smul_eq_mul, ← hcdef, inv_mul_cancel₀ hc0]
  have hb : t a = c • b := by rw [hbdef, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  have hmem : ∀ (lam : ℂ) (hl : lam * conj lam = 1), pairG hβ hab lam hl ∈ USp β t := fun lam hl =>
    ⟨pairG_mem hβ hab lam hl, fun u => pairL_tr htt htβ hc hc0 hb lam u⟩
  refine ⟨_, hmem _ I_conj, _, hmem _ negI_conj, fun x => ?_⟩
  change ExteriorAlgebra.map (pairL β a b Complex.I) x - ExteriorAlgebra.map (pairL β a b (-Complex.I)) x = _
  rw [map_pairL_sub hβ, hbdef, dpair_comm, dpair_smul_left, LinearMap.smul_apply, dpair_comm, smul_smul]

include hβ htt htβ in
/-- **A `USp`-invariant subspace is invariant under `D_{a, t a}`** when `β(a, t a) ≠ 0`. -/
theorem usp_dpair {U : Submodule ℂ (ExteriorAlgebra ℂ E)}
    (hU : ∀ g ∈ USp β t, ∀ x ∈ U, ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x ∈ U) (a : E) (hc0 : β a (t a) ≠ 0)
    {x : ExteriorAlgebra ℂ E} (hx : x ∈ U) : dpair β a (t a) x ∈ U := by
  obtain ⟨g₁, h₁, g₂, h₂, hg⟩ := usp_pair_sub hβ htt htβ a hc0
  have hk : -(2 * Complex.I) * (β a (t a))⁻¹ ≠ 0 := mul_ne_zero (by simp [Complex.I_ne_zero]) (inv_ne_zero hc0)
  have h := U.smul_mem (-(2 * Complex.I) * (β a (t a))⁻¹)⁻¹ (U.sub_mem (hU g₁ h₁ x hx) (hU g₂ h₂ x hx))
  rwa [hg, smul_smul, inv_mul_cancel₀ hk, one_smul] at h

/-! ### All of `sp` -/

/-- `D_{u,w}` as a bilinear map. -/
noncomputable def dpairB (β : Bil E) : E →ₗ[ℂ] E →ₗ[ℂ] Module.End ℂ (ExteriorAlgebra ℂ E) :=
  LinearMap.mk₂ ℂ (dpair β) dpair_add_left dpair_smul_left
    (fun u w w' => by rw [dpair_comm, dpair_add_left, dpair_comm, dpair_comm u w'])
    (fun c u w => by rw [dpair_comm, dpair_smul_left, dpair_comm])

lemma dpairB_apply (u w : E) : dpairB β u w = dpair β u w := rfl

/-- The maps that preserve `U`. -/
def endStab (U : Submodule ℂ (ExteriorAlgebra ℂ E)) : Submodule ℂ (Module.End ℂ (ExteriorAlgebra ℂ E)) where
  carrier := {T | ∀ x ∈ U, T x ∈ U}
  add_mem' hS hT x hx := U.add_mem (hS x hx) (hT x hx)
  zero_mem' _ _ := U.zero_mem
  smul_mem' c _ hT x hx := U.smul_mem c (hT x hx)

/-- A bilinear map with values in `S` on a basis has all its values in `S`. -/
lemma bilin_mem_of_basis {ι M : Type*} [AddCommGroup M] [Module ℂ M] (bb : Module.Basis ι ℂ E)
    (B : E →ₗ[ℂ] E →ₗ[ℂ] M) (S : Submodule ℂ M) (h : ∀ i j, B (bb i) (bb j) ∈ S) (u w : E) : B u w ∈ S := by
  have hw : ∀ i w, B (bb i) w ∈ S := fun i w => by
    have : Submodule.span ℂ (Set.range bb) ≤ S.comap (B (bb i)) :=
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact h i j)
    rw [bb.span_eq] at this
    exact this Submodule.mem_top
  have : Submodule.span ℂ (Set.range bb) ≤ S.comap (B.flip w) :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hw i w)
  rw [bb.span_eq] at this
  exact this Submodule.mem_top

lemma two_I_ne : (2 * Complex.I) ≠ 0 := by simp [Complex.I_ne_zero]

lemma mem_of_two_I {M : Type*} [AddCommGroup M] [Module ℂ M] {S : Submodule ℂ M} {X : M}
    (h : (2 * Complex.I) • X ∈ S) : X ∈ S := by
  have := S.smul_mem (2 * Complex.I)⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ two_I_ne, one_smul] at this

/-- The maps `T` of `⋀E` with `T x ∈ P` that commute with `φ : P → P'` on `P`. -/
def homStab {P P' : Submodule ℂ (ExteriorAlgebra ℂ E)} (φ : P →ₗ[ℂ] P') :
    Submodule ℂ (Module.End ℂ (ExteriorAlgebra ℂ E)) where
  carrier := {T | ∀ x : P, ∃ y : P, (y : ExteriorAlgebra ℂ E) = T x ∧ (φ y : ExteriorAlgebra ℂ E) = T (φ x)}
  add_mem' {A B} hA hB x := by
    obtain ⟨y, hy, hy'⟩ := hA x
    obtain ⟨z, hz, hz'⟩ := hB x
    exact ⟨y + z, by simp [hy, hz], by simp [hy', hz']⟩
  zero_mem' x := ⟨0, by simp, by simp⟩
  smul_mem' c A hA x := by
    obtain ⟨y, hy, hy'⟩ := hA x
    exact ⟨c • y, by simp [hy], by simp [hy']⟩

include hβ htt in
/-- **The `D_{a, t a}` with `β(a, t a) ≠ 0` span all of `sp`**, for a Darboux basis with `t eᵢ = fᵢ`: a subspace of
`End(⋀E)` that contains them contains every `D_{u,w}`. -/
theorem usp_span {Ω : ℕ} [FiniteDimensional ℂ E] (D : Darboux β Ω) (hdim : Module.finrank ℂ E = 2 * Ω)
    (htD : ∀ i, t (D.e i) = D.f i) (S : Submodule ℂ (Module.End ℂ (ExteriorAlgebra ℂ E)))
    (hS : ∀ a : E, β a (t a) ≠ 0 → dpairB β a (t a) ∈ S) (u w : E) : dpairB β u w ∈ S := by
  have htf : ∀ i, t (D.f i) = -D.e i := fun i => by rw [← htD, htt]
  have hY : ∀ i, dpairB β (D.e i) (D.f i) ∈ S := fun i => by
    have := hS (D.e i) (by rw [htD, D.ef]; simp)
    rwa [htD] at this
  have hfe : ∀ j, dpairB β (D.f j) (D.e j) ∈ S := fun j => by
    rw [dpairB_apply, dpair_comm]; exact hY j
  have hEF : ∀ i j, dpairB β (D.e i) (D.f j) ∈ S := fun i j => by
    have h1 := hS (D.e i + D.e j) (by
      simp only [map_add, htD, LinearMap.add_apply, D.ef]
      split_ifs <;> norm_num)
    have h2 := hS (D.e i + Complex.I • D.e j) (by
      simp only [map_add, map_smulₛₗ, htD, Complex.conj_I, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, D.ef]
      split_ifs <;> simp [Complex.ext_iff])
    refine mem_of_two_I ?_
    have key : (2 * Complex.I) • dpairB β (D.e i) (D.f j) =
        Complex.I • (dpairB β (D.e i + D.e j) (t (D.e i + D.e j)) - dpairB β (D.e i) (D.f i) -
          dpairB β (D.e j) (D.f j)) -
        (dpairB β (D.e i + Complex.I • D.e j) (t (D.e i + Complex.I • D.e j)) - dpairB β (D.e i) (D.f i) -
          dpairB β (D.e j) (D.f j)) := by
      simp only [map_add, map_smulₛₗ, htD, Complex.conj_I, LinearMap.add_apply, LinearMap.smul_apply,
        smul_add, smul_smul, neg_smul, Complex.I_mul_I, one_smul, RingHom.id_apply, map_neg]
      module
    rw [key]
    exact S.sub_mem (S.smul_mem _ (S.sub_mem (S.sub_mem h1 (hY i)) (hY j))) (S.sub_mem (S.sub_mem h2 (hY i)) (hY j))
  have hEE : ∀ i j, dpairB β (D.e i) (D.e j) ∈ S ∧ dpairB β (D.f j) (D.f i) ∈ S := fun i j => by
    have h1 := hS (D.e i + D.f j) (by
      simp only [map_add, htD, htf, LinearMap.add_apply, map_neg, D.ef, D.ee, D.ff, D.fe hβ]
      split_ifs <;> norm_num)
    have h2 := hS (D.e i + Complex.I • D.f j) (by
      simp only [map_add, map_smulₛₗ, htD, htf, Complex.conj_I, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, map_neg, D.ef, D.ee, D.ff, D.fe hβ]
      split_ifs <;> simp)
    set R := dpairB β (D.e i + D.f j) (t (D.e i + D.f j)) - dpairB β (D.e i) (D.f i) + dpairB β (D.f j) (D.e j)
    set R' := dpairB β (D.e i + Complex.I • D.f j) (t (D.e i + Complex.I • D.f j)) - dpairB β (D.e i) (D.f i) +
      dpairB β (D.f j) (D.e j)
    have hR : R ∈ S := S.add_mem (S.sub_mem h1 (hY i)) (hfe j)
    have hR' : R' ∈ S := S.add_mem (S.sub_mem h2 (hY i)) (hfe j)
    have k1 : (2 * Complex.I) • dpairB β (D.e i) (D.e j) = R' - Complex.I • R := by
      simp only [R, R', map_add, map_smulₛₗ, htD, htf, Complex.conj_I, LinearMap.add_apply,
        LinearMap.smul_apply, smul_add, smul_smul, smul_neg, neg_smul, Complex.I_mul_I, neg_neg,
        one_smul, map_neg, RingHom.id_apply]
      module
    have k2 : (2 * Complex.I) • dpairB β (D.f j) (D.f i) = R' + Complex.I • R := by
      simp only [R, R', map_add, map_smulₛₗ, htD, htf, Complex.conj_I, LinearMap.add_apply,
        LinearMap.smul_apply, smul_add, smul_smul, smul_neg, neg_smul, Complex.I_mul_I, neg_neg,
        one_smul, map_neg, RingHom.id_apply]
      module
    exact ⟨mem_of_two_I (k1 ▸ S.sub_mem hR' (S.smul_mem _ hR)),
      mem_of_two_I (k2 ▸ S.add_mem hR' (S.smul_mem _ hR))⟩
  refine bilin_mem_of_basis (D.basis hβ hdim) (dpairB β) S (fun p q => ?_) u w
  rw [D.basis_apply hβ hdim, D.basis_apply hβ hdim]
  rcases p with i | i <;> rcases q with j | j
  · exact (hEE i j).1
  · exact hEF i j
  · change dpairB β (D.f i) (D.e j) ∈ S
    rw [dpairB_apply, dpair_comm]; exact hEF j i
  · exact (hEE j i).2

include hβ htt htβ in
/-- **A `USp`-invariant subspace is invariant under all of `sp`**, for a Darboux basis with `t eᵢ = fᵢ`. -/
theorem usp_dpInv {Ω : ℕ} [FiniteDimensional ℂ E] (D : Darboux β Ω) (hdim : Module.finrank ℂ E = 2 * Ω)
    (htD : ∀ i, t (D.e i) = D.f i) {U : Submodule ℂ (ExteriorAlgebra ℂ E)}
    (hU : ∀ g ∈ USp β t, ∀ x ∈ U, ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x ∈ U) : DpInv β U :=
  fun u w x hx => usp_span hβ htt D hdim htD (endStab U) (fun a hc _ hy => usp_dpair hβ htt htβ hU a hc hy)
    u w x hx

include hβ in
/-- A linear map commutes with `t` if it does on a Darboux basis. -/
lemma comm_t_of_vec {Ω : ℕ} [FiniteDimensional ℂ E] (D : Darboux β Ω) (hdim : Module.finrank ℂ E = 2 * Ω)
    (g : E ≃ₗ[ℂ] E) (h : ∀ p, g (t (D.vec p)) = t (g (D.vec p))) (u : E) : g (t u) = t (g u) := by
  have := (D.basis hβ hdim).ext (f₁ := (g : E →ₗ[ℂ] E).comp t) (f₂ := t.comp (g : E →ₗ[ℂ] E)) fun p => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, D.basis_apply hβ hdim]; exact h p
  exact LinearMap.congr_fun this u

include hβ htt in
/-- `USp` permutes the `eᵢ` of a Darboux basis with `t eᵢ = fᵢ`. -/
lemma usp_perm {Ω : ℕ} [FiniteDimensional ℂ E] (D : Darboux β Ω) (hdim : Module.finrank ℂ E = 2 * Ω)
    (htD : ∀ i, t (D.e i) = D.f i) (σ : Equiv.Perm (Fin Ω)) : ∃ g ∈ USp β t, ∀ i, g (D.e i) = D.e (σ i) := by
  have htf : ∀ i, t (D.f i) = -D.e i := fun i => by rw [← htD, htt]
  refine ⟨D.equivTo hβ hdim (D.perm σ), ⟨D.equivTo_mem hβ hdim _, comm_t_of_vec hβ D hdim _ fun p => ?_⟩,
    D.equivTo_e hβ hdim (D.perm σ)⟩
  rcases p with i | i <;> simp only [Darboux.vec, Sum.elim_inl, Sum.elim_inr]
  · rw [htD, D.equivTo_e, D.equivTo_f]; exact (htD _).symm
  · rw [htf, map_neg, D.equivTo_e, D.equivTo_f]; exact (htf _).symm

include hβ htt in
/-- `USp` contains a map `eᵢ ↦ fᵢ`, for a Darboux basis with `t eᵢ = fᵢ`. -/
lemma usp_flip {Ω : ℕ} [FiniteDimensional ℂ E] (D : Darboux β Ω) (hdim : Module.finrank ℂ E = 2 * Ω)
    (htD : ∀ i, t (D.e i) = D.f i) : ∃ g ∈ USp β t, ∀ i, g (D.e i) = D.f i := by
  have htf : ∀ i, t (D.f i) = -D.e i := fun i => by rw [← htD, htt]
  refine ⟨D.equivTo hβ hdim (D.flip hβ), ⟨D.equivTo_mem hβ hdim _, comm_t_of_vec hβ D hdim _ fun p => ?_⟩,
    D.equivTo_e hβ hdim (D.flip hβ)⟩
  rcases p with i | i <;> simp only [Darboux.vec, Sum.elim_inl, Sum.elim_inr]
  · rw [htD, D.equivTo_e, D.equivTo_f]; exact (htf i).symm
  · rw [htf, map_neg, D.equivTo_e, D.equivTo_f]
    show -D.f i = t (-D.e i)
    rw [map_neg, htD]

variable {Ω N : ℕ} (eb : Module.Basis (Fin N) ℂ E) (hN : N = 2 * Ω) (bs : Fin N → E)
  (hd : ∀ i j, β (bs i) (eb j) = if i = j then 1 else 0) (hn : Nondeg β)

include hβ htt htβ hn hN hd in
/-- **`P_m` is irreducible under the compact form `USp`** (`m ≤ Ω`), for time reversal with a Darboux basis
`t eᵢ = fᵢ`: a `USp`-invariant subspace of `P_m` is `0` or `P_m`. -/
theorem irr_primS_usp (D : Darboux β Ω) (htD : ∀ i, t (D.e i) = D.f i) {m : ℕ} (hm : m ≤ Ω)
    {U : Submodule ℂ (ExteriorAlgebra ℂ E)} (hUP : U ≤ primS eb bs β m)
    (hU : ∀ g ∈ USp β t, ∀ x ∈ U, ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x ∈ U) : U = ⊥ ∨ U = primS eb bs β m := by
  have : FiniteDimensional ℂ E := Module.Finite.of_basis eb
  have hdim : Module.finrank ℂ E = 2 * Ω := by rw [Module.finrank_eq_card_basis eb, Fintype.card_fin, hN]
  exact irr_primS_of hβ eb hN bs hd hn D (H := USp β t) (fun g hg => hg.1) (fun g hg => usp_symm hg)
    (usp_perm hβ htt D hdim htD) (usp_flip hβ htt D hdim htD) (fun V hV => usp_dpInv hβ htt htβ D hdim htD hV)
    hm hUP hU

include hβ htt htβ hn hN hd in
/-- **`P_m` and `P_m'` are not isomorphic under the compact form `USp`** for `m ≠ m'` (`m, m' ≤ Ω`), for time
reversal with a Darboux basis `t eᵢ = fᵢ`: a linear map `P_m → P_m'` that commutes with `USp` is zero. -/
theorem hom_primS_eq_zero_usp (D : Darboux β Ω) (htD : ∀ i, t (D.e i) = D.f i) {m m' : ℕ} (hm : m ≤ Ω)
    (hm' : m' ≤ Ω) (hmm : m ≠ m') (φ : primS eb bs β m →ₗ[ℂ] primS eb bs β m')
    (hφ : ∀ g ∈ USp β t, ∀ x y : primS eb bs β m, (y : ExteriorAlgebra ℂ E) =
      ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x →
      (φ y : ExteriorAlgebra ℂ E) = ExteriorAlgebra.map (g : E →ₗ[ℂ] E) (φ x)) : φ = 0 := by
  have : FiniteDimensional ℂ E := Module.Finite.of_basis eb
  have hdim : Module.finrank ℂ E = 2 * Ω := by rw [Module.finrank_eq_card_basis eb, Fintype.card_fin, hN]
  have hP : ∀ g ∈ SpG β, ∀ x ∈ primS eb bs β m, ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x ∈ primS eb bs β m :=
    fun g hg x hx => (mapP eb bs hβ hd g hg m ⟨x, hx⟩).2
  have hS : ∀ a : E, β a (t a) ≠ 0 → dpairB β a (t a) ∈ homStab φ := fun a hc0 x => by
    obtain ⟨g₁, h₁, g₂, h₂, hg⟩ := usp_pair_sub hβ htt htβ a hc0
    have hk : -(2 * Complex.I) * (β a (t a))⁻¹ ≠ 0 :=
      mul_ne_zero (by simp [Complex.I_ne_zero]) (inv_ne_zero hc0)
    set y₁ : primS eb bs β m := ⟨_, hP g₁ h₁.1 x x.2⟩
    set y₂ : primS eb bs β m := ⟨_, hP g₂ h₂.1 x x.2⟩
    refine ⟨(-(2 * Complex.I) * (β a (t a))⁻¹)⁻¹ • (y₁ - y₂), ?_, ?_⟩
    · rw [Submodule.coe_smul, Submodule.coe_sub]
      change _ • (ExteriorAlgebra.map (g₁ : E →ₗ[ℂ] E) x - ExteriorAlgebra.map (g₂ : E →ₗ[ℂ] E) x) = _
      rw [hg, smul_smul, inv_mul_cancel₀ hk, one_smul, dpairB_apply]
    · rw [map_smul, map_sub, Submodule.coe_smul, Submodule.coe_sub, hφ g₁ h₁ x y₁ rfl, hφ g₂ h₂ x y₂ rfl, hg,
        smul_smul, inv_mul_cancel₀ hk, one_smul, dpairB_apply]
  refine hom_primS_eq_zero_of hβ eb hN bs hd hn D (H := USp β t) (fun g hg => hg.1) (fun g hg => usp_symm hg)
    (usp_perm hβ htt D hdim htD) (usp_flip hβ htt D hdim htD) (fun V hV => usp_dpInv hβ htt htβ D hdim htD hV)
    hm hm' hmm φ hφ (fun u w x y hy => ?_)
  obtain ⟨z, hz, hz'⟩ := usp_span hβ htt D hdim htD (homStab φ) hS u w x
  rw [← Subtype.ext (hz.trans hy.symm)]
  exact hz'

end USp

end Corep
