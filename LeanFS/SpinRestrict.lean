import LeanFS.LinEmbed

/-!
# Spins restricted to a subgroup of SU(2)

Tools for the double groups of molecules, which are subgroups `H` of SU(2) (with time reversal, `H × Z₄`).
* `inclH`, `spinH H n` : **spin `n/2` seen by `H`**; on `H` it acts by substitution (`spinH_lin`), `T` as for SU(2).
* `comm_of_closure`, `inv_of_closure` : for `H = closure s`, **intertwining and invariance of a subspace may be checked on
  the generators `s` and on `T`** (for subspaces in finite dimension).
* `endo_real_of_lin` : if a corepresentation of `H × Z₄` is irreducible already for `H` (linear elements), every
  self-intertwiner is a **real** multiple of the identity (`D = ℝ`; Schur over `ℂ`, then `T`).
* `irr_lin`, `irr_spinH`, `endo_spinH` : **spin `n/2` stays irreducible on `H`, with `D = ℝ`**, if `H` contains a
  diagonal element separating the monomials `xⁿ⁻ᵠ yᵠ` and an element with no zero entry. For the octahedral double
  group this covers `n ≤ 3` (spins `0, 1/2, 1, 3/2`).
-/

open ComplexConjugate TensorProduct MvPolynomial

namespace Corep

variable {G₀ : Type*} [Group G₀] {E W : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]

/-- **Intertwining for `closure s × Z₄` may be checked on the generators and on `T`.** -/
theorem comm_of_closure {G : Type*} [Group G] {s : Set G}
    {ρ : Cor (antiT (G₀ := Subgroup.closure s)) E} {σ : Cor (antiT (G₀ := Subgroup.closure s)) W} {f : E →ₗ[ℂ] W}
    (hs : ∀ (g : G) (hg : g ∈ s) v, f (ρ.op (⟨g, Subgroup.subset_closure hg⟩, 1) v) =
      σ.op (⟨g, Subgroup.subset_closure hg⟩, 1) (f v))
    (hT : ∀ v, f (ρ.op (1, Multiplicative.ofAdd 1) v) = σ.op (1, Multiplicative.ofAdd 1) (f v)) : Comm ρ σ f := by
  refine comm_of_gen (fun h v => ?_) hT
  obtain ⟨x, hx⟩ := h
  induction hx using Subgroup.closure_induction generalizing v with
  | mem x hx => exact hs x hx v
  | one =>
    change f (ρ.op 1 v) = σ.op 1 (f v)
    rw [map_one, map_one]
    rfl
  | mul x y hx hy ihx ihy =>
    have e : ((⟨x * y, Subgroup.mul_mem _ hx hy⟩ : Subgroup.closure s), (1 : Multiplicative (ZMod 4))) =
        (⟨x, hx⟩, 1) * (⟨y, hy⟩, 1) := Prod.ext rfl (mul_one _).symm
    rw [e, map_mul, map_mul]
    change f (ρ.op _ (ρ.op _ v)) = σ.op _ (σ.op _ (f v))
    rw [ihx, ihy]
  | inv x hx ih =>
    have e : ((⟨x⁻¹, Subgroup.inv_mem _ hx⟩ : Subgroup.closure s), (1 : Multiplicative (ZMod 4))) =
        (⟨x, hx⟩, 1)⁻¹ := Prod.ext rfl inv_one.symm
    rw [e]
    set g : Subgroup.closure s × Multiplicative (ZMod 4) := (⟨x, hx⟩, 1)
    have h1 := ih (ρ.op g⁻¹ v)
    rw [op_inv] at h1
    have h2 := congrArg (σ.op g⁻¹) h1
    rw [show σ.op g⁻¹ (σ.op g (f (ρ.op g⁻¹ v))) = f (ρ.op g⁻¹ v) by
      have := op_inv (ρ := σ) g⁻¹ (f (ρ.op g⁻¹ v))
      rwa [inv_inv] at this] at h2
    exact h2.symm

/-- **A subspace invariant under the generators `s` and `T` is invariant under `closure s × Z₄`** (in finite
dimension the inverses come for free). -/
theorem inv_of_closure [FiniteDimensional ℂ E] {G : Type*} [Group G] {s : Set G}
    (ρ : Cor (antiT (G₀ := Subgroup.closure s)) E) (p : Submodule ℂ E)
    (hs : ∀ (g : G) (hg : g ∈ s), ∀ v ∈ p, ρ.op (⟨g, Subgroup.subset_closure hg⟩, 1) v ∈ p)
    (hT : ∀ v ∈ p, ρ.op (1, Multiplicative.ofAdd 1) v ∈ p) : ∀ g, ∀ v ∈ p, ρ.op g v ∈ p := by
  have hl : ∀ (x : G) (hx : x ∈ Subgroup.closure s), ∀ v ∈ p, ρ.op (⟨x, hx⟩, 1) v ∈ p := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact hs x hx
    | one =>
      intro v hv
      change ρ.op 1 v ∈ p
      rw [map_one]
      exact hv
    | mul x y hx hy ihx ihy =>
      intro v hv
      have e : ((⟨x * y, Subgroup.mul_mem _ hx hy⟩ : Subgroup.closure s), (1 : Multiplicative (ZMod 4))) =
          (⟨x, hx⟩, 1) * (⟨y, hy⟩, 1) := Prod.ext rfl (mul_one _).symm
      rw [e, map_mul]
      exact ihx _ (ihy v hv)
    | inv x hx ih =>
      intro v hv
      set g : Subgroup.closure s × Multiplicative (ZMod 4) := (⟨x, hx⟩, 1)
      have e : ((⟨x⁻¹, Subgroup.inv_mem _ hx⟩ : Subgroup.closure s), (1 : Multiplicative (ZMod 4))) = g⁻¹ :=
        Prod.ext rfl inv_one.symm
      rw [e]
      have hgg : ∀ w, ρ.op g⁻¹ (ρ.op g w) = w := fun w => by
        have := op_inv (ρ := ρ) g⁻¹ w
        rwa [inv_inv] at this
      let φ : p →ₗ[ℂ] p :=
        { toFun := fun w => ⟨ρ.op g w, ih w w.2⟩
          map_add' := fun a b => Subtype.ext (map_add _ _ _)
          map_smul' := fun c w => Subtype.ext (by
            change ρ.op g (c • w.1) = c • ρ.op g w.1
            rw [ρ.semilinear]
            rfl) }
      have hinj : Function.Injective φ := fun a b hab => Subtype.ext (by
        rw [← hgg a.1, ← hgg b.1]
        exact congrArg (ρ.op g⁻¹) (congrArg Subtype.val hab))
      obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.mp hinj ⟨v, hv⟩
      have hw' : ρ.op g w.1 = v := congrArg Subtype.val hw
      rw [← hw', hgg]
      exact w.2
  have hpow : ∀ (k : ℕ), ∀ v ∈ p, ρ.op (((1 : Subgroup.closure s), Multiplicative.ofAdd (1 : ZMod 4)) ^ k) v ∈ p := by
    intro k
    induction k with
    | zero =>
      intro v hv
      rw [pow_zero, map_one]
      exact hv
    | succ k ih =>
      intro v hv
      rw [pow_succ, map_mul]
      exact ih _ (hT v hv)
  have key : ∀ a : ZMod 4, (Multiplicative.ofAdd (1 : ZMod 4)) ^ a.val = Multiplicative.ofAdd a := by decide
  rintro ⟨h, t⟩ v hv
  have hg : ((h, t) : Subgroup.closure s × Multiplicative (ZMod 4)) =
      (h, 1) * ((1 : Subgroup.closure s), Multiplicative.ofAdd (1 : ZMod 4)) ^ (Multiplicative.toAdd t).val :=
    Prod.ext (by simp) (by simp [key])
  rw [hg, map_mul]
  exact hl h.1 h.2 _ (hpow _ v hv)

/-- **`D = ℝ` for corepresentations that are irreducible already on the linear elements.** -/
theorem endo_real_of_lin [FiniteDimensional ℂ E] [Nontrivial E] {ρ : Cor (antiT (G₀ := G₀)) E}
    (hl : ∀ p : Submodule ℂ E, (∀ (h : G₀), ∀ v ∈ p, ρ.op (h, 1) v ∈ p) → p = ⊥ ∨ p = ⊤)
    {f : E →ₗ[ℂ] E} (hf : Comm ρ ρ f) : ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v₀, hv₀⟩ := hμ.exists_hasEigenvector
  have hK := hl (Module.End.eigenspace f μ) fun h v hv => by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have e : ρ.op (h, 1) (μ • v) = μ • ρ.op (h, 1) v := by
      rw [ρ.semilinear]
      rfl
    rw [hf, hv, e]
  have hall : ∀ v, f v = μ • v := by
    rcases hK with h | h
    · exact absurd (h ▸ hv₀.1 : v₀ ∈ (⊥ : Submodule ℂ E)) (by simpa using hv₀.2)
    · exact fun v => Module.End.mem_eigenspace_iff.mp (h ▸ Submodule.mem_top)
  have hT := hf (1, Multiplicative.ofAdd 1) v₀
  have ha : antiT ((1 : G₀), Multiplicative.ofAdd (1 : ZMod 4)) = true := rfl
  rw [hall, hall, ρ.semilinear, ha] at hT
  simp only [↓reduceIte] at hT
  have hne : ρ.op (1, Multiplicative.ofAdd 1) v₀ ≠ 0 := fun h0 => by
    have := op_inv (ρ := ρ) ((1 : G₀), Multiplicative.ofAdd (1 : ZMod 4))⁻¹ v₀
    rw [inv_inv, h0, map_zero] at this
    exact hv₀.2 this.symm
  have hc : μ = conj μ := by
    have : (μ - conj μ) • ρ.op (1, Multiplicative.ofAdd 1) v₀ = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact hT
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hne)
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp hc.symm
  exact ⟨r, fun v => by rw [hall, hr]⟩

end Corep

namespace SpinRestrict

open Corep Su2Corep

variable (H : Subgroup SU2)

/-- The inclusion of `H × Z₄` into the group of an atom. -/
def inclH : H × Multiplicative (ZMod 4) →* Gr := MonoidHom.prodMap H.subtype (MonoidHom.id _)

/-- **Spin `n/2`, seen by the subgroup `H`.** -/
noncomputable def spinH (n : ℕ) : Cor (antiT (G₀ := H)) (V n) := LS.pull (inclH H) (fun _ => rfl) (spin n)

variable {H}

lemma spinH_lin {n : ℕ} (h : H) (v : V n) : ((spinH H n).op (h, 1) v).1 = sub h.1.1 v.1 := by
  change ((spin n).op (h.1, 1) v).1 = _
  rw [spin_op, act_su2]

lemma spinH_T {n : ℕ} (v : V n) : (spinH H n).op (1, Multiplicative.ofAdd 1) v = (spin n).op tr v := rfl

lemma spinH_smul {n : ℕ} (h : H) (c : ℂ) (v : V n) : (spinH H n).op (h, 1) (c • v) = c • (spinH H n).op (h, 1) v := by
  rw [(spinH H n).semilinear]
  rfl

/-- A diagonal element on the monomials. -/
lemma op_diagH {n : ℕ} (h : H) (a : Fin (n + 1)) (h01 : h.1.1 0 1 = 0) (h10 : h.1.1 1 0 = 0) :
    (spinH H n).op (h, 1) (mono n a) = (h.1.1 0 0 ^ (n - a) * h.1.1 1 1 ^ (a : ℕ)) • mono n a := by
  apply Subtype.ext
  rw [spinH_lin, LinMol.sub_mono_diag h01 h10]
  rfl

/-- The coefficient of `xⁿ` after a substitution: the value at `(1, 0)`. -/
lemma eval_sub_mono (M : Matrix (Fin 2) (Fin 2) ℂ) {n : ℕ} (a : Fin (n + 1)) :
    eval ![1, 0] (sub M (mono n a).1) = M 0 0 ^ (n - a) * M 0 1 ^ (a : ℕ) := by
  change eval ![1, 0] (sub M (MvPolynomial.X 0 ^ (n - a) * MvPolynomial.X 1 ^ (a : ℕ))) = _
  simp [sub_X, Fin.sum_univ_two]

lemma eval_mono {n : ℕ} (a : Fin (n + 1)) : eval ![1, 0] (mono n a).1 = if (a : ℕ) = 0 then 1 else 0 := by
  change eval ![1, 0] (MvPolynomial.X 0 ^ (n - a) * MvPolynomial.X 1 ^ (a : ℕ) : P) = _
  by_cases h : (a : ℕ) = 0 <;> simp [h]

/-- `xⁿ` after a substitution contains every monomial: `(M₀₀ x + M₁₀ y)ⁿ`. -/
lemma sub_top (M : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    sub M (mono n 0).1 = ∑ k : Fin (n + 1), (M 0 0 ^ (n - k) * M 1 0 ^ (k : ℕ) * (n.choose k : ℂ)) • (mono n k).1 := by
  have h1 : sub M (mono n 0).1 = (C (M 1 0) * MvPolynomial.X 1 + C (M 0 0) * MvPolynomial.X 0 : P) ^ n := by
    change sub M (MvPolynomial.X 0 ^ (n - 0) * MvPolynomial.X 1 ^ 0) = _
    rw [pow_zero, mul_one, Nat.sub_zero, map_pow, sub_X, Fin.sum_univ_two, add_comm]
  rw [h1, add_pow, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = (M 0 0 ^ (n - k) * M 1 0 ^ (k : ℕ) * (n.choose k : ℂ)) •
    (MvPolynomial.X 0 ^ (n - k) * MvPolynomial.X 1 ^ (k : ℕ) : P)
  rw [smul_eq_C_mul, map_mul, map_mul, map_pow, map_pow, mul_pow, mul_pow, map_natCast]
  ring

/-- An invariant subspace contains the monomials of its elements, by a diagonal element separating them. -/
lemma mono_memH {n : ℕ} {p : Submodule ℂ (V n)} (hp : ∀ h : H, ∀ v ∈ p, (spinH H n).op (h, 1) v ∈ p)
    (d : H) (hd01 : d.1.1 0 1 = 0) (hd10 : d.1.1 1 0 = 0)
    (hev : Function.Injective fun q : Fin (n + 1) => d.1.1 0 0 ^ (n - q) * d.1.1 1 1 ^ (q : ℕ))
    (c : Fin (n + 1) → ℂ) (hc : ∑ k, c k • mono n k ∈ p) (k : Fin (n + 1)) (hk : c k ≠ 0) : mono n k ∈ p := by
  have hx := LS.extract p ((spinH H n).op (d, 1)) (hp d) (fun t x => map_sum _ x t) hev Finset.univ
    (fun i => c i • mono n i) (fun i c' => by
      rw [smul_smul, spinH_smul, op_diagH d i hd01 hd10, smul_smul, smul_smul]
      congr 1
      ring)
    hc k (Finset.mem_univ k)
  have := p.smul_mem (c k)⁻¹ hx
  rwa [smul_smul, inv_mul_cancel₀ hk, one_smul] at this

/-- **A spin stays irreducible on `H`** (already for the linear elements), if `H` contains a diagonal `d` that
separates the monomials and an `r` with no zero entry. -/
theorem irr_lin {n : ℕ} (d r : H) (hd01 : d.1.1 0 1 = 0) (hd10 : d.1.1 1 0 = 0)
    (hev : Function.Injective fun q : Fin (n + 1) => d.1.1 0 0 ^ (n - q) * d.1.1 1 1 ^ (q : ℕ))
    (hr : ∀ i j, r.1.1 i j ≠ 0) (p : Submodule ℂ (V n))
    (hp : ∀ h : H, ∀ v ∈ p, (spinH H n).op (h, 1) v ∈ p) : p = ⊥ ∨ p = ⊤ := by
  refine or_iff_not_imp_left.mpr fun hbot => ?_
  obtain ⟨v, hv, hv0⟩ := p.ne_bot_iff.mp hbot
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mono_span n v)
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv0 (by rw [← hc]; simp [hall])
  have hkp := mono_memH hp d hd01 hd10 hev c (hc ▸ hv) k hk
  -- the substitution by `r` of this monomial contains `xⁿ`
  obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mono_span n ((spinH H n).op (r, 1) (mono n k)))
  have h0 : mono n 0 ∈ p := by
    refine mono_memH hp d hd01 hd10 hev e (he ▸ hp r _ hkp) 0 ?_
    have h1 := congrArg (fun q : V n => eval ![1, 0] q.1) he
    simp only [AddSubmonoidClass.coe_finsetSum, map_sum, Submodule.coe_smul, smul_eval, eval_mono, spinH_lin,
      eval_sub_mono] at h1
    rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [Fin.val_ne_zero_iff.mpr hj]) (by simp)] at h1
    simp only [Fin.val_zero, ↓reduceIte, mul_one] at h1
    rw [h1]
    exact mul_ne_zero (pow_ne_zero _ (hr 0 0)) (pow_ne_zero _ (hr 0 1))
  -- and the substitution of `xⁿ` contains everything
  rw [eq_top_iff]
  refine fun w _ => Submodule.span_le.mpr ?_ (mono_span n w)
  rintro _ ⟨j, rfl⟩
  have hr0 := hp r _ h0
  have e2 : (spinH H n).op (r, 1) (mono n 0) =
      ∑ k : Fin (n + 1), (r.1.1 0 0 ^ (n - k) * r.1.1 1 0 ^ (k : ℕ) * (n.choose k : ℂ)) • mono n k := by
    apply Subtype.ext
    rw [spinH_lin, sub_top, AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [e2] at hr0
  refine mono_memH hp d hd01 hd10 hev _ hr0 j ?_
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hr 0 0)) (pow_ne_zero _ (hr 1 0)))
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')

instance (n : ℕ) : Nontrivial (V n) := ⟨⟨mono n 0, 0, mono_ne n 0⟩⟩

/-- **Spin `n/2` is irreducible on `H`.** -/
theorem irr_spinH {n : ℕ} (d r : H) (hd01 : d.1.1 0 1 = 0) (hd10 : d.1.1 1 0 = 0)
    (hev : Function.Injective fun q : Fin (n + 1) => d.1.1 0 0 ^ (n - q) * d.1.1 1 1 ^ (q : ℕ))
    (hr : ∀ i j, r.1.1 i j ≠ 0) : Irreducible (spinH H n) :=
  ⟨inferInstance, fun p hp => irr_lin d r hd01 hd10 hev hr p fun h => hp (h, 1)⟩

/-- **`D = ℝ` for spin `n/2` on `H`.** -/
theorem endo_spinH {n : ℕ} (d r : H) (hd01 : d.1.1 0 1 = 0) (hd10 : d.1.1 1 0 = 0)
    (hev : Function.Injective fun q : Fin (n + 1) => d.1.1 0 0 ^ (n - q) * d.1.1 1 1 ^ (q : ℕ))
    (hr : ∀ i j, r.1.1 i j ≠ 0) {f : V n →ₗ[ℂ] V n} (hf : Comm (spinH H n) (spinH H n) f) :
    ∃ x : ℝ, ∀ v, f v = (x : ℂ) • v :=
  endo_real_of_lin (fun p hp => irr_lin d r hd01 hd10 hev hr p hp) hf

end SpinRestrict
