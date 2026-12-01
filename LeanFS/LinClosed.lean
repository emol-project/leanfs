import LeanFS.LinForms

/-!
# The closed shell of a spinor of a linear molecule

For odd `m` (the spinors `ω = m/2`; `m = k + 1` with `k` even) the two electrons of the closed shell `E_m²` form the
channel `0⁺`.
* `wedge₂` : `u ⊗ w ↦ u ∧ w`, a surjective intertwiner `E_m ⊗ E_m → ⋀² E_m` (`comm_wedge₂`, `wedge₂_surj`).
* `wedge_bSum`, `wedge_bM` : it vanishes on the images of `E_2m` and, for odd `m`, of `0⁻`; so `⋀² E_m` is the image of
  `0⁺`.
* `closed_e` : **the closed shell contains the trivial channel only** (`Sys.Closed`). For even `m` this is false: then
  `⋀² E_m` is `0⁻`.
* `top_lin`, `terms_lin` : the intertwiner `θ : ⋀² E_m → 0⁺` exists, and `k` electrons and `k` holes have the same
  channels; with `θ` the hole theorem `Sys.cfp_hole` applies to the shell.
-/

open ComplexConjugate TensorProduct exteriorPower

namespace LinMol

open Corep Su2Corep

/-- `u ⊗ w ↦ u ∧ w`. -/
noncomputable def wedge₂ : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ⋀[ℂ]^2 (Fin 2 → ℂ) :=
  create (Fin 2 → ℂ) 1 ∘ₗ (oneEquiv ℂ (Fin 2 → ℂ)).symm.toLinearMap.lTensor (Fin 2 → ℂ)

lemma wedge₂_tmul (u w : Fin 2 → ℂ) : wedge₂ (u ⊗ₜ w) = ιMulti ℂ 2 ![u, w] := by
  have hs : (oneEquiv ℂ (Fin 2 → ℂ)).symm w = ιMulti ℂ 1 fun _ => w := by
    rw [LinearEquiv.symm_apply_eq, oneEquiv_ιMulti]
  change create (Fin 2 → ℂ) 1 (u ⊗ₜ (oneEquiv ℂ (Fin 2 → ℂ)).symm w) = _
  rw [hs, create_det]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma comm_wedge₂ (k : ℕ) : Comm ((τ (.e k)).tprod (τ (.e k))) (extCor gradingT (τ (.e k)) 2) wedge₂ :=
  Comm.comp (comm_create 1) (comm_lTensor (τ (.e k)) (Comm.symm (comm_one gradingT (τ (.e k)))))

lemma wedge₂_surj : Function.Surjective wedge₂ := fun w =>
  det_induction (P := fun w => ∃ t, wedge₂ t = w)
    (fun v => ⟨v 0 ⊗ₜ v 1, by
      rw [wedge₂_tmul]
      congr 1
      funext i
      fin_cases i <;> rfl⟩)
    (fun x y ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, ha, hb]⟩)
    (fun c x ⟨a, ha⟩ => ⟨c • a, by rw [map_smul, ha]⟩) w

lemma wedge_self (u : Fin 2 → ℂ) : ιMulti ℂ 2 ![u, u] = 0 :=
  (ιMulti ℂ 2).map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)

lemma wedge_swap (u w : Fin 2 → ℂ) : ιMulti ℂ 2 ![w, u] = -ιMulti ℂ 2 ![u, w] := by
  have h := (ιMulti ℂ 2).map_swap ![u, w] (i := 0) (j := 1) (by decide)
  rw [← h]
  congr 1
  funext i
  fin_cases i <;> simp

lemma neg_one_odd {k : ℕ} (hk : Even k) : (-1 : ℂ) ^ (k + 1) = -1 := by
  obtain ⟨r, rfl⟩ := hk
  rw [pow_succ, ← two_mul, pow_mul]
  norm_num

/-- The image of `E_2m` is symmetric. -/
lemma wedge_bSum (v : Fin 2 → ℂ) : wedge₂ (bSum v) = 0 := by
  rw [bSum, vecMap_apply, map_add, map_smul, map_smul, wedge₂_tmul, wedge₂_tmul, wedge_self, wedge_self, smul_zero,
    smul_zero, add_zero]

/-- For odd `m` the image of `0⁻` is symmetric. -/
lemma wedge_bM (k : ℕ) (hk : Even k) (z : ℂ) : wedge₂ (bM k z) = 0 := by
  rw [bM, LinearMap.toSpanSingleton_apply, map_smul, sM, map_smul, map_sub, map_smul, wedge₂_tmul, wedge₂_tmul,
    neg_one_odd hk, wedge_swap]
  module

lemma finrank_e (k : ℕ) : Module.finrank ℂ (X (.e k)) = 2 := Module.finrank_fin_fun ℂ

/-- **The closed shell `E_m²` of a spinor (`m` odd) is `0⁺`.** -/
theorem closed_e (k : ℕ) (hk : Even k) : sysLin.Closed gradingT (.e k) 2 := by
  intro x b hb hinj
  let q : ℂ →ₗ[ℂ] ⋀[ℂ]^2 (Fin 2 → ℂ) := wedge₂ ∘ₗ bP k
  have hq : Comm (τ .zp) (extCor gradingT (τ (.e k)) 2) q := Comm.comp (comm_wedge₂ k) (comm_bP k)
  have hqs : Function.Surjective q := fun w => by
    obtain ⟨t, rfl⟩ := wedge₂_surj w
    have hr : ∀ i : Σ z, L (.e k) (.e k) z,
        wedge₂ ((coup (.e k) (.e k)).b i.1 i.2 ((coup (.e k) (.e k)).a i.1 i.2 t)) ∈ LinearMap.range q := by
      rintro ⟨z, p⟩
      have hz : z ∈ chans (.e k) (.e k) := p.2 ▸ p.1.2
      change wedge₂ ((coup (.e k) (.e k)).b z p ((coup (.e k) (.e k)).a z p t)) ∈ _
      rw [coup_b]
      generalize (coup (.e k) (.e k)).a z p t = v
      rcases z with _ | _ | j
      · exact ⟨v, by rw [show bMap (.e k) (.e k) .zp = bP k by simp [bMap]]; rfl⟩
      · rw [show bMap (.e k) (.e k) .zm = bM k by simp [bMap], wedge_bM k hk]
        exact Submodule.zero_mem _
      · obtain rfl : j = k + k + 1 := by simpa [chans] using hz
        rw [show bMap (.e k) (.e k) (.e (k + k + 1)) = bSum by simp [bMap], wedge_bSum]
        exact Submodule.zero_mem _
    have e : wedge₂ t = ∑ i : Σ z, L (.e k) (.e k) z,
        wedge₂ ((coup (.e k) (.e k)).b i.1 i.2 ((coup (.e k) (.e k)).a i.1 i.2 t)) :=
      (congrArg wedge₂ ((coup (.e k) (.e k)).complete t).symm).trans (map_sum wedge₂ _ _)
    have hm : wedge₂ t ∈ LinearMap.range q := by
      rw [e]
      exact Submodule.sum_mem _ fun i _ => hr i
    exact LinearMap.mem_range.mp hm
  have hnt : Nontrivial (X x) := (distinct.1 x).1
  have hqi : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot]
    rcases irr_zp.2 (LinearMap.ker q) (fun g v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      rw [hq, hv, map_zero]) with h | h
    · exact h
    · exfalso
      obtain ⟨u, hu⟩ := exists_ne (0 : X x)
      have h0 : b u = 0 := by
        obtain ⟨a, ha⟩ := hqs (b u)
        rw [← ha]
        exact LinearMap.mem_ker.mp (h ▸ Submodule.mem_top)
      exact hu (hinj (h0.trans (map_zero b).symm))
  let Q := LinearEquiv.ofBijective q ⟨hqi, hqs⟩
  have hQ : Comm (extCor gradingT (τ (.e k)) 2) (τ .zp) Q.symm.toLinearMap := Comm.symm (f := Q) hq
  have hf : Comm (τ x) (τ .zp) (Q.symm.toLinearMap ∘ₗ b) := Comm.comp hQ hb
  have hfi : Function.Injective (Q.symm.toLinearMap ∘ₗ b) := Q.symm.injective.comp hinj
  by_contra hx
  rcases schur (distinct.1 x) irr_zp _ hf with h0 | hbij
  · obtain ⟨u, hu⟩ := exists_ne (0 : X x)
    exact hu (hfi ((LinearMap.congr_fun h0 u).trans (map_zero _).symm))
  · exact distinct.2 x .zp hx _ hf hbij

/-- **The intertwiner `θ : ⋀² E_m → 0⁺`** of the closed shell of a spinor: with it the hole theorem `Sys.cfp_hole`
applies to the shell. -/
theorem top_lin (k : ℕ) (hk : Even k) : ∃ θ : ⋀[ℂ]^2 (X (.e k)) →ₗ[ℂ] X sysLin.o,
    Comm (extCor gradingT (τ (.e k)) 2) (τ sysLin.o) θ ∧ Function.Injective θ :=
  sysLin.exists_top gradingT (finrank_e k) (closed_e k hk)

/-- `a` electrons and `a` holes of a spinor shell have the same channels, equally often. -/
theorem terms_lin {k : ℕ} (hk : Even k) {a l : ℕ} (h : a + l = 2) {R R' : Ch → Type*} [∀ x, Fintype (R x)]
    [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)] [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)]
    [Fintype (Σ x, R' x)] (D : Decomp (extCor gradingT (τ (.e k)) a) τ R)
    (D' : Decomp (extCor gradingT (τ (.e k)) l) τ R') (J : Ch) : Fintype.card (R J) = Fintype.card (R' J) :=
  sysLin.terms_equal (finrank_e k) (closed_e k hk) h D D' J

end LinMol
