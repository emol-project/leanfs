import LeanFS.HoweSchur
import LeanFS.HoweTime
import LeanFS.ProdOStar
import LeanFS.CatSemi

/-!
# Howe duality: the direct-product form of time reversal as an outer product

For a group `G₀ × Z₄` of the shell (`T` antilinear, `Inv ρ β`), the shell with the quasi-spin group and **one** time
reversal is the group `Pr G₀ SU(2)` of `Cor.outer`. On `⊕ P_m ⊗ V(Ωo - m)` it acts by the outer products
`P_m ⊠ V(Ωo - m)` (`spinS`, time reversal `Su2Corep.T` on the second factor); moved to `⋀E` by `Ψ`:

* `spin_tr` : on `V d` the time reversal of `spin d` is `spinL(J) ∘ κ`, `J = weylQ 1`.
* `extAll_one_of_mem`, `extAll_mul_of_mem`, **`primCor`** : the group of the shell on `P_m` (`primT`).
* `extAll_Ψ_lin` : a linear element is `g ⊗ 1` on `⊕ P_m ⊗ V(Ωo - m)` (`extAll_Ψ` for an antilinear one).
* **`howeOut`** : `⊕_m P_m ⊠ V(Ωo - m)` (`Cor.pi` of `Cor.outer`); **`howeT`** : the same moved to `⋀E` by `howeΨe`,
  so that **`comm_howeΨe`** : `Ψ` is an isomorphism of the two.
* **`howeT_inl`**, **`howeT_inr`**, **`howeT_tr`** : on `⋀E` the elements of `G₀` act as the shell group
  (`extAll`), those of `SU(2)` as `qsGrp`, and time reversal as **`qsGrp(J) ∘ t`**, the direct-product form of
  `qsGrp_weyl_comm` (which maps `⋀ⁿ` to `⋀^(N-n)`); **`howeT_tr_sq`** : its square is `(-1)^Ωo` when `t² = -1` on
  `E` (`t² = (-1)ⁿ` alone is not constant).
* **`distinct_howeOut`** : if each `P_m` is irreducible under `G₀`, the `P_m ⊠ V(Ωo - m)` are distinct channels.
-/

open TensorProduct exteriorPower ComplexConjugate MvPolynomial

namespace Corep

open Su2Corep

/-- **Time reversal on `V d`** is `spinL(J) ∘ κ`. -/
lemma spin_tr (d : ℕ) (v : V d) :
    (spin d).op ((1 : SU2), Multiplicative.ofAdd (1 : ZMod 4)) v = spinL d (weylQ 1 (by simp)) (kapV d v) := by
  have hJ : (weylQ 1 (by simp)).1 = eps := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [weylQ, Su2Corep.mk, eps]
  have h1 : (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 4))).val = 1 := rfl
  have h0 : (Multiplicative.toAdd (1 : Multiplicative (ZMod 4))).val = 0 := rfl
  apply Subtype.ext
  change (subHom 1 * Su2Corep.T ^ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 4))).val) v.1 =
    (subHom (weylQ 1 (by simp)) * Su2Corep.T ^ (Multiplicative.toAdd (1 : Multiplicative (ZMod 4))).val) (kap v.1)
  rw [h1, h0, map_one, one_mul, pow_one, pow_zero, mul_one]
  change sub eps (kap v.1) = sub (weylQ 1 (by simp)).1 (kap v.1)
  rw [hJ]

lemma pi_op_single {G : Type*} [Group G] {anti : G → Bool} {J : Type*} [DecidableEq J] {V : J → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] (ρ : ∀ j, Cor anti (V j)) (g : G) (j : J) (v : V j) :
    (Cor.pi ρ).op g (Pi.single j v) = Pi.single j ((ρ j).op g v) := by
  funext j'
  by_cases h : j' = j
  · subst h; simp [Cor.pi_apply]
  · simp [Cor.pi_apply, Pi.single_eq_of_ne h]

section Group

variable {E : Type} [AddCommGroup E] [Module ℂ E] {N : ℕ} (e : Module.Basis (Fin N) ℂ E)
variable {G : Type*} [Group G] {anti : G → Bool} (hgr : IsGrading anti) (ρ : Cor anti E)

include e in
lemma extAll_one_of_mem {n : ℕ} {x : ExteriorAlgebra ℂ E} (hx : x ∈ ⋀[ℂ]^n E) (hnN : n ≤ N) :
    extAll hgr ρ 1 x = x := by
  rw [extAll_of_mem hgr ρ 1 hx (by rw [finrank_basis e]; exact hnN), map_one]; rfl

include e in
lemma extAll_mul_of_mem (g h : G) {n : ℕ} {x : ExteriorAlgebra ℂ E} (hx : x ∈ ⋀[ℂ]^n E) (hnN : n ≤ N) :
    extAll hgr ρ (g * h) x = extAll hgr ρ g (extAll hgr ρ h x) := by
  have hf : n ≤ Module.finrank ℂ E := by rw [finrank_basis e]; exact hnN
  rw [extAll_of_mem hgr ρ h hx hf, extAll_of_mem hgr ρ (g * h) hx hf,
    extAll_of_mem hgr ρ g (Submodule.coe_mem _) hf, map_mul]
  rfl

end Group

section Outer

variable {E : Type} [AddCommGroup E] [Module ℂ E]
variable {β : Bil E} {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)
variable {G₀ : Type*} [Group G₀] (ρ : Cor (antiT (G₀ := G₀)) E) (hinv : Inv ρ β) {Ωo : ℕ} (hN : N = 2 * Ωo)

include hβ hn hd in
/-- **A linear element is `g ⊗ 1` on `⊕ P_m ⊗ V(Ωo - m)`.** -/
theorem extAll_Ψ_lin {G : Type*} [Group G] {anti : G → Bool} (hgr : IsGrading anti) (ρ : Cor anti E)
    (hinv : Inv ρ β) {t : G} (ht : anti t = false) (m : Fin (Ωo + 1)) (p : primS e bs β m) (v : V (Ωo - m)) :
    extAll hgr ρ t (howeΨ e bs β Ωo (Pi.single m (p ⊗ₜ v))) =
      howeΨ e bs β Ωo (Pi.single m (primT hgr ρ e bs hβ hn hd hinv t hN m p ⊗ₜ v)) := by
  rw [Ψ_single_sum e bs, Ψ_single_sum e bs, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hp := ((mem_primS e bs).mp p.2).1
  have h1 := k.2
  have h2 := m.2
  rw [extAll_smul, extAll_Lpow hgr ρ e bs hβ hn hd hinv t hp k (by omega), ht]
  simp [cj]
  rfl

/-- **The group of the shell on `P_m`.** -/
noncomputable def primCor (m : Fin (Ωo + 1)) : Cor (antiT (G₀ := G₀)) (primS e bs β m) :=
  Cor.ofAct (fun g => AddMonoidHom.mk' (primT gradingT ρ e bs hβ hn hd hinv g hN m)
      fun p q => Subtype.ext (map_add (extAll gradingT ρ g) _ _))
    (fun p => Subtype.ext (extAll_one_of_mem e gradingT ρ ((mem_primS e bs).mp p.2).1 (by have := m.2; omega)))
    (fun g h p => Subtype.ext (extAll_mul_of_mem e gradingT ρ g h ((mem_primS e bs).mp p.2).1
      (by have := m.2; omega)))
    (fun g c p => Subtype.ext (extAll_smul gradingT ρ g c p))

lemma primCor_coe (m : Fin (Ωo + 1)) (g : G₀ × Multiplicative (ZMod 4)) (p : primS e bs β m) :
    (((primCor e bs hβ hn hd ρ hinv hN m).op g p : primS e bs β m) : ExteriorAlgebra ℂ E) =
      extAll gradingT ρ g p := rfl

/-- **`⊕_m P_m ⊠ V(Ωo - m)`**: the shell and the quasi-spin group with one time reversal. -/
noncomputable def howeOut : Cor (antiPr (G₀ := G₀) (H₀ := SU2)) (QDom e bs β Ωo) :=
  Cor.pi fun m => (primCor e bs hβ hn hd ρ hinv hN m).outer (spinS (Ωo - m))

/-- **`⊕_m P_m ⊠ V(Ωo - m)` moved to `⋀E` by `Ψ`.** -/
noncomputable def howeT : Cor (antiPr (G₀ := G₀) (H₀ := SU2)) (ExteriorAlgebra ℂ E) :=
  Cor.ofAct (fun g => AddMonoidHom.mk' (fun x => howeΨe e bs hβ hn hd hN
      ((howeOut e bs hβ hn hd ρ hinv hN).op g ((howeΨe e bs hβ hn hd hN).symm x)))
      fun x y => by simp only [map_add])
    (fun v => by simp only [AddMonoidHom.mk'_apply, map_one, one_apply_eq_self, LinearEquiv.apply_symm_apply])
    (fun g h v => by
      simp only [AddMonoidHom.mk'_apply, LinearEquiv.symm_apply_apply, map_mul, mul_apply_eq_comp])
    (fun g c v => by
      simp only [AddMonoidHom.mk'_apply]
      rw [map_smul, op_cj, map_smul])

lemma howeT_Ψ (g : Pr G₀ SU2) (q : QDom e bs β Ωo) :
    (howeT e bs hβ hn hd ρ hinv hN).op g (howeΨ e bs β Ωo q) =
      howeΨ e bs β Ωo ((howeOut e bs hβ hn hd ρ hinv hN).op g q) := by
  change howeΨe e bs hβ hn hd hN ((howeOut e bs hβ hn hd ρ hinv hN).op g
    ((howeΨe e bs hβ hn hd hN).symm (howeΨe e bs hβ hn hd hN q))) = _
  rw [LinearEquiv.symm_apply_apply]; rfl

/-- **`Ψ` is an isomorphism** of `⊕_m P_m ⊠ V(Ωo - m)` with the shell and the quasi-spin group on `⋀E`. -/
theorem comm_howeΨe : Comm (howeOut e bs hβ hn hd ρ hinv hN) (howeT e bs hβ hn hd ρ hinv hN)
    (howeΨe e bs hβ hn hd hN).toLinearMap := fun g q =>
  (howeT_Ψ e bs hβ hn hd ρ hinv hN g q).symm

/-- **`SU(2)` acts as the quasi-spin group.** -/
theorem howeT_inr (h : SU2) (x : ExteriorAlgebra ℂ E) :
    (howeT e bs hβ hn hd ρ hinv hN).op (inr h) x = qsGrp e bs hβ hn hd hN h x := by
  obtain ⟨q, rfl⟩ := (howeΨ_bijective e bs hβ hn hd hN).2 x
  rw [howeT_Ψ, qsGrp_Ψ]
  congr 1
  funext m
  exact outer_inr_eq _ _ h (q m)

/-- **`G₀` acts as the group of the shell.** -/
theorem howeT_inl (g : G₀) (x : ExteriorAlgebra ℂ E) :
    (howeT e bs hβ hn hd ρ hinv hN).op (inl g) x = extAll gradingT ρ (g, 1) x := by
  obtain ⟨q, rfl⟩ := (howeΨ_bijective e bs hβ hn hd hN).2 x
  rw [howeT_Ψ, ← Finset.univ_sum_single q]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  induction q m using TensorProduct.inductionOn with
  | tmul p v =>
    rw [howeOut, pi_op_single, outer_inl, extAll_Ψ_lin e bs hβ hn hd hN gradingT ρ hinv rfl]
    rfl
  | add a b ha hb => simp only [Pi.single_add, map_add, ha, hb]

/-- **Time reversal acts as `qsGrp(J) ∘ t`**, the direct-product form. -/
theorem howeT_tr (x : ExteriorAlgebra ℂ E) :
    (howeT e bs hβ hn hd ρ hinv hN).op trP x =
      qsGrp e bs hβ hn hd hN (weylQ 1 (by simp)) (extAll gradingT ρ (1, Multiplicative.ofAdd 1) x) := by
  obtain ⟨q, rfl⟩ := (howeΨ_bijective e bs hβ hn hd hN).2 x
  rw [howeT_Ψ, ← Finset.univ_sum_single q]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  induction q m using TensorProduct.inductionOn with
  | tmul p v =>
    rw [howeOut, pi_op_single, outer_tmul, extAll_Ψ gradingT ρ e bs hβ hn hd hinv rfl hN, qsGrp_Ψ, qRep_single,
      LinearMap.lTensor_tmul, ← spin_tr]
    rfl
  | add a b ha hb => simp only [Pi.single_add, map_add, ha, hb]

include hβ hn hd in
/-- **`(qsGrp(J) ∘ t)² = (-1)^Ωo`** if `t² = -1` on `E`: `(-1)ᵐ` on `P_m` and `(-1)^(Ωo - m)` on `V(Ωo - m)`. -/
theorem howeT_tr_sq (htt : ∀ v, ρ.op trT (ρ.op trT v) = -v) (x : ExteriorAlgebra ℂ E) :
    (howeT e bs hβ hn hd ρ hinv hN).op trP ((howeT e bs hβ hn hd ρ hinv hN).op trP x) = ((-1 : ℂ) ^ Ωo) • x := by
  obtain ⟨q, rfl⟩ := (howeΨ_bijective e bs hβ hn hd hN).2 x
  rw [howeT_Ψ, howeT_Ψ, ← map_smul]
  congr 1
  funext m
  have hP : ∀ p : primS e bs β m, (primCor e bs hβ hn hd ρ hinv hN m).op (1, Multiplicative.ofAdd 1)
      ((primCor e bs hβ hn hd ρ hinv hN m).op (1, Multiplicative.ofAdd 1) p) = ((-1 : ℂ) ^ (m : ℕ)) • p := fun p =>
    Subtype.ext (extAll_sq gradingT ρ htt ((mem_primS e bs).mp p.2).1
      (by rw [finrank_basis e]; have := m.2; omega))
  have h := outer_tr_sq (primCor e bs hβ hn hd ρ hinv hN m) (spinS (Ωo - m)) _ _ hP (Tsq_spinS (Ωo - m)) (q m)
  change ((primCor e bs hβ hn hd ρ hinv hN m).outer (spinS (Ωo - m))).op trP
    (((primCor e bs hβ hn hd ρ hinv hN m).outer (spinS (Ωo - m))).op trP (q m)) = ((-1 : ℂ) ^ Ωo • q) m
  rw [h, Pi.smul_apply, ← pow_add, show (m : ℕ) + (Ωo - m) = Ωo by have := m.2; omega]

/-- **The channels `P_m ⊠ V(Ωo - m)` are distinct** when each `P_m` is irreducible under the linear elements
`G₀` of the shell (`IrrLin`; true for the symplectic group, `HoweSpIrr`, not for a smaller spatial group): they are
irreducible (`irreducible_outer`) and, for `m ≠ m'`, a bijective intertwiner would give one of `SU(2)` from
`V(Ωo - m)` onto `V(Ωo - m')` (`slice_right`), of another dimension. -/
theorem distinct_howeOut [∀ m : Fin (Ωo + 1), FiniteDimensional ℂ (primS e bs β m)]
    (hPl : ∀ m, IrrLin (primCor e bs hβ hn hd ρ hinv hN m)) :
    Distinct (fun m : Fin (Ωo + 1) => (primCor e bs hβ hn hd ρ hinv hN m).outer (spinS (Ωo - m))) := by
  refine ⟨fun m => irreducible_outer (hPl m) (irrLin_spinS _), fun m m' hmm f hf hb => hmm ?_⟩
  have := nontrivial_outer (hPl m) (irrLin_spinS (Ωo - m))
  have hne : f ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : primS e bs β m ⊗[ℂ] V (Ωo - m))
    intro h0
    exact hx (hb.1 (by rw [h0, LinearMap.zero_apply, map_zero]))
  obtain ⟨L, hL0, hL⟩ := slice_right (fun h x => hf (inr h) x) hne
  have hdim := LinearEquiv.finrank_eq
    (LinearEquiv.ofBijective L ((irrLin_spinS (Ωo - m)).bij (irrLin_spinS (Ωo - m')) L hL hL0))
  rw [finrank_V, finrank_V] at hdim
  have := m.2
  have := m'.2
  exact Fin.ext (by omega)

end Outer

end Corep
