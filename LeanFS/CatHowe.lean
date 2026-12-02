import LeanFS.CatOuter
import LeanFS.HoweComm
import LeanFS.CatSemi

/-!
# Howe duality in the category (stage K6)

The shell `⋀E` (`N = 2Ωo` orbitals, a nondegenerate antisymmetric form `β`) as an object of the category of the group
`SpG β × SU(2)_Q` without antilinear elements; `SpG β` is the group of invertible linear maps preserving `β`
(the linear elements of `G × SU(2)_S` map into it, `LS.pull`).

* `schurV_ne`, `schurV_eq` : **Schur's lemma for `SU(2)` acting linearly on the spins** (from `irreducible_su2`):
  an `SU(2)`-map `V d → V d'` is zero for `d ≠ d'` and a multiple of the identity for `d = d'`;
  `schurPV_ne`, `schurPV_eq` : into `P ⊗ V d'` (`SU(2)` on the second factor) it is zero, or `v ↦ p ⊗ v`.
* **`qsHom_eq`**, **`multEquivQ`** : **the `SU(2)_Q`-maps `V(Ωo - m) → ⋀E` are `v ↦ Ψ(p ⊗ v)`, `p ∈ P_m`** — the
  multiplicity space for the group (`multEquiv` is the same for the `sl₂` triple).
* **`qs_commutantG`** : **a linear map commutes with `SU(2)_Q` iff it is `⊕_m A_m ⊗ 1` through `Ψ`** (`qs_commutant`
  for the group); `comm_restrict` : then `A_m` is its restriction to `P_m`.
* `SpG`, `pObj m` (`P_m` for `SpG β`), `vObj d` (spin `d/2` for `SU(2)`), **`shellObj`** (`⋀E` for `SpG β × SU(2)_Q`,
  `g` as `ExteriorAlgebra.map g`, `h` as `qsGrp h`; they commute by `qsGrp_comm`).
* **`howeIso`** : **`⋀E ≅ ⨁_m P_m ⊠ V(Ωo - m)`** in `CorCat` (`outerLin`, biproduct of `CatSemi`), from `howeΨ`.
* `qsObj` : the shell for `SU(2)_Q` alone (`pullF` along `inr`); **`multCat`** :
  `Hom(V(Ωo - m), ⋀E) ≃+ P_m`; **`endQsEquiv`** : **`End(⋀E) ≃+* ∏_m End(P_m)`** over `SU(2)_Q`.
-/

open CategoryTheory Limits TensorProduct exteriorPower Su2Corep

namespace Corep

/-! ### Linear corepresentations -/

/-- A corepresentation without antilinear elements from complex linear maps. -/
def Cor.ofLin {K M : Type*} [Group K] [AddCommGroup M] [Module ℂ M] (ρ : K →* Module.End ℂ M) :
    Cor (fun _ : K => false) M where
  op :=
    { toFun := fun g => (ρ g).restrictScalars ℝ
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
  semilinear g c v := by
    change ρ g (c • v) = c • ρ g v
    exact map_smul _ c v

/-! ### Schur's lemma for the spins of `SU(2)`, linearly -/

section Schur

variable {d d' : ℕ}

instance finV (d : ℕ) : FiniteDimensional ℂ (V d) := Module.Finite.of_basis (monoBasis d)

lemma inv_ker (f : V d →ₗ[ℂ] V d') (hf : ∀ h v, f (spinL d h v) = spinL d' h (f v)) :
    ∀ g : SU2, ∀ v ∈ LinearMap.ker f, (spin d).op (g, 1) v ∈ LinearMap.ker f := fun g v hv => by
  rw [LinearMap.mem_ker] at hv ⊢
  rw [← spinL_apply, hf, hv, map_zero]

lemma inv_range (f : V d →ₗ[ℂ] V d') (hf : ∀ h v, f (spinL d h v) = spinL d' h (f v)) :
    ∀ g : SU2, ∀ v ∈ LinearMap.range f, (spin d').op (g, 1) v ∈ LinearMap.range f := by
  rintro g _ ⟨w, rfl⟩
  exact ⟨spinL d g w, by rw [hf]; rfl⟩

/-- **Schur, different spins**: an `SU(2)`-map `V d → V d'` with `d ≠ d'` is zero. -/
theorem schurV_ne (hdd : d ≠ d') (f : V d →ₗ[ℂ] V d') (hf : ∀ h v, f (spinL d h v) = spinL d' h (f v)) :
    f = 0 := by
  by_contra h0
  have hk : LinearMap.ker f = ⊥ := (irreducible_su2 d _ (inv_ker f hf)).resolve_right
    fun h => h0 (LinearMap.ker_eq_top.mp h)
  have hr : LinearMap.range f = ⊤ := (irreducible_su2 d' _ (inv_range f hf)).resolve_left
    fun h => h0 (LinearMap.range_eq_bot.mp h)
  have := (LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hk, LinearMap.range_eq_top.mp hr⟩).finrank_eq
  rw [Module.finrank_eq_card_basis (monoBasis d), Module.finrank_eq_card_basis (monoBasis d'),
    Fintype.card_fin, Fintype.card_fin] at this
  omega

/-- **Schur, the same spin**: an `SU(2)`-map `V d → V d` is a multiple of the identity. -/
theorem schurV_eq (f : V d →ₗ[ℂ] V d) (hf : ∀ h v, f (spinL d h v) = spinL d h (f v)) :
    ∃ c : ℂ, ∀ v, f v = c • v := by
  have : Nontrivial (V d) := ⟨⟨mono d 0, 0, Su2Corep.mono_ne d 0⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  have hinv : ∀ g : SU2, ∀ v ∈ Module.End.eigenspace f c, (spin d).op (g, 1) v ∈ Module.End.eigenspace f c := fun g v hv => by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [← spinL_apply, hf, hv, map_smul]
  have htop := (irreducible_su2 d _ hinv).resolve_left (Module.End.hasEigenvalue_iff.mp hc)
  refine ⟨c, fun v => Module.End.mem_eigenspace_iff.mp ?_⟩
  rw [htop]; exact Submodule.mem_top

variable {P : Type*} [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]

/-- `P ⊗ W ≃ (Fin n → W)` from a basis of `P`. -/
noncomputable def tsplit (W : Type*) [AddCommGroup W] [Module ℂ W] :
    P ⊗[ℂ] W ≃ₗ[ℂ] (Fin (Module.finrank ℂ P) → W) :=
  TensorProduct.comm ℂ P W ≪≫ₗ TensorProduct.congr (LinearEquiv.refl ℂ W) (Module.finBasis ℂ P).equivFun ≪≫ₗ
    TensorProduct.piScalarRight ℂ ℂ W _

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

lemma tsplit_tmul (p : P) (w : W) :
    tsplit (P := P) W (p ⊗ₜ w) = fun i => (Module.finBasis ℂ P).equivFun p i • w := by
  simp [tsplit]

lemma tsplit_lTensor (A : W →ₗ[ℂ] W) (t : P ⊗[ℂ] W) (i : Fin (Module.finrank ℂ P)) :
    tsplit W (A.lTensor P t) i = A (tsplit W t i) := by
  induction t using TensorProduct.inductionOn with
  | tmul p w => simp only [LinearMap.lTensor_tmul, tsplit_tmul, map_smul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

lemma comp_eqv (φ : V d →ₗ[ℂ] P ⊗[ℂ] V d') (hφ : ∀ h v, φ (spinL d h v) = (spinL d' h).lTensor P (φ v))
    (i : Fin (Module.finrank ℂ P)) (h : SU2) (v : V d) :
    (LinearMap.proj i ∘ₗ (tsplit (P := P) (V d')).toLinearMap ∘ₗ φ) (spinL d h v) =
      spinL d' h ((LinearMap.proj i ∘ₗ (tsplit (P := P) (V d')).toLinearMap ∘ₗ φ) v) := by
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply, hφ, tsplit_lTensor]

/-- Into `P ⊗ V d'` with `d ≠ d'`: zero. -/
theorem schurPV_ne (hdd : d ≠ d') (φ : V d →ₗ[ℂ] P ⊗[ℂ] V d')
    (hφ : ∀ h v, φ (spinL d h v) = (spinL d' h).lTensor P (φ v)) : φ = 0 :=
  LinearMap.ext fun v => (tsplit (P := P) (V d')).injective (funext fun i => by
    simpa using LinearMap.congr_fun (schurV_ne hdd _ (comp_eqv φ hφ i)) v)

/-- **Into `P ⊗ V d`: `v ↦ p ⊗ v`.** -/
theorem schurPV_eq (φ : V d →ₗ[ℂ] P ⊗[ℂ] V d) (hφ : ∀ h v, φ (spinL d h v) = (spinL d h).lTensor P (φ v)) :
    ∃ p : P, ∀ v, φ v = p ⊗ₜ v := by
  choose c hc using fun i => schurV_eq _ (comp_eqv φ hφ i)
  refine ⟨(Module.finBasis ℂ P).equivFun.symm c, fun v => (tsplit (P := P) (V d)).injective (funext fun i => ?_)⟩
  simp only [tsplit_tmul, LinearEquiv.apply_symm_apply]
  simpa using hc i v

end Schur

/-! ### The multiplicity spaces and the commutant for the group `SU(2)_Q` -/

section Howe

variable {E : Type} [AddCommGroup E] [Module ℂ E]
variable {β : Bil E} {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)

instance finPrim (m : ℕ) : FiniteDimensional ℂ (primS e bs β m) := by
  have : Module.Finite ℂ E := Module.Finite.of_basis e
  exact Submodule.finiteDimensional_of_le (S₂ := ⋀[ℂ]^m E) inf_le_left

lemma qRep_apply {Ωo : ℕ} (h : SU2) (q : QDom e bs β Ωo) (m : Fin (Ωo + 1)) :
    qRep e bs β Ωo h q m = (spinL (Ωo - m) h).lTensor _ (q m) := rfl

lemma qsGrp_symm {Ωo : ℕ} (hN : N = 2 * Ωo) (h : SU2) (x : ExteriorAlgebra ℂ E) :
    (howeΨe e bs hβ hn hd hN).symm (qsGrp e bs hβ hn hd hN h x) =
      qRep e bs β Ωo h ((howeΨe e bs hβ hn hd hN).symm x) :=
  (howeΨe e bs hβ hn hd hN).symm_apply_apply _

/-- The `SU(2)_Q`-maps from `V d` to the shell. -/
def qsHom {Ωo : ℕ} (hN : N = 2 * Ωo) (d : ℕ) : Submodule ℂ (V d →ₗ[ℂ] ExteriorAlgebra ℂ E) where
  carrier := {φ | ∀ h v, φ (spinL d h v) = qsGrp e bs hβ hn hd hN h (φ v)}
  add_mem' := fun hφ hψ h v => by simp [hφ h v, hψ h v]
  zero_mem' := fun h v => by simp
  smul_mem' := fun c φ hφ h v => by simp [hφ h v]

lemma psiOf_mem {Ωo : ℕ} (hN : N = 2 * Ωo) (m : Fin (Ωo + 1)) (p : primS e bs β m) :
    psiOf e bs m p ∈ qsHom e bs hβ hn hd hN (Ωo - m) := fun h v => by
  simp only [psiOf, LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.coe_single]
  rw [qsGrp_Ψ, qRep_single, LinearMap.lTensor_tmul]

/-- **An `SU(2)_Q`-map from `V(Ωo - m)` to the shell is `v ↦ Ψ(p ⊗ v)`** with `p ∈ P_m`. -/
theorem qsHom_eq {Ωo : ℕ} (hN : N = 2 * Ωo) (m : Fin (Ωo + 1)) {φ : V (Ωo - m) →ₗ[ℂ] ExteriorAlgebra ℂ E}
    (hφ : φ ∈ qsHom e bs hβ hn hd hN (Ωo - m)) : ∃ p : primS e bs β m, φ = psiOf e bs m p := by
  set Ψe := howeΨe e bs hβ hn hd hN
  have hc : ∀ (m' : Fin (Ωo + 1)) h v,
      (LinearMap.proj (R := ℂ) (φ := fun m : Fin (Ωo + 1) => primS e bs β m ⊗[ℂ] V (Ωo - m)) m' ∘ₗ Ψe.symm.toLinearMap ∘ₗ φ)
        (spinL _ h v) = (spinL (Ωo - m') h).lTensor _ ((LinearMap.proj (R := ℂ)
          (φ := fun m : Fin (Ωo + 1) => primS e bs β m ⊗[ℂ] V (Ωo - m)) m' ∘ₗ Ψe.symm.toLinearMap ∘ₗ φ) v) := fun m' h v => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply]
    rw [hφ h v, qsGrp_symm]; rfl
  obtain ⟨p, hp⟩ := schurPV_eq _ (hc m)
  refine ⟨p, LinearMap.ext fun v => ?_⟩
  have hq : Ψe.symm (φ v) = Pi.single m (p ⊗ₜ v) := funext fun m' => by
    by_cases hm : m' = m
    · subst hm; rw [Pi.single_eq_same]; exact hp v
    · rw [Pi.single_eq_of_ne hm]
      have h1 := m.2
      have h2 := m'.2
      have h3 : (m' : ℕ) ≠ m := fun h => hm (Fin.ext h)
      exact LinearMap.congr_fun (schurPV_ne (show Ωo - (m : ℕ) ≠ Ωo - m' by omega) _ (hc m')) v
  have := congrArg Ψe hq
  rw [LinearEquiv.apply_symm_apply] at this
  rw [this]; rfl

/-- **The multiplicity space of `V(Ωo - m)` for the group `SU(2)_Q` is `P_m`.** -/
noncomputable def multEquivQ {Ωo : ℕ} (hN : N = 2 * Ωo) (m : Fin (Ωo + 1)) :
    qsHom e bs hβ hn hd hN (Ωo - m) ≃ₗ[ℂ] primS e bs β m where
  toFun φ := ⟨φ.1 (monoBasis (Ωo - m) 0), by
    obtain ⟨p, hp⟩ := qsHom_eq e bs hβ hn hd hN m φ.2
    rw [hp, psiOf_mono0]; exact p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨psiOf e bs m p, psiOf_mem e bs hβ hn hd hN m p⟩
  left_inv φ := by
    obtain ⟨p, hp⟩ := qsHom_eq e bs hβ hn hd hN m φ.2
    refine Subtype.ext ?_
    change psiOf e bs m ⟨φ.1 (monoBasis (Ωo - m) 0), _⟩ = φ.1
    conv_rhs => rw [hp]
    congr 1
    exact Subtype.ext ((congrArg (fun f => f (monoBasis (Ωo - m) 0)) hp).trans (psiOf_mono0 e bs m p))
  right_inv p := Subtype.ext (psiOf_mono0 e bs m p)

/-- An endomorphism commuting with `SU(2)_Q` keeps each `P_m`. -/
theorem qs_mem {Ωo : ℕ} (hN : N = 2 * Ωo) {T : Module.End ℂ (ExteriorAlgebra ℂ E)}
    (hT : ∀ h x, T (qsGrp e bs hβ hn hd hN h x) = qsGrp e bs hβ hn hd hN h (T x)) (m : Fin (Ωo + 1))
    (x : ExteriorAlgebra ℂ E) (hx : x ∈ primS e bs β m) : T x ∈ primS e bs β m := by
  have hφ : T ∘ₗ psiOf e bs m ⟨x, hx⟩ ∈ qsHom e bs hβ hn hd hN (Ωo - m) := fun h v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, psiOf_mem e bs hβ hn hd hN m _ h v, hT]
  obtain ⟨p, hp⟩ := qsHom_eq e bs hβ hn hd hN m hφ
  have h1 := LinearMap.congr_fun hp (monoBasis (Ωo - m) 0)
  rw [LinearMap.comp_apply, psiOf_mono0, psiOf_mono0] at h1
  have h2 : T x = p := h1
  rw [h2]; exact p.2

/-- Through `Ψ`, an endomorphism commuting with `SU(2)_Q` is `⊕_m A_m ⊗ 1` with `A_m` its restriction to `P_m`. -/
theorem comm_restrict {Ωo : ℕ} (hN : N = 2 * Ωo) {T : Module.End ℂ (ExteriorAlgebra ℂ E)}
    (hT : ∀ h x, T (qsGrp e bs hβ hn hd hN h x) = qsGrp e bs hβ hn hd hN h (T x)) :
    T ∘ₗ howeΨ e bs β Ωo = howeΨ e bs β Ωo ∘ₗ aQ e bs (fun m => T.restrict (qs_mem e bs hβ hn hd hN hT m)) := by
  refine LinearMap.pi_ext' fun m => TensorProduct.ext' fun p v => ?_
  have hφ : T ∘ₗ psiOf e bs m p ∈ qsHom e bs hβ hn hd hN (Ωo - m) := fun h v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, psiOf_mem e bs hβ hn hd hN m p h v, hT]
  obtain ⟨p', hp'⟩ := qsHom_eq e bs hβ hn hd hN m hφ
  have h0 : T.restrict (qs_mem e bs hβ hn hd hN hT m) p = p' := Subtype.ext (by
    have := LinearMap.congr_fun hp' (monoBasis (Ωo - m) 0)
    rw [LinearMap.comp_apply, psiOf_mono0, psiOf_mono0] at this
    exact this)
  have := LinearMap.congr_fun hp' v
  simp only [LinearMap.comp_apply, LinearMap.coe_single, aQ_single, LinearMap.rTensor_tmul, h0]
  exact this

lemma aQ_qRep {Ωo : ℕ} (A : ∀ m : Fin (Ωo + 1), Module.End ℂ (primS e bs β m)) (h : SU2) (q : QDom e bs β Ωo) :
    aQ e bs A (qRep e bs β Ωo h q) = qRep e bs β Ωo h (aQ e bs A q) :=
  funext fun m => rl_comm (A m) (spinL (Ωo - m) h) (q m)

/-- **The commutant of the group `SU(2)_Q` is `⊕_m End(P_m)`**: `T` commutes with every `qsGrp h` iff
`T Ψ = Ψ (⊕_m A_m ⊗ 1)`. -/
theorem qs_commutantG {Ωo : ℕ} (hN : N = 2 * Ωo) (T : Module.End ℂ (ExteriorAlgebra ℂ E)) :
    (∀ h x, T (qsGrp e bs hβ hn hd hN h x) = qsGrp e bs hβ hn hd hN h (T x)) ↔
      ∃ A : ∀ m : Fin (Ωo + 1), Module.End ℂ (primS e bs β m),
        T ∘ₗ howeΨ e bs β Ωo = howeΨ e bs β Ωo ∘ₗ aQ e bs A := by
  refine ⟨fun hT => ⟨_, comm_restrict e bs hβ hn hd hN hT⟩, ?_⟩
  rintro ⟨A, hA⟩ h x
  obtain ⟨q, rfl⟩ := (howeΨ_bijective e bs hβ hn hd hN).2 x
  have h1 := fun q => LinearMap.congr_fun hA q
  simp only [LinearMap.comp_apply] at h1
  rw [qsGrp_Ψ, h1, h1, aQ_qRep, qsGrp_Ψ]

/-! ### The objects -/

/-- **The group of `β`**: invertible linear maps preserving `β`. -/
def SpG (β : Bil E) : Subgroup (E ≃ₗ[ℂ] E) where
  carrier := {g | ∀ u v, β (g u) (g v) = β u v}
  mul_mem' := fun hg hh u v => (hg _ _).trans (hh u v)
  one_mem' := fun _ _ => rfl
  inv_mem' := fun {g} hg u v => by
    have := hg (g.symm u) (g.symm v)
    simp only [LinearEquiv.apply_symm_apply] at this
    exact this.symm

lemma map_one_apply (x : ExteriorAlgebra ℂ E) :
    ExteriorAlgebra.map ((((1 : SpG β) : E ≃ₗ[ℂ] E)) : E →ₗ[ℂ] E) x = x := by
  rw [show ((((1 : SpG β) : E ≃ₗ[ℂ] E)) : E →ₗ[ℂ] E) = LinearMap.id from rfl, ExteriorAlgebra.map_id]; rfl

lemma map_mul_apply (g h : SpG β) (x : ExteriorAlgebra ℂ E) :
    ExteriorAlgebra.map (((g * h : SpG β) : E ≃ₗ[ℂ] E) : E →ₗ[ℂ] E) x =
      ExteriorAlgebra.map ((g : E ≃ₗ[ℂ] E) : E →ₗ[ℂ] E) (ExteriorAlgebra.map ((h : E ≃ₗ[ℂ] E) : E →ₗ[ℂ] E) x) := by
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]; rfl

/-- `SpG β` on `P_m`. -/
noncomputable def mapPHom (m : ℕ) : SpG β →* Module.End ℂ (primS e bs β m) where
  toFun g := mapP e bs hβ hd g.1 g.2 m
  map_one' := LinearMap.ext fun x => Subtype.ext (map_one_apply (β := β) (x : ExteriorAlgebra ℂ E))
  map_mul' g h := LinearMap.ext fun x => Subtype.ext (map_mul_apply g h (x : ExteriorAlgebra ℂ E))

/-- `SpG β × SU(2)_Q` on the shell. -/
noncomputable def shellRep {Ωo : ℕ} (hN : N = 2 * Ωo) : SpG β × SU2 →* Module.End ℂ (ExteriorAlgebra ℂ E) where
  toFun gh := (ExteriorAlgebra.map ((gh.1 : E ≃ₗ[ℂ] E) : E →ₗ[ℂ] E)).toLinearMap ∘ₗ qsGrp e bs hβ hn hd hN gh.2
  map_one' := LinearMap.ext fun x => by
    change ExteriorAlgebra.map ((((1 : SpG β) : E ≃ₗ[ℂ] E)) : E →ₗ[ℂ] E) (qsGrp e bs hβ hn hd hN 1 x) = x
    rw [map_one_apply, map_one]; rfl
  map_mul' a b := LinearMap.ext fun x => by
    change ExteriorAlgebra.map (((a.1 * b.1 : SpG β) : E ≃ₗ[ℂ] E) : E →ₗ[ℂ] E) (qsGrp e bs hβ hn hd hN (a.2 * b.2) x) =
      ExteriorAlgebra.map ((a.1 : E ≃ₗ[ℂ] E) : E →ₗ[ℂ] E) (qsGrp e bs hβ hn hd hN a.2
        (ExteriorAlgebra.map ((b.1 : E ≃ₗ[ℂ] E) : E →ₗ[ℂ] E) (qsGrp e bs hβ hn hd hN b.2 x)))
    rw [map_mul_apply, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, qsGrp_comm e bs hβ hn hd b.1.1 b.1.2 hN]

include hβ hn hd in
/-- The shell is finite-dimensional (through `Ψ`). -/
theorem finExt {Ωo : ℕ} (hN : N = 2 * Ωo) : FiniteDimensional ℂ (ExteriorAlgebra ℂ E) :=
  Module.Finite.of_surjective (howeΨ e bs β Ωo) (howeΨ_bijective e bs hβ hn hd hN).2

/-- Spin `d/2` for `SU(2)`, linearly. -/
noncomputable def vObj (d : ℕ) : CorCat.{0} (fun _ : SU2 => false) := ⟨V d, Cor.ofLin (spinL d)⟩

/-- `P_m` for the group of `β`. -/
noncomputable def pObj (m : ℕ) : CorCat.{0} (fun _ : SpG β => false) :=
  ⟨primS e bs β m, Cor.ofLin (mapPHom e bs hβ hd m)⟩

/-- **The shell `⋀E` for `SpG β × SU(2)_Q`.** -/
noncomputable def shellObj {Ωo : ℕ} (hN : N = 2 * Ωo) : CorCat.{0} (fun _ : SpG β × SU2 => false) :=
  { V := ExteriorAlgebra ℂ E, fin := finExt e bs hβ hn hd hN, ρ := Cor.ofLin (shellRep e bs hβ hn hd hN) }

/-- The family `P_m ⊠ V(Ωo - m)`. -/
noncomputable abbrev howeFam (Ωo : ℕ) : Fin (Ωo + 1) → CorCat.{0} (fun _ : SpG β × SU2 => false) :=
  fun m => (CorCat.outerLin (SpG β) SU2).obj (pObj e bs hβ hd m, vObj (Ωo - m))

/-- `Ψ` is an intertwiner from `⊕_m P_m ⊠ V(Ωo - m)` to the shell. -/
theorem howe_comm {Ωo : ℕ} (hN : N = 2 * Ωo) :
    Comm (CorCat.piObj (howeFam e bs hβ hd Ωo)).ρ (shellObj e bs hβ hn hd hN).ρ
      (howeΨe e bs hβ hn hd hN).toLinearMap := by
  rintro ⟨g, h⟩ q
  have hq : ∀ (m : Fin (Ωo + 1)) (t : primS e bs β m ⊗[ℂ] V (Ωo - m)),
      (howeFam e bs hβ hd Ωo m).ρ.op (g, h) t =
        (mapP e bs hβ hd g.1 g.2 m).rTensor _ ((spinL (Ωo - m) h).lTensor _ t) := fun m t => by
    induction t using TensorProduct.inductionOn with
    | tmul p v =>
      exact (CorCat.outerLin_tmul (pObj e bs hβ hd m) (vObj (Ωo - m)) g h p v).trans
        ((congrArg ((mapP e bs hβ hd g.1 g.2 m).rTensor (V (Ωo - m))) (LinearMap.lTensor_tmul _ _ _ _)).trans
          (LinearMap.rTensor_tmul _ _ _ _)).symm
    | add x y hx hy =>
      exact (map_add ((howeFam e bs hβ hd Ωo m).ρ.op (g, h)) x y).trans ((congrArg₂ (· + ·) hx hy).trans
        (map_add ((mapP e bs hβ hd g.1 g.2 m).rTensor (V (Ωo - m)) ∘ₗ
          (spinL (Ωo - m) h).lTensor (primS e bs β m)) x y).symm)
  have hq' : (CorCat.piObj (howeFam e bs hβ hd Ωo)).ρ.op (g, h) q =
      gQ e bs hβ hd g.1 g.2 Ωo (qRep e bs β Ωo h q) := funext fun m => hq m (q m)
  have hm := LinearMap.congr_fun (howeΨ_map e bs hβ hd g.1 g.2 (Ωo := Ωo)) (qRep e bs β Ωo h q)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hm
  exact (congrArg (howeΨ e bs β Ωo) hq').trans (hm.trans
    (congrArg (ExteriorAlgebra.map ((g : E ≃ₗ[ℂ] E) : E →ₗ[ℂ] E)) (qsGrp_Ψ e bs hβ hn hd hN h q).symm))

/-- **Howe duality in the category**: `⋀E ≅ ⨁_m P_m ⊠ V(Ωo - m)` for `SpG β × SU(2)_Q`. -/
noncomputable def howeIso {Ωo : ℕ} (hN : N = 2 * Ωo) : shellObj e bs hβ hn hd hN ≅ ⨁ howeFam e bs hβ hd Ωo :=
  (CorCat.isoOfEquiv (X := CorCat.piObj (howeFam e bs hβ hd Ωo)) (Y := shellObj e bs hβ hn hd hN)
    (howeΨe e bs hβ hn hd hN) (howe_comm e bs hβ hn hd hN)).symm ≪≫
    biproduct.uniqueUpToIso _ (isBilimitOfTotal _ (CorCat.piBicone_total _))

lemma lin_isoΨ {Ωo : ℕ} (hN : N = 2 * Ωo) :
    CorCat.lin (CorCat.isoOfEquiv (X := CorCat.piObj (howeFam e bs hβ hd Ωo)) (Y := shellObj e bs hβ hn hd hN)
      (howeΨe e bs hβ hn hd hN) (howe_comm e bs hβ hn hd hN)).hom = howeΨ e bs β Ωo := rfl

/-! ### The quasi-spin side -/

/-- The shell for `SU(2)_Q` alone. -/
noncomputable def qsObj {Ωo : ℕ} (hN : N = 2 * Ωo) : CorCat.{0} (fun _ : SU2 => false) :=
  (CorCat.pullF (MonoidHom.inr (SpG β) SU2) (fun _ => rfl)).obj (shellObj e bs hβ hn hd hN)

lemma qsObj_op {Ωo : ℕ} (hN : N = 2 * Ωo) (h : SU2) (x : ExteriorAlgebra ℂ E) :
    (qsObj e bs hβ hn hd hN).ρ.op h x = qsGrp e bs hβ hn hd hN h x :=
  map_one_apply (β := β) _

/-- The morphisms `V d ⟶ ⋀E` are the `SU(2)_Q`-maps. -/
noncomputable def homQs {Ωo : ℕ} (hN : N = 2 * Ωo) (d : ℕ) :
    (vObj d ⟶ qsObj e bs hβ hn hd hN) ≃+ qsHom e bs hβ hn hd hN d where
  toFun f := ⟨CorCat.lin f, fun h v => (CorCat.lin_comm f h v).trans (qsObj_op e bs hβ hn hd hN h _)⟩
  invFun φ := CorCat.mk' φ.1 fun h v => (φ.2 h v).trans (qsObj_op e bs hβ hn hd hN h _).symm
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- **The multiplicity space in the category**: `Hom(V(Ωo - m), ⋀E)` over `SU(2)_Q` is `P_m`. -/
noncomputable def multCat {Ωo : ℕ} (hN : N = 2 * Ωo) (m : Fin (Ωo + 1)) :
    (vObj (Ωo - m) ⟶ qsObj e bs hβ hn hd hN) ≃+ primS e bs β m :=
  (homQs e bs hβ hn hd hN (Ωo - m)).trans (multEquivQ e bs hβ hn hd hN m).toAddEquiv

lemma end_comm {Ωo : ℕ} (hN : N = 2 * Ωo) (f : qsObj e bs hβ hn hd hN ⟶ qsObj e bs hβ hn hd hN) (h : SU2)
    (x : ExteriorAlgebra ℂ E) :
    CorCat.lin f (qsGrp e bs hβ hn hd hN h x) = qsGrp e bs hβ hn hd hN h (CorCat.lin f x) :=
  ((congrArg (CorCat.lin f) (qsObj_op e bs hβ hn hd hN h x).symm).trans (CorCat.lin_comm f h x)).trans
    (qsObj_op e bs hβ hn hd hN h _)

lemma conj_comp {Ωo : ℕ} (hN : N = 2 * Ωo) (A : ∀ m : Fin (Ωo + 1), Module.End ℂ (primS e bs β m)) :
    ((howeΨe e bs hβ hn hd hN).toLinearMap ∘ₗ aQ e bs A ∘ₗ (howeΨe e bs hβ hn hd hN).symm.toLinearMap) ∘ₗ
      howeΨ e bs β Ωo = howeΨ e bs β Ωo ∘ₗ aQ e bs A := LinearMap.ext fun q => by
  change howeΨe e bs hβ hn hd hN (aQ e bs A ((howeΨe e bs hβ hn hd hN).symm (howeΨe e bs hβ hn hd hN q))) = _
  rw [LinearEquiv.symm_apply_apply]; rfl

/-- `⊕_m A_m ⊗ 1` on the shell, as an endomorphism over `SU(2)_Q`. -/
noncomputable def aQHom {Ωo : ℕ} (hN : N = 2 * Ωo) (A : ∀ m : Fin (Ωo + 1), Module.End ℂ (primS e bs β m)) :
    qsObj e bs hβ hn hd hN ⟶ qsObj e bs hβ hn hd hN :=
  CorCat.mk' ((howeΨe e bs hβ hn hd hN).toLinearMap ∘ₗ aQ e bs A ∘ₗ (howeΨe e bs hβ hn hd hN).symm.toLinearMap)
    fun h x => (congrArg _ (qsObj_op e bs hβ hn hd hN h x)).trans
      (((qs_commutantG e bs hβ hn hd hN _).mpr ⟨A, conj_comp e bs hβ hn hd hN A⟩ h x).trans
        (qsObj_op e bs hβ hn hd hN h _).symm)

/-- The restrictions to the `P_m` of an endomorphism over `SU(2)_Q`. -/
noncomputable def resP {Ωo : ℕ} (hN : N = 2 * Ωo) (f : qsObj e bs hβ hn hd hN ⟶ qsObj e bs hβ hn hd hN)
    (m : Fin (Ωo + 1)) : Module.End ℂ (primS e bs β m) :=
  (CorCat.lin f).restrict (qs_mem e bs hβ hn hd hN (end_comm e bs hβ hn hd hN f) m)

lemma aQHom_resP {Ωo : ℕ} (hN : N = 2 * Ωo) (f : qsObj e bs hβ hn hd hN ⟶ qsObj e bs hβ hn hd hN) :
    aQHom e bs hβ hn hd hN (resP e bs hβ hn hd hN f) = f := CorCat.hom_ext (LinearMap.ext fun x => by
  have h1 := LinearMap.congr_fun (comm_restrict e bs hβ hn hd hN (end_comm e bs hβ hn hd hN f))
    ((howeΨe e bs hβ hn hd hN).symm x)
  have h2 : howeΨ e bs β Ωo ((howeΨe e bs hβ hn hd hN).symm x) = x := (howeΨe e bs hβ hn hd hN).apply_symm_apply x
  exact ((congrArg (CorCat.lin f) h2.symm).trans h1).symm)

lemma resP_aQHom {Ωo : ℕ} (hN : N = 2 * Ωo) (A : ∀ m : Fin (Ωo + 1), Module.End ℂ (primS e bs β m)) :
    resP e bs hβ hn hd hN (aQHom e bs hβ hn hd hN A) = A := funext fun m => LinearMap.ext fun p => Subtype.ext (by
  have h1 : (howeΨe e bs hβ hn hd hN).symm (p : ExteriorAlgebra ℂ E) = Pi.single m (p ⊗ₜ monoBasis (Ωo - m) 0) :=
    (howeΨe e bs hβ hn hd hN).symm_apply_eq.mpr (psiOf_mono0 e bs m p).symm
  change howeΨ e bs β Ωo (aQ e bs A ((howeΨe e bs hβ hn hd hN).symm (p : ExteriorAlgebra ℂ E))) =
    (A m p : ExteriorAlgebra ℂ E)
  rw [h1, aQ_single, LinearMap.rTensor_tmul]
  exact psiOf_mono0 e bs m (A m p))

/-- **The commutant in the category**: `End(⋀E) ≃+* ∏_m End(P_m)` over `SU(2)_Q`. -/
noncomputable def endQsEquiv {Ωo : ℕ} (hN : N = 2 * Ωo) :
    End (qsObj e bs hβ hn hd hN) ≃+* (∀ m : Fin (Ωo + 1), Module.End ℂ (primS e bs β m)) where
  toFun f := resP e bs hβ hn hd hN f.asHom
  invFun A := .of (aQHom e bs hβ hn hd hN A)
  left_inv f := congrArg End.of (aQHom_resP e bs hβ hn hd hN f.asHom)
  right_inv A := resP_aQHom e bs hβ hn hd hN A
  map_mul' _ _ := funext fun _ => LinearMap.ext fun _ => rfl
  map_add' _ _ := funext fun _ => LinearMap.ext fun _ => rfl

end Howe

end Corep
