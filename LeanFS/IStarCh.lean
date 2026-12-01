import LeanFS.IStarSub

/-!
# The nine channels of `I*`

* `Ch`, `XI`, `τI` : **the nine channels of `I* × Z₄`**: the spins `0, 1/2, 1, 3/2, 2, 5/2` (`A, E₁′, T₁, G′, H, I′`)
  and `T₂, G, E₂′` (`IStarSub`), of dimensions `1, 2, 3, 4, 5, 6, 3, 4, 2` (squares summing to `120`).
* `distinct` : **irreducible and pairwise inequivalent**: by dimension; `T₁`, `T₂` and `E₁′`, `E₂′` by an eigenvalue of
  `S5` that the other lacks (`ε` on `T₁`, `ε²` on `T₂`; `ε³` on `E₁′`, `ε` on `E₂′`); `G′`, `G` by `T² = -1, +1`.
* `endo_real` : `D = ℝ` for all nine.
-/

open ComplexConjugate MvPolynomial

namespace IStar

open Corep Su2Corep SpinRestrict

lemma eps_ne_pow {a b : ℕ} (ha : a < 5) (hb : b < 5) (h : a ≠ b) : ε ^ a ≠ ε ^ b :=
  fun e => h (eps_prim.pow_inj ha hb e)

/-- An eigenvalue of `S5` on one side and not on the other excludes an equivalence. -/
lemma ineq_eig {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    {ρ : Cor (antiT (G₀ := Istar)) E} {σ : Cor (antiT (G₀ := Istar)) F} (k : ℕ) {v : E} (hv : v ≠ 0)
    (hSv : ρ.op (s5, 1) v = ε ^ k • v) (hno : ∀ w, σ.op (s5, 1) w = ε ^ k • w → w = 0)
    (f : E →ₗ[ℂ] F) (hf : Comm ρ σ f) : ¬ Function.Bijective f := fun hb =>
  hv (hb.1 ((hno _ (by rw [← hf, hSv, map_smul])).trans (map_zero f).symm))

/-- Different values of `T²` exclude an equivalence. -/
lemma ineq_Tsq {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] [Nontrivial E]
    {ρ : Cor (antiT (G₀ := Istar)) E} {σ : Cor (antiT (G₀ := Istar)) F} {s s' : ℂ} (hs : s ≠ s')
    (hρ : ∀ v, ρ.op (1, Multiplicative.ofAdd 1) (ρ.op (1, Multiplicative.ofAdd 1) v) = s • v)
    (hσ : ∀ w, σ.op (1, Multiplicative.ofAdd 1) (σ.op (1, Multiplicative.ofAdd 1) w) = s' • w)
    (f : E →ₗ[ℂ] F) (hf : Comm ρ σ f) : ¬ Function.Bijective f := by
  intro hb
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h := congrArg f (hρ v)
  rw [hf, hf, hσ, map_smul] at h
  have h0 : (s' - s) • f v = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp h0 with h0 | h0
  · exact hs (sub_eq_zero.mp h0).symm
  · exact hv (hb.1 (h0.trans (map_zero f).symm))

lemma Tsq_I (n : ℕ) (v : V n) : (spinH Istar n).op (1, Multiplicative.ofAdd 1)
    ((spinH Istar n).op (1, Multiplicative.ofAdd 1) v) = (-1 : ℂ) ^ n • v := by
  rw [spinH_T, spinH_T]
  exact T_sq n v

lemma Tsq_G (v : pG) : cG.op (1, Multiplicative.ofAdd 1) (cG.op (1, Multiplicative.ofAdd 1) v) = (-1 : ℂ) ^ 6 • v :=
  Subtype.ext (Tsq_I 6 v.1)

/-! ### Eigenvalues of `S5` -/

/-- The `S5`-weights of the monomials of `V n`. -/
def wV (n : ℕ) (q : Fin (n + 1)) : Fin 5 := ⟨(3 * (n - q) + 12 * (q : ℕ)) % 5, Nat.mod_lt _ (by norm_num)⟩

lemma noeig_V (n : ℕ) (hinj : Function.Injective (wV n)) (k : ℕ) (hk : ∀ q, ε ^ (wV n q : ℕ) ≠ ε ^ k) (u : V n)
    (hu : (spinH Istar n).op (s5, 1) u = ε ^ k • u) : u = 0 :=
  noeig_span (mono n) (wV n) hinj (fun q => S5_m1 q _ rfl) (mono_ne n) k hk (mono_span n u) hu

/-- `ε²` is no eigenvalue on `T₁`, `ε` none on `E₁′`. -/
lemma no_V2 : ∀ u : V 2, (spinH Istar 2).op (s5, 1) u = ε ^ 2 • u → u = 0 :=
  noeig_V 2 (by decide) 2 fun q => by fin_cases q <;> exact eps_ne_pow (by decide) (by decide) (by decide)
lemma no_V1 : ∀ u : V 1, (spinH Istar 1).op (s5, 1) u = ε ^ 1 • u → u = 0 :=
  noeig_V 1 (by decide) 1 fun q => by fin_cases q <;> exact eps_ne_pow (by decide) (by decide) (by decide)

/-- `ε` is no eigenvalue on `T₂`, `ε³` none on `E₂′`. -/
lemma no_T2 : ∀ u : pT2, cT2.op (s5, 1) u = ε ^ 1 • u → u = 0 := fun u hu => Subtype.ext
  (noeig_span eT2 wT2 wT2_inj S_T2 eT2_ne 1 (fun i => by
    fin_cases i <;> exact eps_ne_pow (by decide) (by decide) (by decide)) u.2 (congrArg Subtype.val hu))
lemma no_E2 : ∀ u : pE2, cE2.op (s5, 1) u = ε ^ 3 • u → u = 0 := fun u hu => Subtype.ext
  (noeig_span eE2 wE2 wE2_inj S_E2 eE2_ne 3 (fun i => by
    fin_cases i <;> exact eps_ne_pow (by decide) (by decide) (by decide)) u.2 (congrArg Subtype.val hu))

lemma vT2 : (⟨eT2 1, Submodule.subset_span ⟨1, rfl⟩⟩ : pT2) ≠ 0 := fun h => eT2_ne 1 (congrArg Subtype.val h)
lemma vE2 : (⟨eE2 0, Submodule.subset_span ⟨0, rfl⟩⟩ : pE2) ≠ 0 := fun h => eE2_ne 0 (congrArg Subtype.val h)

/-! ### The nine channels -/

/-- **The channels of `I* × Z₄`**: `A, E₁′, T₁, G′, H, I′` from the spins `0, …, 5/2`, and `T₂, G, E₂′`. -/
inductive Ch | a | e1 | t1 | g' | h | i' | t2 | g | e2
  deriving DecidableEq

instance : Fintype Ch := ⟨{.a, .e1, .t1, .g', .h, .i', .t2, .g, .e2}, fun x => by cases x <;> decide⟩

/-- The spaces of the channels. -/
abbrev XI : Ch → Type
  | .a => V 0
  | .e1 => V 1
  | .t1 => V 2
  | .g' => V 3
  | .h => V 4
  | .i' => V 5
  | .t2 => pT2
  | .g => pG
  | .e2 => pE2

noncomputable instance instACG : ∀ x, AddCommGroup (XI x)
  | .a | .e1 | .t1 | .g' | .h | .i' => inferInstance
  | .t2 => inferInstanceAs (AddCommGroup pT2)
  | .g => inferInstanceAs (AddCommGroup pG)
  | .e2 => inferInstanceAs (AddCommGroup pE2)

noncomputable instance instMod : ∀ x, Module ℂ (XI x)
  | .a | .e1 | .t1 | .g' | .h | .i' => inferInstance
  | .t2 => inferInstanceAs (Module ℂ pT2)
  | .g => inferInstanceAs (Module ℂ pG)
  | .e2 => inferInstanceAs (Module ℂ pE2)

instance instFin : ∀ x, FiniteDimensional ℂ (XI x)
  | .a | .e1 | .t1 | .g' | .h | .i' => inferInstance
  | .t2 => inferInstanceAs (FiniteDimensional ℂ pT2)
  | .g => inferInstanceAs (FiniteDimensional ℂ pG)
  | .e2 => inferInstanceAs (FiniteDimensional ℂ pE2)

/-- **The nine channels.** -/
noncomputable def τI : ∀ x, Cor (antiT (G₀ := Istar)) (XI x)
  | .a => cA
  | .e1 => cE1
  | .t1 => cT1
  | .g' => cG'
  | .h => cH
  | .i' => cI'
  | .t2 => cT2
  | .g => cG
  | .e2 => cE2

/-- The dimensions `1, 2, 3, 4, 5, 6, 3, 4, 2`. -/
def dimI : Ch → ℕ
  | .a => 1
  | .e1 | .e2 => 2
  | .t1 | .t2 => 3
  | .g' | .g => 4
  | .h => 5
  | .i' => 6

lemma finrank_XI : ∀ x, Module.finrank ℂ (XI x) = dimI x
  | .a => finrank_V 0
  | .e1 => finrank_V 1
  | .t1 => finrank_V 2
  | .g' => finrank_V 3
  | .h => finrank_V 4
  | .i' => finrank_V 5
  | .t2 => finrank_T2
  | .g => finrank_G
  | .e2 => finrank_E2

theorem irrI : ∀ x, Irreducible (τI x)
  | .a | .e1 | .t1 | .g' | .h => irr_I (by norm_num)
  | .i' => irr_I5
  | .t2 => irr_T2
  | .g => irr_G
  | .e2 => irr_E2

/-- **The nine channels are irreducible and pairwise inequivalent.** -/
theorem distinct : Distinct τI := by
  refine ⟨irrI, fun x y hxy f hf hb => ?_⟩
  have hd := (LinearEquiv.ofBijective f hb).finrank_eq
  rw [finrank_XI, finrank_XI] at hd
  cases x <;> cases y <;> first
    | exact hxy rfl
    | exact absurd hd (by decide)
    | exact ineq_eig 1 (mono_ne 2 0) (S5_m1 0 1 rfl) no_T2 f hf hb
    | exact ineq_eig 2 vT2 (Subtype.ext (S_T2 1)) no_V2 f hf hb
    | exact ineq_eig 3 (mono_ne 1 0) (S5_m1 0 3 rfl) no_E2 f hf hb
    | exact ineq_eig 1 vE2 (Subtype.ext (S_E2 0)) no_V1 f hf hb
    | exact ineq_Tsq (by norm_num) (Tsq_I 3) Tsq_G f hf hb
    | exact ineq_Tsq (by norm_num) Tsq_G (Tsq_I 3) f hf hb

/-- **`D = ℝ` for all nine channels.** -/
theorem endo_real : ∀ (x : Ch) {f : XI x →ₗ[ℂ] XI x}, Comm (τI x) (τI x) f → ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v
  | .a, _, hf | .e1, _, hf | .t1, _, hf | .g', _, hf | .h, _, hf => endo_I (by norm_num) hf
  | .i', _, hf => endo_I5 hf
  | .t2, _, hf => endo_T2 hf
  | .g, _, hf => endo_G hf
  | .e2, _, hf => endo_E2 hf

end IStar
