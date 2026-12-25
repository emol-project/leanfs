import LeanFS.RedCar

/-!
# Shells `jⁿ` with at most two electrons, every `j` (hexpr's request R35, item 1)

On any Fock space of a shell of spin `e/2` (orbitals `t = j - m`, `e` any natural number), without tables:

* `JPair.one b` : `a⁺_b |0⟩`; `JPair.pr N q` : `(1/√2) ∑ ⟨a b|N q⟩ a⁺_a a⁺_b |0⟩`, the state `|J M⟩`, `N = 2J`, `q = J - M`.
* `pr_even` : it vanishes when `(2e - N)/2` is even; `P2 e` : the other triangles, the terms of two electrons, each once
  (for `j` half-integer: `J = 0, 2, …, 2j - 1`).
* **`pr_orth`** : the states of `P2 e` are orthonormal.
* **`acts_zero`, `acts_one`** : `a⁺` has the reduced elements `1` from the vacuum and `√2` from one electron to every
  term of two, so these terms are complete.
* **`acts_tl_one`, `acts_tl_two`** : `ã` has the reduced elements `tld`: from one electron `tld e 0 e 1`, from the term
  `N` of two electrons `tld e e N √2`.
With `Acts.comp` every coupled product that does not leave these numbers of electrons on the way follows.
-/

open scoped InnerProductSpace ComplexConjugate

namespace JPair

open RacahGeneral

variable {e : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (S : CfpCar.Fock F (Fin (e + 1)))

/-- `a⁺` of the orbital `t`. -/
noncomputable def cr (t : ℕ) : F →ₗ[ℂ] F := if h : t < e + 1 then S.cr ⟨t, h⟩ else 0

/-- `ã_t = (-1)^t a_(e-t)`. -/
noncomputable def tl (t : ℕ) : F →ₗ[ℂ] F := ((-1 : ℂ) ^ t) • S.an ⟨e - t, by omega⟩

lemma cr_fin (a : Fin (e + 1)) : cr S a = S.cr a := by
  rw [cr, dite_eq_left a.2]

/-- One electron. -/
noncomputable def one (b : ℕ) : F := cr S b S.vac

/-- **Two electrons coupled to `J = N/2`**, `M = J - q`. -/
noncomputable def pr (N q : ℕ) : F := ((1 / √2 : ℝ) : ℂ) • ∑ a : Fin (e + 1), ∑ b : Fin (e + 1),
  (cg e e ((e + e - N) / 2) a b q : ℂ) • S.cr a (S.cr b S.vac)

/-- The terms of two electrons. -/
abbrev P2 (e : ℕ) := {N : Fin (e + e + 1) // Tri e e N = true ∧ ((e + e - (N : ℕ)) / 2) % 2 = 1}

variable {S}

/-- `a_v` on two created electrons. -/
lemma an_cr_cr (a b v : Fin (e + 1)) : S.an v (S.cr a (S.cr b S.vac)) =
    (if a = v then S.cr b S.vac else 0) - if b = v then S.cr a S.vac else 0 := by
  have h1 := S.car a v (S.cr b S.vac)
  have h2 := S.car b v S.vac
  rw [S.vac_an, map_zero, add_zero] at h2
  rw [h2] at h1
  rw [eq_sub_of_add_eq h1]
  split_ifs <;> simp

/-- Two created electrons anticommute. -/
lemma cr_anti (a b : Fin (e + 1)) : S.cr a (S.cr b S.vac) = -S.cr b (S.cr a S.vac) := by
  have h0 : ∀ v, S.an v (S.cr a (S.cr b S.vac) + S.cr b (S.cr a S.vac)) = 0 := fun v => by
    rw [map_add, an_cr_cr, an_cr_cr]; abel
  refine eq_neg_of_add_eq_zero_left (inner_self_eq_zero.1 (?_ : ⟪_, _⟫_ℂ = 0))
  have h1 : ∀ u w, ⟪S.cr u w, S.cr a (S.cr b S.vac) + S.cr b (S.cr a S.vac)⟫_ℂ = 0 := fun u w => by
    rw [S.adj, h0, inner_zero_right]
  rw [inner_add_left, h1, h1, add_zero]

lemma pr_even {N : ℕ} (hN : ((e + e - N) / 2) % 2 = 0) (q : ℕ) : pr S N q = 0 := by
  have h : ∑ a : Fin (e + 1), ∑ b : Fin (e + 1), (cg e e ((e + e - N) / 2) a b q : ℂ) • S.cr a (S.cr b S.vac) =
      -∑ a : Fin (e + 1), ∑ b : Fin (e + 1), (cg e e ((e + e - N) / 2) a b q : ℂ) • S.cr a (S.cr b S.vac) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [cg_swap e e _ a b q, (Nat.even_iff.2 hN).neg_one_pow, one_mul, cr_anti, smul_neg]
  have h2 : (2 : ℂ) • (∑ a : Fin (e + 1), ∑ b : Fin (e + 1),
      (cg e e ((e + e - N) / 2) a b q : ℂ) • S.cr a (S.cr b S.vac)) = 0 := by
    rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
  rw [pr, (smul_eq_zero.1 h2).resolve_left two_ne_zero, smul_zero]

lemma sqrt2 : (((1 / √2 : ℝ) : ℂ)) * ((√2 : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, one_div_mul_cancel (by positivity), Complex.ofReal_one]

/-- `a_v` on two electrons. -/
lemma an_pr {N : ℕ} (hN : ((e + e - N) / 2) % 2 = 1) (v : Fin (e + 1)) (q : ℕ) :
    S.an v (pr S N q) = ((√2 : ℝ) : ℂ) • ∑ b : Fin (e + 1), (cg e e ((e + e - N) / 2) v b q : ℂ) • one S b := by
  rw [pr, map_smul]
  simp only [map_sum, map_smul, an_cr_cr, smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero]
  have e2 : ∑ a : Fin (e + 1), ∑ b : Fin (e + 1),
      (if a = v then (cg e e ((e + e - N) / 2) a b q : ℂ) • S.cr b S.vac else 0) =
      ∑ b : Fin (e + 1), (cg e e ((e + e - N) / 2) v b q : ℂ) • one S b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ v]
    simp [one, cr_fin]
  have e3 : ∑ a : Fin (e + 1), ∑ b : Fin (e + 1),
      (if b = v then (cg e e ((e + e - N) / 2) a b q : ℂ) • S.cr a S.vac else 0) =
      -∑ b : Fin (e + 1), (cg e e ((e + e - N) / 2) v b q : ℂ) • one S b := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ v, cg_swap e e _ v a q, (Nat.odd_iff.2 hN).neg_one_pow]
    simp [one, cr_fin]
  rw [e2, e3, smul_neg, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  congr 1
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [← h2]
  linear_combination ((√2 : ℝ) : ℂ) * sqrt2

lemma one_orth (a b : Fin (e + 1)) : ⟪one S a, one S b⟫_ℂ = if a = b then 1 else 0 := by
  have h2 := S.car b a S.vac
  rw [S.vac_an, map_zero, add_zero] at h2
  rw [one, one, cr_fin, cr_fin, S.adj, h2]
  by_cases h : b = a
  · rw [ite_eq_left h, ite_eq_left h.symm, S.vac_norm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), inner_zero_right]

/-- **The states of two electrons are orthonormal.** -/
theorem pr_orth (N N' : P2 e) {q q' : ℕ} (hq : q ≤ N.1) (hq' : q' ≤ N'.1) :
    ⟪pr S N.1 q, pr S N'.1 q'⟫_ℂ = if N = N' ∧ q = q' then 1 else 0 := by
  have o := cg_orth N.2.1 N'.2.1 hq hq'
  have e1 : ⟪pr S N.1 q, pr S N'.1 q'⟫_ℂ = ((∑ a : Fin (e + 1), ∑ b : Fin (e + 1),
      cg e e ((e + e - N.1) / 2) a b q * cg e e ((e + e - N'.1) / 2) a b q' : ℝ) : ℂ) := by
    conv_lhs => rw [pr]
    simp only [inner_smul_left, sum_inner, S.adj, an_pr N'.2.2, inner_smul_right, map_sum, map_smul]
    have e2 : ∀ a b : Fin (e + 1), ⟪S.vac, S.an b (∑ c : Fin (e + 1), (cg e e ((e + e - N'.1) / 2) a c q' : ℂ) • one S c)⟫_ℂ =
        (cg e e ((e + e - N'.1) / 2) a b q' : ℂ) := by
      intro a b
      rw [← S.adj, ← cr_fin, inner_sum, Finset.sum_eq_single b (fun c _ hc => ?_) (by simp)]
      · rw [inner_smul_right]
        have := one_orth (S := S) b b
        rw [ite_eq_left rfl] at this
        change _ * ⟪one S b, one S b⟫_ℂ = _
        rw [this, mul_one]
      · rw [inner_smul_right]
        have := one_orth (S := S) b c
        rw [ite_eq_right (Ne.symm hc)] at this
        change _ * ⟪one S b, one S c⟫_ℂ = _
        rw [this, mul_zero]
    simp only [← map_smul, ← map_sum]
    simp only [e2, Complex.conj_ofReal]
    push_cast
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have := sqrt2
    push_cast at this
    linear_combination (cg e e ((e + e - N.1) / 2) a b q : ℂ) * (cg e e ((e + e - N'.1) / 2) a b q' : ℂ) * this
  rw [e1, o]
  have hi : (N.1 : ℕ) = N'.1 ↔ N = N' := ⟨fun h => Subtype.ext (Fin.ext h), fun h => by rw [h]⟩
  simp only [hi]
  split_ifs <;> simp

/-- `a⁺` on the vacuum. -/
theorem acts_zero : Acts e (cr S) (fun _ : Unit => 0) (fun _ _ => S.vac) (fun _ : Unit => e) (fun _ => one S)
    (fun _ _ => 1) := by
  have h0 : Tri e 0 e = true := tri_iff.2 ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨fun _ _ _ => h0, fun t ht _ m hm => ?_⟩
  have hm0 : m = 0 := by simpa using hm
  subst hm0
  rw [Fintype.sum_unique, Finset.sum_eq_single (⟨t, by omega⟩ : Fin (e + 1)) (fun c _ hc => ?_) (by simp)]
  · rw [we, show (e + 0 - e) / 2 = 0 by omega, cg_scalar_right ht ht]
    simp [one]
  · rw [we, show (e + 0 - e) / 2 = 0 by omega, cg_scalar_right ht (Nat.lt_succ_iff.1 c.2),
      ite_eq_right (fun h => hc (Fin.ext h.symm))]
    simp

/-- **`a⁺` on one electron**: the reduced element is `√2` for every term of two electrons, and there are no others. -/
theorem acts_one : Acts e (cr S) (fun _ : Unit => e) (fun _ => one S) (fun N : P2 e => (N.1 : ℕ)) (fun N => pr S N.1)
    (fun _ _ => √2) := by
  refine ⟨fun N _ _ => N.2.1, fun t ht _ m hm => ?_⟩
  let u : Fin (e + 1) := ⟨t, by omega⟩
  let b : Fin (e + 1) := ⟨m, Nat.lt_succ_iff.2 hm⟩
  change cr S (u : ℕ) (cr S (b : ℕ) S.vac) = _
  rw [cr_fin, cr_fin]
  -- all triangles
  have e1 : S.cr u (S.cr b S.vac) = ∑ N ∈ Finset.range (e + e + 1), if Tri e e N = true then
      ∑ q : Fin (N + 1), ((√2 * cg e e ((e + e - N) / 2) u b q : ℝ) : ℂ) • pr S N q else 0 := by
    have e2 : S.cr u (S.cr b S.vac) = ∑ a' : Fin (e + 1), ∑ b' : Fin (e + 1),
        (((if a' = u ∧ b' = b then 1 else 0 : ℝ)) : ℂ) • S.cr a' (S.cr b' S.vac) := by
      rw [Finset.sum_eq_single u (fun c _ hc => Finset.sum_eq_zero fun d _ => by simp [hc]) (by simp),
        Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
      simp
    rw [e2]
    simp only [← cg_complete u _ b _]
    simp only [Complex.ofReal_sum, Finset.sum_smul]
    rw [Finset.sum_congr rfl fun a' _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun N _ => ?_
    split_ifs with hN
    · simp only [Complex.ofReal_sum, Finset.sum_smul]
      rw [Finset.sum_congr rfl fun a' _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [pr, smul_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [smul_smul]
      congr 1
      have := sqrt2
      push_cast at this ⊢
      linear_combination -(cg e e ((e + e - N) / 2) u b q : ℂ) * (cg e e ((e + e - N) / 2) a' b' q : ℂ) * this
    · simp
  rw [e1, Finset.sum_range fun N => if Tri e e N = true then
      ∑ q : Fin (N + 1), ((√2 * cg e e ((e + e - N) / 2) u b q : ℝ) : ℂ) • pr S N q else 0]
  have e3 := Finset.sum_subtype (F := inferInstance) ((Finset.univ : Finset (Fin (e + e + 1))).filter fun N : Fin (e + e + 1) =>
      Tri e e N = true ∧ ((e + e - (N : ℕ)) / 2) % 2 = 1) (p := fun N : Fin (e + e + 1) => Tri e e N = true ∧ ((e + e - (N : ℕ)) / 2) % 2 = 1)
      (by simp) (fun N : Fin (e + e + 1) => ∑ m' : Fin ((N : ℕ) + 1), (we e e N t m m' √2 : ℂ) • pr S N m')
  refine Eq.trans ?_ e3
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun N _ => ?_
  by_cases hN : Tri e e N = true
  · rw [ite_eq_left hN]
    by_cases ho : ((e + e - (N : ℕ)) / 2) % 2 = 1
    · rw [ite_eq_left ⟨hN, ho⟩]
      exact Finset.sum_congr rfl fun q _ => by rw [we, mul_comm]
    · rw [ite_eq_right fun h => ho h.2]
      exact Finset.sum_eq_zero fun q _ => by rw [pr_even (by omega), smul_zero]
  · rw [ite_eq_right hN, ite_eq_right fun h => hN h.1]

/-- `ã` on one electron. -/
theorem acts_tl_one : Acts e (tl S) (fun _ : Unit => e) (fun _ => one S) (fun _ : Unit => 0) (fun _ _ => S.vac)
    (fun _ _ => tld e 0 e 1) := by
  have h0 : Tri e 0 e = true := tri_iff.2 ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨fun _ _ _ => tri_rot h0, fun t ht _ m hm => ?_⟩
  have hm1 : m < e + 1 := Nat.lt_succ_iff.2 hm
  rw [Fintype.sum_unique]
  have e1 := we_tld (r := 1) (mq := 0) (mp := m) (fun _ => h0) ht (le_refl 0) hm
  rw [we, show (e + 0 - e) / 2 = 0 by omega, cg_scalar_right (Nat.sub_le e t) hm, mul_one] at e1
  have h2 := S.car ⟨m, hm1⟩ ⟨e - t, by omega⟩ S.vac
  rw [S.vac_an, map_zero, add_zero] at h2
  have e2 : tl S t (one S m) = ((-1 : ℂ) ^ t) • S.an ⟨e - t, by omega⟩ (S.cr ⟨m, hm1⟩ S.vac) := by
    rw [tl, one, cr, dite_eq_left hm1]; rfl
  rw [e2, h2]
  change _ = ∑ x : Fin 1, (we e e 0 t m x (tld e 0 e 1) : ℂ) • S.vac
  rw [Fin.sum_univ_one]
  change _ = (we e e 0 t m 0 (tld e 0 e 1) : ℂ) • S.vac
  rw [← e1]
  by_cases h : e - t = m
  · rw [ite_eq_left h, ite_eq_left (Fin.ext h.symm)]; push_cast; simp
  · rw [ite_eq_right h, ite_eq_right fun h' => h (Fin.ext_iff.1 h').symm]; simp

/-- **`ã` on two electrons.** -/
theorem acts_tl_two : Acts e (tl S) (fun N : P2 e => (N.1 : ℕ)) (fun N => pr S N.1) (fun _ : Unit => e) (fun _ => one S)
    (fun _ N => tld e e N.1 √2) := by
  refine ⟨fun _ N _ => tri_rot N.2.1, fun t ht N q hq => ?_⟩
  rw [Fintype.sum_unique]
  have e2 : tl S t (pr S N.1 q) = ((-1 : ℂ) ^ t) • S.an ⟨e - t, by omega⟩ (pr S N.1 q) := rfl
  rw [e2, an_pr N.2.2, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← we_tld (r := √2) (fun _ => N.2.1) ht (Nat.lt_succ_iff.1 b.2) hq, we, smul_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- `ã` on the vacuum. -/
theorem tl_vac (t : ℕ) : tl S t S.vac = 0 := by rw [tl, LinearMap.smul_apply, S.vac_an, smul_zero]

end JPair
