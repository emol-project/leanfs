import LeanFS.JPair

/-!
# Shells `lⁿ` of LS coupling with at most two electrons, every `l` (hexpr's request R35, item 4)

Two angular momenta: an electron has `e/2` and `f/2` (`e = 2l`, `f = 1` for a shell of LS coupling; the theorems hold for
any two). Orbitals `(t, t') = (l - m, 1/2 - s)`; the terms have doubled angular momenta `(2L, 2S)`.

* `Acts2`, **`Acts2.comp`** : operators given by reduced elements for both angular momenta, and their coupled products:
  the recoupling factor is the product of the one for `L` and the one for `S`.
* `LSPair.one`, `LSPair.pr` : the states of one and two electrons; `pr_even` : `pr` vanishes unless
  `(2e - 2L)/2 + (2f - 2S)/2` is odd (`L + S` even for `f = 1`); `P2` : the other terms, each once.
* **`pr_orth`**, **`acts_zero`**, **`acts_one`**, **`acts_tl_one`**, **`acts_tl_two`**, `tl_vac` : as in `JPair`;
  **`tl_one_val`**, **`tl_two_val`** : the values for `e = 2l`, `f = 1`.
-/

open scoped InnerProductSpace ComplexConjugate

namespace RacahGeneral

/-- The entry of an operator of ranks `k`, `k'` with the reduced element `r`. -/
noncomputable def we2 (k k' Lp Sp Lc Sc t t' m m' n n' : ℕ) (r : ℝ) : ℝ := we k Lp Lc t m n r * we k' Sp Sc t' m' n' 1

/-- The components of a family of terms. -/
abbrev Comp {Q : Type*} (L S : Q → ℕ) := Σ c : Q, Fin (L c + 1) × Fin (S c + 1)

lemma sum_comp {Q M : Type*} [Fintype Q] [AddCommMonoid M] {L S : Q → ℕ} (g : Comp L S → M) :
    ∑ x, g x = ∑ c, ∑ m : Fin (L c + 1), ∑ m' : Fin (S c + 1), g ⟨c, m, m'⟩ := by
  have h := (Fintype.sum_sigma g).trans (Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _)
  convert h

section Acts2

variable {F : Type*} [AddCommGroup F] [Module ℂ F]

/-- The operator `X` of ranks `k`, `k'` takes the family `p` into the family `q`, with the reduced elements `R`. -/
def Acts2 {P Q : Type*} [Fintype Q] (k k' : ℕ) (X : ℕ → ℕ → F →ₗ[ℂ] F) (Lp Sp : P → ℕ) (p : P → ℕ → ℕ → F)
    (Lq Sq : Q → ℕ) (q : Q → ℕ → ℕ → F) (R : Q → P → ℝ) : Prop :=
  (∀ c i, R c i ≠ 0 → Tri k (Lp i) (Lq c) = true ∧ Tri k' (Sp i) (Sq c) = true) ∧
  ∀ t ≤ k, ∀ t' ≤ k', ∀ i, ∀ m ≤ Lp i, ∀ m' ≤ Sp i,
    X t t' (p i m m') = ∑ x : Comp Lq Sq, (we2 k k' (Lp i) (Sp i) (Lq x.1) (Sq x.1) t t' m m' x.2.1 x.2.2 (R x.1 i) : ℂ) •
      q x.1 x.2.1 x.2.2

/-- The coupled product `(X Y)^(π π')`, `X` on the left. -/
noncomputable def cpl2 (kx kx' ky ky' π π' : ℕ) (X Y : ℕ → ℕ → F →ₗ[ℂ] F) (t t' : ℕ) : F →ₗ[ℂ] F :=
  ∑ u : Fin (kx + 1) × Fin (kx' + 1), ∑ w : Fin (ky + 1) × Fin (ky' + 1),
    ((cg kx ky ((kx + ky - π) / 2) u.1 w.1 t * cg kx' ky' ((kx' + ky' - π') / 2) u.2 w.2 t' : ℝ) : ℂ) •
      (X u.1 u.2 ∘ₗ Y w.1 w.2)

/-- The reduced element of a coupled product. -/
noncomputable def redMul2 {Q : Type*} [Fintype Q] (kx kx' ky ky' π π' Lp Sp Lc Sc : ℕ) (Lq Sq : Q → ℕ) (x y : Q → ℝ) : ℝ :=
  if Tri π Lp Lc = true ∧ Tri π' Sp Sc = true then
    ∑ q, x q * y q * (recU kx ky π Lp (Lq q) Lc * recU kx' ky' π' Sp (Sq q) Sc) else 0

/-- **The product formula.** -/
theorem red_prod2 {Q : Type*} [Fintype Q] {kx kx' ky ky' π π' Lp Sp Lc Sc : ℕ} {Lq Sq : Q → ℕ} {x y : Q → ℝ}
    (hx : ∀ q, x q ≠ 0 → Tri kx (Lq q) Lc = true ∧ Tri kx' (Sq q) Sc = true)
    (hy : ∀ q, y q ≠ 0 → Tri ky Lp (Lq q) = true ∧ Tri ky' Sp (Sq q) = true)
    (hπ : Tri kx ky π = true) (hπ' : Tri kx' ky' π' = true) {t t' mp mp' mc mc' : ℕ} (ht : t ≤ π) (ht' : t' ≤ π')
    (hp : mp ≤ Lp) (hp' : mp' ≤ Sp) (hc : mc ≤ Lc) (hc' : mc' ≤ Sc) :
    ∑ u : Fin (kx + 1) × Fin (kx' + 1), ∑ w : Fin (ky + 1) × Fin (ky' + 1),
      (cg kx ky ((kx + ky - π) / 2) u.1 w.1 t * cg kx' ky' ((kx' + ky' - π') / 2) u.2 w.2 t') *
      ∑ z : Comp Lq Sq, we2 ky ky' Lp Sp (Lq z.1) (Sq z.1) w.1 w.2 mp mp' z.2.1 z.2.2 (y z.1) *
        we2 kx kx' (Lq z.1) (Sq z.1) Lc Sc u.1 u.2 z.2.1 z.2.2 mc mc' (x z.1) =
    we2 π π' Lp Sp Lc Sc t t' mp mp' mc mc' (redMul2 kx kx' ky ky' π π' Lp Sp Lc Sc Lq Sq x y) := by
  let A : Q → ℝ := fun q => ∑ a : Fin (kx + 1), ∑ b : Fin (ky + 1), cg kx ky ((kx + ky - π) / 2) a b t *
    ∑ m : Fin (Lq q + 1), cg kx (Lq q) ((kx + Lq q - Lc) / 2) a m mc * cg ky Lp ((ky + Lp - Lq q) / 2) b mp m
  let B : Q → ℝ := fun q => ∑ a : Fin (kx' + 1), ∑ b : Fin (ky' + 1), cg kx' ky' ((kx' + ky' - π') / 2) a b t' *
    ∑ m : Fin (Sq q + 1), cg kx' (Sq q) ((kx' + Sq q - Sc) / 2) a m mc' * cg ky' Sp ((ky' + Sp - Sq q) / 2) b mp' m
  have e0 : ∀ q, x q * y q * (A q * B q) = x q * y q *
      ((if Tri π Lp Lc = true then recU kx ky π Lp (Lq q) Lc * cg π Lp ((π + Lp - Lc) / 2) t mp mc else 0) *
       (if Tri π' Sp Sc = true then recU kx' ky' π' Sp (Sq q) Sc * cg π' Sp ((π' + Sp - Sc) / 2) t' mp' mc' else 0)) := by
    intro q
    by_cases h1 : x q = 0
    · simp [h1]
    by_cases h2 : y q = 0
    · simp [h2]
    rw [← cg_recouple hπ (hy q h2).1 (hx q h1).1 ht hp hc, ← cg_recouple hπ' (hy q h2).2 (hx q h1).2 ht' hp' hc']
  trans ∑ q, x q * y q * (A q * B q)
  · have e1 : ∀ (u : Fin (kx + 1) × Fin (kx' + 1)) (w : Fin (ky + 1) × Fin (ky' + 1)),
        (cg kx ky ((kx + ky - π) / 2) u.1 w.1 t * cg kx' ky' ((kx' + ky' - π') / 2) u.2 w.2 t') *
        ∑ z : Comp Lq Sq, we2 ky ky' Lp Sp (Lq z.1) (Sq z.1) w.1 w.2 mp mp' z.2.1 z.2.2 (y z.1) *
          we2 kx kx' (Lq z.1) (Sq z.1) Lc Sc u.1 u.2 z.2.1 z.2.2 mc mc' (x z.1) =
        ∑ q, x q * y q * ((cg kx ky ((kx + ky - π) / 2) u.1 w.1 t * ∑ m : Fin (Lq q + 1),
            cg kx (Lq q) ((kx + Lq q - Lc) / 2) u.1 m mc * cg ky Lp ((ky + Lp - Lq q) / 2) w.1 mp m) *
          (cg kx' ky' ((kx' + ky' - π') / 2) u.2 w.2 t' * ∑ m : Fin (Sq q + 1),
            cg kx' (Sq q) ((kx' + Sq q - Sc) / 2) u.2 m mc' * cg ky' Sp ((ky' + Sp - Sq q) / 2) w.2 mp' m)) := by
      intro u w
      rw [sum_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have aux : ∀ (z a b : ℝ) (g : Fin (Lq q + 1) → ℝ) (g' : Fin (Sq q + 1) → ℝ),
          z * ((a * ∑ m, g m) * (b * ∑ m', g' m')) = ∑ m, ∑ m', z * ((a * g m) * (b * g' m')) := by
        intro z a b g g'
        rw [mul_mul_mul_comm, Finset.sum_mul_sum]
        simp only [Finset.mul_sum, mul_mul_mul_comm]
      rw [aux, Finset.mul_sum]
      simp only [Finset.mul_sum (s := (Finset.univ : Finset (Fin (Sq q + 1))))]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
      simp only [we2, we]; ring
    simp only [e1]
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [← Finset.mul_sum]
    congr 1
    simp only [A, B, Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => (Finset.sum_mul_sum _ _ _ _).symm
  · rw [Finset.sum_congr rfl fun q _ => e0 q, we2, we, we, redMul2]
    by_cases h1 : Tri π Lp Lc = true
    · by_cases h2 : Tri π' Sp Sc = true
      · simp only [h1, h2, and_self, ite_true]
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by ring
      · simp [h2]
    · simp [h1]

/-- **The product formula for operators.** -/
theorem Acts2.comp {P Q T : Type*} [Fintype Q] [Fintype T] {kx kx' ky ky' π π' : ℕ} {X Y : ℕ → ℕ → F →ₗ[ℂ] F}
    {Lp Sp : P → ℕ} {p : P → ℕ → ℕ → F} {Lq Sq : Q → ℕ} {q : Q → ℕ → ℕ → F} {Ls Ss : T → ℕ} {s : T → ℕ → ℕ → F}
    {Rx : T → Q → ℝ} {Ry : Q → P → ℝ} (hx : Acts2 kx kx' X Lq Sq q Ls Ss s Rx) (hy : Acts2 ky ky' Y Lp Sp p Lq Sq q Ry)
    (hπ : Tri kx ky π = true) (hπ' : Tri kx' ky' π' = true) :
    Acts2 π π' (cpl2 kx kx' ky ky' π π' X Y) Lp Sp p Ls Ss s fun c i =>
      redMul2 kx kx' ky ky' π π' (Lp i) (Sp i) (Ls c) (Ss c) Lq Sq (Rx c) (fun r => Ry r i) := by
  refine ⟨fun c i h => by by_contra h'; exact h (ite_eq_right h'), fun t ht t' ht' i m hm m' hm' => ?_⟩
  have e : ∀ z : Comp Ls Ss, _ := fun z =>
    red_prod2 (x := Rx z.1) (y := fun r => Ry r i) (Lq := Lq) (Sq := Sq) (fun r => hx.1 z.1 r) (fun r => hy.1 r i) hπ hπ'
      ht ht' hm hm' (Nat.lt_succ_iff.1 z.2.1.2) (Nat.lt_succ_iff.1 z.2.2.2)
  simp only [← e, cpl2, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  have e1 : ∀ (u : Fin (kx + 1) × Fin (kx' + 1)) (w : Fin (ky + 1) × Fin (ky' + 1)), X u.1 u.2 (Y w.1 w.2 (p i m m')) =
      ∑ z : Comp Ls Ss, ((∑ r : Comp Lq Sq, we2 ky ky' (Lp i) (Sp i) (Lq r.1) (Sq r.1) w.1 w.2 m m' r.2.1 r.2.2 (Ry r.1 i) *
        we2 kx kx' (Lq r.1) (Sq r.1) (Ls z.1) (Ss z.1) u.1 u.2 r.2.1 r.2.2 z.2.1 z.2.2 (Rx z.1 r.1) : ℝ) : ℂ) •
        s z.1 z.2.1 z.2.2 := by
    intro u w
    rw [hy.2 w.1 (Nat.lt_succ_iff.1 w.1.2) w.2 (Nat.lt_succ_iff.1 w.2.2) i m hm m' hm']
    simp only [map_sum, map_smul]
    have e2 : ∀ r : Comp Lq Sq, X u.1 u.2 (q r.1 r.2.1 r.2.2) = _ := fun r =>
      hx.2 u.1 (Nat.lt_succ_iff.1 u.1.2) u.2 (Nat.lt_succ_iff.1 u.2.2) r.1 r.2.1 (Nat.lt_succ_iff.1 r.2.1.2) r.2.2
        (Nat.lt_succ_iff.1 r.2.2.2)
    simp only [e2, Finset.smul_sum, smul_smul, Complex.ofReal_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [Complex.ofReal_mul]
  simp only [e1, Finset.smul_sum, smul_smul]
  rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Complex.ofReal_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun w _ => by congr 1; push_cast; ring

end Acts2

end RacahGeneral

namespace LSPair

open RacahGeneral

/-! ### Two electrons with any coefficients -/

section Pair

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (S : CfpCar.Fock F ι)

/-- `(1/√2) ∑ c u w a⁺_u a⁺_w |0⟩`. -/
noncomputable def pair (c : ι → ι → ℝ) : F := ((1 / √2 : ℝ) : ℂ) • ∑ u, ∑ w, (c u w : ℂ) • S.cr u (S.cr w S.vac)

variable {S}

omit [Fintype ι] in
lemma an_one (u v : ι) : S.an v (S.cr u S.vac) = if u = v then S.vac else 0 := by
  have h := S.car u v S.vac
  rwa [S.vac_an, map_zero, add_zero] at h

omit [Fintype ι] in
lemma an_cr_cr (a b v : ι) : S.an v (S.cr a (S.cr b S.vac)) =
    (if a = v then S.cr b S.vac else 0) - if b = v then S.cr a S.vac else 0 := by
  have h1 := S.car a v (S.cr b S.vac)
  rw [an_one] at h1
  rw [eq_sub_of_add_eq h1]
  split_ifs <;> simp

omit [Fintype ι] in
lemma cr_anti (a b : ι) : S.cr a (S.cr b S.vac) = -S.cr b (S.cr a S.vac) := by
  have h0 : ∀ v, S.an v (S.cr a (S.cr b S.vac) + S.cr b (S.cr a S.vac)) = 0 := fun v => by
    rw [map_add, an_cr_cr, an_cr_cr]; abel
  refine eq_neg_of_add_eq_zero_left (inner_self_eq_zero.1 (?_ : ⟪_, _⟫_ℂ = 0))
  have h1 : ∀ u w, ⟪S.cr u w, S.cr a (S.cr b S.vac) + S.cr b (S.cr a S.vac)⟫_ℂ = 0 := fun u w => by
    rw [S.adj, h0, inner_zero_right]
  rw [inner_add_left, h1, h1, add_zero]

lemma pair_symm {c : ι → ι → ℝ} (hc : ∀ u w, c u w = c w u) : pair S c = 0 := by
  have h : ∑ u, ∑ w, (c u w : ℂ) • S.cr u (S.cr w S.vac) = -∑ u, ∑ w, (c u w : ℂ) • S.cr u (S.cr w S.vac) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by rw [hc w u, cr_anti w u, smul_neg]
  have h2 : (2 : ℂ) • (∑ u, ∑ w, (c u w : ℂ) • S.cr u (S.cr w S.vac)) = 0 := by
    rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
  rw [pair, (smul_eq_zero.1 h2).resolve_left two_ne_zero, smul_zero]

lemma an_pair {c : ι → ι → ℝ} (hc : ∀ u w, c u w = -c w u) (v : ι) :
    S.an v (pair S c) = ((√2 : ℝ) : ℂ) • ∑ w, (c v w : ℂ) • S.cr w S.vac := by
  rw [pair, map_smul]
  simp only [map_sum, map_smul, an_cr_cr, smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero]
  have e2 : ∑ a, ∑ b, (if a = v then (c a b : ℂ) • S.cr b S.vac else 0) = ∑ b, (c v b : ℂ) • S.cr b S.vac := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_ite_eq' Finset.univ v]; simp
  have e3 : ∑ a, ∑ b, (if b = v then (c a b : ℂ) • S.cr a S.vac else 0) = -∑ b, (c v b : ℂ) • S.cr b S.vac := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_ite_eq' Finset.univ v, hc v a]; simp
  rw [e2, e3, smul_neg, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  congr 1
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [← h2]
  linear_combination ((√2 : ℝ) : ℂ) * JPair.sqrt2

omit [Fintype ι] in
lemma one_orth (a b : ι) : ⟪S.cr a S.vac, S.cr b S.vac⟫_ℂ = if a = b then 1 else 0 := by
  rw [S.adj, an_one]
  by_cases h : b = a
  · rw [ite_eq_left h, ite_eq_left h.symm, S.vac_norm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), inner_zero_right]

lemma pair_inner (c : ι → ι → ℝ) {c' : ι → ι → ℝ} (hc : ∀ u w, c' u w = -c' w u) :
    ⟪pair S c, pair S c'⟫_ℂ = ((∑ u, ∑ w, c u w * c' u w : ℝ) : ℂ) := by
  have e : ∀ u w, ⟪S.cr u (S.cr w S.vac), pair S c'⟫_ℂ = ((√2 : ℝ) : ℂ) * (c' u w : ℂ) := by
    intro u w
    rw [S.adj, an_pair hc, inner_smul_right, inner_sum]
    simp only [inner_smul_right, one_orth]
    simp
  conv_lhs => rw [pair]
  simp only [inner_smul_left, sum_inner, e, Complex.conj_ofReal]
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Complex.ofReal_mul]
  linear_combination (c u w : ℂ) * (c' u w : ℂ) * JPair.sqrt2

lemma pair_complete {Λ : Type*} [Fintype Λ] {c : Λ → ι → ι → ℝ}
    (h : ∀ u w u' w', ∑ x, c x u w * c x u' w' = if u' = u ∧ w' = w then 1 else 0) (u w : ι) :
    S.cr u (S.cr w S.vac) = ∑ x, ((c x u w * √2 : ℝ) : ℂ) • pair S (c x) := by
  have e2 : S.cr u (S.cr w S.vac) = ∑ u', ∑ w', (((if u' = u ∧ w' = w then 1 else 0 : ℝ)) : ℂ) • S.cr u' (S.cr w' S.vac) := by
    rw [Finset.sum_eq_single u (fun c _ hc => Finset.sum_eq_zero fun d _ => by simp [hc]) (by simp),
      Finset.sum_eq_single w (fun c _ hc => by simp [hc]) (by simp)]
    simp
  rw [e2]
  simp only [← h u w, Complex.ofReal_sum, Finset.sum_smul, pair, smul_smul, Finset.smul_sum]
  rw [Finset.sum_congr rfl fun a' _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun w' _ => ?_
  congr 1
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  linear_combination -(c x u w : ℂ) * (c x u' w' : ℂ) * JPair.sqrt2

end Pair

/-! ### The terms -/

/-- The triangles `(e, e, N)`. -/
abbrev Tr (e : ℕ) := {N : Fin (e + e + 1) // Tri e e N = true}

lemma complete_tr {e : ℕ} (a a' b b' : Fin (e + 1)) :
    ∑ x : Σ N : Tr e, Fin ((N.1 : ℕ) + 1), cg e e ((e + e - x.1.1) / 2) a b x.2 * cg e e ((e + e - x.1.1) / 2) a' b' x.2 =
    if a' = a ∧ b' = b then 1 else 0 := by
  rw [← cg_complete a a' b b', Finset.sum_range, Fintype.sum_sigma]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun N : Fin (e + e + 1) => Tri e e N = true) (by simp)
    (fun N : Fin (e + e + 1) => ∑ q : Fin ((N : ℕ) + 1), cg e e ((e + e - N) / 2) a b q * cg e e ((e + e - N) / 2) a' b' q)).symm

variable {e f : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (S : CfpCar.Fock F (Fin (e + 1) × Fin (f + 1)))

/-- `a⁺` of the orbital `(t, t')`. -/
noncomputable def cr (t t' : ℕ) : F →ₗ[ℂ] F := if h : t < e + 1 ∧ t' < f + 1 then S.cr (⟨t, h.1⟩, ⟨t', h.2⟩) else 0

/-- `ã_(t t') = (-1)^(t + t') a_(e-t, f-t')`. -/
noncomputable def tl (t t' : ℕ) : F →ₗ[ℂ] F := ((-1 : ℂ) ^ (t + t')) • S.an (⟨e - t, by omega⟩, ⟨f - t', by omega⟩)

lemma cr_fin (a : Fin (e + 1)) (a' : Fin (f + 1)) : cr S a a' = S.cr (a, a') := by
  rw [cr, dite_eq_left ⟨a.2, a'.2⟩]

/-- One electron. -/
noncomputable def one (b b' : ℕ) : F := cr S b b' S.vac

/-- The coefficients of two electrons coupled to `(N, M)`, component `(q, r)`. -/
noncomputable def co (e f N M q r : ℕ) (u w : Fin (e + 1) × Fin (f + 1)) : ℝ :=
  cg e e ((e + e - N) / 2) u.1 w.1 q * cg f f ((f + f - M) / 2) u.2 w.2 r

/-- **Two electrons coupled to `L = N/2`, `S = M/2`**, `M_L = L - q`, `M_S = S - r`. -/
noncomputable def pr (N M q r : ℕ) : F := pair S (co e f N M q r)

/-- The terms of two electrons. -/
abbrev P2 (e f : ℕ) := {p : Tr e × Tr f // ((e + e - (p.1.1 : ℕ)) / 2 + (f + f - (p.2.1 : ℕ)) / 2) % 2 = 1}

/-- `2L` -/
abbrev P2.tL (p : P2 e f) : ℕ := p.1.1.1
/-- `2S` -/
abbrev P2.tS (p : P2 e f) : ℕ := p.1.2.1

variable {S}

lemma co_swap (N M q r : ℕ) (u w : Fin (e + 1) × Fin (f + 1)) :
    co e f N M q r u w = (-1) ^ ((e + e - N) / 2 + (f + f - M) / 2) * co e f N M q r w u := by
  rw [co, co, cg_swap e e _ w.1 u.1 q, cg_swap f f _ w.2 u.2 r, pow_add]; ring

lemma pr_even {N M : ℕ} (h : ((e + e - N) / 2 + (f + f - M) / 2) % 2 = 0) (q r : ℕ) : pr S N M q r = 0 :=
  pair_symm fun u w => by rw [co_swap, (Nat.even_iff.2 h).neg_one_pow, one_mul]

lemma co_anti {N M : ℕ} (h : ((e + e - N) / 2 + (f + f - M) / 2) % 2 = 1) (q r : ℕ) (u w : Fin (e + 1) × Fin (f + 1)) :
    co e f N M q r u w = -co e f N M q r w u := by
  rw [co_swap, (Nat.odd_iff.2 h).neg_one_pow, neg_one_mul]

/-- **The states of two electrons are orthonormal.** -/
theorem pr_orth (p p' : P2 e f) {q r q' r' : ℕ} (hq : q ≤ p.tL) (hr : r ≤ p.tS) (hq' : q' ≤ p'.tL) (hr' : r' ≤ p'.tS) :
    ⟪pr S p.tL p.tS q r, pr S p'.tL p'.tS q' r'⟫_ℂ = if p = p' ∧ q = q' ∧ r = r' then 1 else 0 := by
  rw [pr, pr, pair_inner _ (co_anti p'.2 q' r')]
  have h : ∑ u : Fin (e + 1) × Fin (f + 1), ∑ w : Fin (e + 1) × Fin (f + 1), co e f p.tL p.tS q r u w * co e f p'.tL p'.tS q' r' u w =
      (∑ a : Fin (e + 1), ∑ b : Fin (e + 1), cg e e ((e + e - p.tL) / 2) a b q * cg e e ((e + e - p'.tL) / 2) a b q') *
      ∑ a : Fin (f + 1), ∑ b : Fin (f + 1), cg f f ((f + f - p.tS) / 2) a b r * cg f f ((f + f - p'.tS) / 2) a b r' := by
    simp only [Fintype.sum_prod_type, co]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b' _ => by ring
  rw [h, cg_orth p.1.1.2 p'.1.1.2 hq hq', cg_orth p.1.2.2 p'.1.2.2 hr hr']
  have hi : p = p' ↔ p.tL = p'.tL ∧ p.tS = p'.tS := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · intro h; exact Subtype.ext (Prod.ext (Subtype.ext (Fin.ext h.1)) (Subtype.ext (Fin.ext h.2)))
  by_cases h1 : p.tL = p'.tL <;> by_cases h2 : p.tS = p'.tS <;> by_cases h3 : q = q' <;> by_cases h4 : r = r' <;>
    simp [hi, h1, h2, h3, h4]

lemma tri0 (e : ℕ) : Tri e 0 e = true := tri_iff.2 ⟨by omega, by omega, by omega, by omega⟩

/-- `a⁺` on the vacuum. -/
theorem acts_zero : Acts2 e f (cr S) (fun _ : Unit => 0) (fun _ => 0) (fun _ _ _ => S.vac) (fun _ : Unit => e) (fun _ => f)
    (fun _ => one S) (fun _ _ => 1) := by
  refine ⟨fun _ _ _ => ⟨tri0 e, tri0 f⟩, fun t ht t' ht' _ m hm m' hm' => ?_⟩
  have hm0 : m = 0 := by simpa using hm
  have hm0' : m' = 0 := by simpa using hm'
  subst hm0 hm0'
  have e1 : ∀ x : Comp (fun _ : Unit => e) (fun _ => f), we2 e f 0 0 e f t t' 0 0 x.2.1 x.2.2 1 =
      if x = ⟨(), ⟨t, Nat.lt_succ_iff.2 ht⟩, ⟨t', Nat.lt_succ_iff.2 ht'⟩⟩ then 1 else 0 := by
    rintro ⟨_, a, a'⟩
    rw [we2, we, we, show (e + 0 - e) / 2 = 0 by omega, show (f + 0 - f) / 2 = 0 by omega,
      cg_scalar_right ht (Nat.lt_succ_iff.1 a.2), cg_scalar_right ht' (Nat.lt_succ_iff.1 a'.2)]
    by_cases h : t = a <;> by_cases h' : t' = a' <;> simp [h, h', Fin.ext_iff, eq_comm]
  rw [Finset.sum_congr rfl fun x _ => by rw [e1 x]]
  simp [one]

/-- **`a⁺` on one electron**: the reduced element is `√2` for every term of two electrons, and there are no others. -/
theorem acts_one : Acts2 e f (cr S) (fun _ : Unit => e) (fun _ => f) (fun _ => one S) (fun p : P2 e f => p.tL) (fun p => p.tS)
    (fun p => pr S p.tL p.tS) (fun _ _ => √2) := by
  refine ⟨fun p _ _ => ⟨p.1.1.2, p.1.2.2⟩, fun t ht t' ht' _ m hm m' hm' => ?_⟩
  let u : Fin (e + 1) × Fin (f + 1) := (⟨t, by omega⟩, ⟨t', by omega⟩)
  let b : Fin (e + 1) × Fin (f + 1) := (⟨m, Nat.lt_succ_iff.2 hm⟩, ⟨m', Nat.lt_succ_iff.2 hm'⟩)
  change cr S (u.1 : ℕ) (u.2 : ℕ) (cr S (b.1 : ℕ) (b.2 : ℕ) S.vac) = _
  rw [cr_fin, cr_fin]
  have e1 := pair_complete (S := S)
    (c := fun x : (Σ N : Tr e, Fin ((N.1 : ℕ) + 1)) × (Σ M : Tr f, Fin ((M.1 : ℕ) + 1)) => co e f x.1.1.1 x.2.1.1 x.1.2 x.2.2)
    (fun u w u' w' => by
      have := congrArg₂ (· * ·) (complete_tr u.1 u'.1 w.1 w'.1) (complete_tr u.2 u'.2 w.2 w'.2)
      simp only [Finset.sum_mul_sum] at this
      rw [Fintype.sum_prod_type]
      refine Eq.trans (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_) (this.trans ?_)
      · simp only [co]; ring
      · by_cases h1 : u'.1 = u.1 <;> by_cases h2 : u'.2 = u.2 <;> by_cases h3 : w'.1 = w.1 <;> by_cases h4 : w'.2 = w.2 <;>
          simp [Prod.ext_iff, h1, h2, h3, h4]) u b
  change S.cr u (S.cr b S.vac) = _
  rw [e1]
  let g : Tr e × Tr f → F := fun p => ∑ q : Fin ((p.1.1 : ℕ) + 1), ∑ r : Fin ((p.2.1 : ℕ) + 1),
    ((co e f p.1.1 p.2.1 q r u b * √2 : ℝ) : ℂ) • pr S p.1.1 p.2.1 q r
  trans ∑ p, g p
  · simp only [Fintype.sum_prod_type, Fintype.sum_sigma, g]
    refine Finset.sum_congr rfl fun N _ => ?_
    rw [Finset.sum_comm]
    rfl
  trans ∑ p : P2 e f, g p.1
  · rw [← Finset.sum_subtype (Finset.univ.filter fun p : Tr e × Tr f =>
      ((e + e - (p.1.1 : ℕ)) / 2 + (f + f - (p.2.1 : ℕ)) / 2) % 2 = 1) (by simp) g, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rfl
    · exact Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => by rw [pr_even (by omega), smul_zero]
  · rw [sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
    congr 2
    simp only [co, we2, we, u, b]
    ring

/-- The reduced element of `ã` from the one of `a⁺`. -/
noncomputable def tld2 (e f Lq Sq Lp Sp : ℕ) (r : ℝ) : ℝ := tld e Lq Lp r * tld f Sq Sp 1

lemma we2_tld {Lq Sq Lp Sp t t' mq mq' mp mp' : ℕ} {r : ℝ} (h : Tri e Lq Lp = true) (h' : Tri f Sq Sp = true) (ht : t ≤ e)
    (ht' : t' ≤ f) (hq : mq ≤ Lq) (hq' : mq' ≤ Sq) (hp : mp ≤ Lp) (hp' : mp' ≤ Sp) :
    (-1) ^ (t + t') * we2 e f Lq Sq Lp Sp (e - t) (f - t') mq mq' mp mp' r =
      we2 e f Lp Sp Lq Sq t t' mp mp' mq mq' (tld2 e f Lq Sq Lp Sp r) := by
  have e1 := we_tld (r := r) (fun _ => h) ht hq hp
  have e2 := we_tld (r := 1) (fun _ => h') ht' hq' hp'
  have e3 : we2 e f Lp Sp Lq Sq t t' mp mp' mq mq' (tld2 e f Lq Sq Lp Sp r) =
      we e Lp Lq t mp mq (tld e Lq Lp r) * we f Sp Sq t' mp' mq' (tld f Sq Sp 1) := by
    simp only [we2, tld2, we]; ring
  rw [e3, ← e1, ← e2, we2, pow_add]; ring

/-- `ã` on one electron. -/
theorem acts_tl_one : Acts2 e f (tl S) (fun _ : Unit => e) (fun _ => f) (fun _ => one S) (fun _ : Unit => 0) (fun _ => 0)
    (fun _ _ _ => S.vac) (fun _ _ => tld2 e f 0 0 e f 1) := by
  refine ⟨fun _ _ _ => ⟨tri_rot (tri0 e), tri_rot (tri0 f)⟩, fun t ht t' ht' _ m hm m' hm' => ?_⟩
  have hm1 : m < e + 1 := Nat.lt_succ_iff.2 hm
  have hm1' : m' < f + 1 := Nat.lt_succ_iff.2 hm'
  have e2 : tl S t t' (one S m m') = ((-1 : ℂ) ^ (t + t')) •
      S.an (⟨e - t, by omega⟩, ⟨f - t', by omega⟩) (S.cr (⟨m, hm1⟩, ⟨m', hm1'⟩) S.vac) := by
    rw [tl, one, cr, dite_eq_left ⟨hm1, hm1'⟩]; rfl
  rw [e2, an_one, sum_comp, Fintype.sum_unique]
  change _ = ∑ x : Fin 1, ∑ y : Fin 1, (we2 e f e f 0 0 t t' m m' x y (tld2 e f 0 0 e f 1) : ℂ) • S.vac
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  change _ = (we2 e f e f 0 0 t t' m m' 0 0 (tld2 e f 0 0 e f 1) : ℂ) • S.vac
  rw [← we2_tld (tri0 e) (tri0 f) ht ht' (le_refl 0) (le_refl 0) hm hm', we2, we, we, show (e + 0 - e) / 2 = 0 by omega,
    show (f + 0 - f) / 2 = 0 by omega, cg_scalar_right (Nat.sub_le e t) hm, cg_scalar_right (Nat.sub_le f t') hm']
  have k : m = e - t ↔ e - t = m := eq_comm
  have k' : m' = f - t' ↔ f - t' = m' := eq_comm
  by_cases h : e - t = m <;> by_cases h' : f - t' = m' <;> simp [h, h', k, k']

/-- **`ã` on two electrons.** -/
theorem acts_tl_two : Acts2 e f (tl S) (fun p : P2 e f => p.tL) (fun p => p.tS) (fun p => pr S p.tL p.tS) (fun _ : Unit => e)
    (fun _ => f) (fun _ => one S) (fun _ p => tld2 e f e f p.tL p.tS √2) := by
  refine ⟨fun _ p _ => ⟨tri_rot p.1.1.2, tri_rot p.1.2.2⟩, fun t ht t' ht' p q hq r hr => ?_⟩
  have e2 : tl S t t' (pr S p.tL p.tS q r) = ((-1 : ℂ) ^ (t + t')) •
    S.an (⟨e - t, by omega⟩, ⟨f - t', by omega⟩) (pr S p.tL p.tS q r) := rfl
  rw [e2, pr, an_pair (co_anti p.2 q r), Finset.smul_sum, Finset.smul_sum, sum_comp, Fintype.sum_unique (ι := Unit), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
  rw [← we2_tld (r := √2) p.1.1.2 p.1.2.2 ht ht' (Nat.lt_succ_iff.1 b1.2) (Nat.lt_succ_iff.1 b2.2) hq hr, smul_smul,
    smul_smul]
  simp only [one, cr_fin]
  congr 1
  simp only [co, we2, we]
  push_cast
  ring

/-- `ã` on the vacuum. -/
theorem tl_vac (t t' : ℕ) : tl S t t' S.vac = 0 := by rw [tl, LinearMap.smul_apply, S.vac_an, smul_zero]

/-! ### The values for `e = 2l`, spin `1/2` -/

/-- `ã` from one electron to the vacuum: `√(2(2l + 1))`. -/
theorem tl_one_val (l : ℕ) : tld2 (2 * l) 1 0 0 (2 * l) 1 1 = √(2 * (2 * (l : ℝ) + 1)) := by
  rw [tld2, tld, tld, show (2 * l + 2 * l - 0) / 2 = 2 * l by omega, (even_two_mul l).neg_one_pow, mul_comm (2 : ℝ),
    Real.sqrt_mul (by positivity)]
  push_cast
  norm_num

/-- `ã` from the term `(S, L)` of two electrons, `L + S` even, to one electron: `-√((2S + 1)(2L + 1)/(2l + 1))`. -/
theorem tl_two_val (l L s : ℕ) (h : (L + s) % 2 = 0) :
    tld2 (2 * l) 1 (2 * l) 1 (2 * L) (2 * s) √2 = -√((2 * (s : ℝ) + 1) * (2 * L + 1) / (2 * l + 1)) := by
  rw [tld2, tld, tld, show (2 * l + 2 * L - 2 * l) / 2 = L by omega, show (1 + 2 * s - 1) / 2 = s by omega,
    (even_two_mul l).neg_one_pow, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  have hs : (-1 : ℝ) ^ L * (-1) ^ s = 1 := by rw [← pow_add, (Nat.even_iff.2 h).neg_one_pow]
  have h2 : √(2 : ℝ) ≠ 0 := by positivity
  have h3 : √(2 * (l : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  rw [show (1 : ℝ) + 1 = 2 by norm_num]
  field_simp
  linear_combination -hs

end LSPair
