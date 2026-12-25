import LeanFS.RedCar
import LeanFS.LSPair

/-!
# Creation operators of LS coupling from reduced elements: no state is needed (hexpr R37)

`RedCar` for two angular momenta. An electron has `(e/2, f/2)` (`e = 2l`, `f = 1`; the theorems hold for any two),
orbitals `(t, t')`, the terms have `(L, S)` (doubled), and `R c p` is the reduced element of `a⁺`:
`⟨c ML MS|a⁺_(t t')|p ML' MS'⟩ = ⟨e t, Lp ML'|Lc ML⟩ ⟨f t', Sp MS'|Sc MS⟩ R c p` (`we2`).

* `cg_inv2` : a matrix in two pairs of projections vanishes when all its coupled components do.
* `anti_red2`, `car_red2`, `num_red2` : the anticommutation relations between fixed terms from their reduced form; the
  exchange sign is `(-1)^((e+e-π)/2 + (f+f-π')/2)`, the right side of `{a⁺, a}` is `(-1)^(e+f) √((e+1)(f+1))` for
  `π = π' = 0` and the same term.
* `RedTab2`, `RedTab2.Red` : terms and reduced elements for every number of electrons, and the relations in reduced form;
  **`RedTab2.cfp`** : they imply `CfpCar.Cfp`, so the states exist in every Fock space.
-/

open Matrix LSPair
open scoped ComplexConjugate

namespace RacahGeneral

/-! ### Two pairs of projections -/

/-- **A matrix in two pairs of projections vanishes when its coupled components do.** -/
theorem cg_inv2 {k l k' l' : ℕ} {M : Fin (k + 1) × Fin (k' + 1) → Fin (l + 1) × Fin (l' + 1) → ℝ}
    (h : ∀ π π', Tri k l π = true → Tri k' l' π' = true → ∀ t ≤ π, ∀ t' ≤ π',
      ∑ u : Fin (k + 1) × Fin (k' + 1), ∑ w : Fin (l + 1) × Fin (l' + 1),
        (cg k l ((k + l - π) / 2) u.1 w.1 t * cg k' l' ((k' + l' - π') / 2) u.2 w.2 t') * M u w = 0) : M = 0 := by
  -- first the coupled components in the second pair vanish, for all `a`, `b`
  have h1 : ∀ π', Tri k' l' π' = true → ∀ t' ≤ π', (fun (a : Fin (k + 1)) (b : Fin (l + 1)) =>
      ∑ a' : Fin (k' + 1), ∑ b' : Fin (l' + 1), cg k' l' ((k' + l' - π') / 2) a' b' t' * M (a, a') (b, b')) = 0 := by
    intro π' hπ' t' ht'
    refine cg_inv fun π hπ t ht => ?_
    have e := h π π' hπ hπ' t ht t' ht'
    rw [← e]
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring
  funext u w
  have h2 : (fun (a' : Fin (k' + 1)) (b' : Fin (l' + 1)) => M (u.1, a') (w.1, b')) = 0 :=
    cg_inv fun π' hπ' t' ht' => congrFun (congrFun (h1 π' hπ' t' ht') u.1) w.1
  exact congrFun (congrFun h2 u.2) w.2

/-- A double sum over pairs that splits. -/
lemma sum4 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (g : A → C → ℝ) (h : B → D → ℝ) :
    ∑ u : A × B, ∑ a : C, ∑ b : D, g u.1 a * h u.2 b = (∑ x, ∑ y, g x y) * ∑ x, ∑ y, h x y := by
  simp only [Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma sum_pp {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (g : A → C → ℝ) (h : B → D → ℝ) :
    ∑ u : A × B, ∑ w : C × D, g u.1 w.1 * h u.2 w.2 = (∑ x, ∑ y, g x y) * ∑ x, ∑ y, h x y := by
  simp only [Fintype.sum_prod_type, Finset.sum_mul_sum]

variable {e f : ℕ} {Q S : Type*} [Fintype Q] [Fintype S]

/-- The sum of a product of two operators given by reduced elements, between fixed components: `x` (from the terms
`q` to `c`) on the left, `y` (from `p` to the terms `q`) on the right. -/
noncomputable def mm2 (e f Lp Sp Lc Sc : ℕ) (Lq Sq : Q → ℕ) (x y : Q → ℝ) (mp mp' mc mc' : ℕ)
    (u w : Fin (e + 1) × Fin (f + 1)) : ℝ :=
  ∑ z : Comp Lq Sq, we2 e f (Lq z.1) (Sq z.1) Lc Sc u.1 u.2 z.2.1 z.2.2 mc mc' (x z.1) *
    we2 e f Lp Sp (Lq z.1) (Sq z.1) w.1 w.2 mp mp' z.2.1 z.2.2 (y z.1)

/-- The product formula for `mm2`. -/
lemma mm2_red {Lp Sp Lc Sc : ℕ} {Lq Sq : Q → ℕ} {x y : Q → ℝ}
    (hx : ∀ q, x q ≠ 0 → Tri e (Lq q) Lc = true ∧ Tri f (Sq q) Sc = true)
    (hy : ∀ q, y q ≠ 0 → Tri e Lp (Lq q) = true ∧ Tri f Sp (Sq q) = true)
    {π π' : ℕ} (hπ : Tri e e π = true) (hπ' : Tri f f π' = true) {t t' mp mp' mc mc' : ℕ} (ht : t ≤ π) (ht' : t' ≤ π')
    (hp : mp ≤ Lp) (hp' : mp' ≤ Sp) (hc : mc ≤ Lc) (hc' : mc' ≤ Sc) :
    ∑ u : Fin (e + 1) × Fin (f + 1), ∑ w : Fin (e + 1) × Fin (f + 1),
      (cg e e ((e + e - π) / 2) u.1 w.1 t * cg f f ((f + f - π') / 2) u.2 w.2 t') *
        mm2 e f Lp Sp Lc Sc Lq Sq x y mp mp' mc mc' u w =
    we2 π π' Lp Sp Lc Sc t t' mp mp' mc mc' (redMul2 e f e f π π' Lp Sp Lc Sc Lq Sq x y) := by
  rw [← red_prod2 hx hy hπ hπ' ht ht' hp hp' hc hc']
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  rw [mm2]
  congr 1
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

/-- The exchange of the two operators in a coupled component. -/
lemma swap_comp (π π' : ℕ) {t t' : ℕ} (M : Fin (e + 1) × Fin (f + 1) → Fin (e + 1) × Fin (f + 1) → ℝ) :
    ∑ u : Fin (e + 1) × Fin (f + 1), ∑ w : Fin (e + 1) × Fin (f + 1),
      (cg e e ((e + e - π) / 2) u.1 w.1 t * cg f f ((f + f - π') / 2) u.2 w.2 t') * M w u =
    (-1) ^ ((e + e - π) / 2 + (f + f - π') / 2) * ∑ u : Fin (e + 1) × Fin (f + 1), ∑ w : Fin (e + 1) × Fin (f + 1),
      (cg e e ((e + e - π) / 2) u.1 w.1 t * cg f f ((f + f - π') / 2) u.2 w.2 t') * M u w := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [cg_swap e e _ w.1 u.1 t, cg_swap f f _ w.2 u.2 t', pow_add]
  ring

/-- **`{a⁺, a⁺} = 0`** from its reduced form. -/
theorem anti_red2 {Lp Sp Lc Sc : ℕ} {Lq Sq : Q → ℕ} {x y : Q → ℝ}
    (hx : ∀ q, x q ≠ 0 → Tri e (Lq q) Lc = true ∧ Tri f (Sq q) Sc = true)
    (hy : ∀ q, y q ≠ 0 → Tri e Lp (Lq q) = true ∧ Tri f Sp (Sq q) = true)
    (h : ∀ π π', Tri e e π = true → Tri f f π' = true → ((e + e - π) / 2 + (f + f - π') / 2) % 2 = 0 →
      redMul2 e f e f π π' Lp Sp Lc Sc Lq Sq x y = 0)
    {mp mp' mc mc' : ℕ} (hp : mp ≤ Lp) (hp' : mp' ≤ Sp) (hc : mc ≤ Lc) (hc' : mc' ≤ Sc) (u v : Fin (e + 1) × Fin (f + 1)) :
    mm2 e f Lp Sp Lc Sc Lq Sq x y mp mp' mc mc' u v + mm2 e f Lp Sp Lc Sc Lq Sq x y mp mp' mc mc' v u = 0 := by
  have key : (fun u v => mm2 e f Lp Sp Lc Sc Lq Sq x y mp mp' mc mc' u v + mm2 e f Lp Sp Lc Sc Lq Sq x y mp mp' mc mc' v u) = 0 := by
    refine cg_inv2 fun π π' hπ hπ' t ht t' ht' => ?_
    have e1 := mm2_red (x := x) (y := y) (Lq := Lq) (Sq := Sq) hx hy hπ hπ' ht ht' hp hp' hc hc'
    simp only [mul_add, Finset.sum_add_distrib]
    rw [swap_comp π π' (fun u w => mm2 e f Lp Sp Lc Sc Lq Sq x y mp mp' mc mc' u w)]
    change (∑ u : Fin (e + 1) × Fin (f + 1), ∑ w : Fin (e + 1) × Fin (f + 1), _) + _ * (∑ u : Fin (e + 1) × Fin (f + 1),
      ∑ w : Fin (e + 1) × Fin (f + 1), _) = _
    rw [e1]
    by_cases hev : ((e + e - π) / 2 + (f + f - π') / 2) % 2 = 0
    · rw [h π π' hπ hπ' hev]; simp [we2, we]
    · rw [(Nat.odd_iff.2 (by omega)).neg_one_pow]; ring
  exact congrFun (congrFun key u) v

lemma tld2_ne {Lq Sq Lp Sp : ℕ} {r : ℝ} (h : tld2 e f Lq Sq Lp Sp r ≠ 0) : r ≠ 0 := fun h' => h (by simp [tld2, tld, h'])

/-- The entries of `ã`, for any reduced element. -/
lemma we2_tld' {Lq Sq Lp Sp t t' mq mq' mp mp' : ℕ} {r : ℝ} (h : r ≠ 0 → Tri e Lq Lp = true ∧ Tri f Sq Sp = true)
    (ht : t ≤ e) (ht' : t' ≤ f) (hq : mq ≤ Lq) (hq' : mq' ≤ Sq) (hp : mp ≤ Lp) (hp' : mp' ≤ Sp) :
    (-1) ^ (t + t') * we2 e f Lq Sq Lp Sp (e - t) (f - t') mq mq' mp mp' r =
      we2 e f Lp Sp Lq Sq t t' mp mp' mq mq' (tld2 e f Lq Sq Lp Sp r) := by
  by_cases hr : r = 0
  · simp [hr, we2, we, tld2, tld]
  exact we2_tld (h hr).1 (h hr).2 ht ht' hq hq' hp hp'

/-- **`a⁺_u a_v + a_v a⁺_u = δ_uv`** from its reduced form. `Q` : the terms below, `S` : the terms above; `x q`, `x' q`
the elements from `q` to the two terms `c`, `p`; `y s`, `y' s` those from `c`, `p` to `s`. -/
theorem car_red2 {Lp Sp Lc Sc : ℕ} {Lq Sq : Q → ℕ} {Ls Ss : S → ℕ} {x x' : Q → ℝ} {y y' : S → ℝ} {same : Prop}
    [Decidable same] (hsame : same → Lp = Lc ∧ Sp = Sc)
    (hx : ∀ q, x q ≠ 0 → Tri e (Lq q) Lc = true ∧ Tri f (Sq q) Sc = true)
    (hx' : ∀ q, x' q ≠ 0 → Tri e (Lq q) Lp = true ∧ Tri f (Sq q) Sp = true)
    (hy : ∀ s, y s ≠ 0 → Tri e Lc (Ls s) = true ∧ Tri f Sc (Ss s) = true)
    (hy' : ∀ s, y' s ≠ 0 → Tri e Lp (Ls s) = true ∧ Tri f Sp (Ss s) = true)
    (h : ∀ π π', Tri e e π = true → Tri f f π' = true →
      redMul2 e f e f π π' Lp Sp Lc Sc Lq Sq x (fun q => tld2 e f (Lq q) (Sq q) Lp Sp (x' q)) +
      (-1) ^ ((e + e - π) / 2 + (f + f - π') / 2) *
        redMul2 e f e f π π' Lp Sp Lc Sc Ls Ss (fun s => tld2 e f Lc Sc (Ls s) (Ss s) (y s)) y' =
      if π = 0 ∧ π' = 0 ∧ same then (-1) ^ (e + f) * (√((e : ℝ) + 1) * √((f : ℝ) + 1)) else 0)
    {mp mp' mc mc' : ℕ} (hp : mp ≤ Lp) (hp' : mp' ≤ Sp) (hc : mc ≤ Lc) (hc' : mc' ≤ Sc) (u v : Fin (e + 1) × Fin (f + 1)) :
    (∑ z : Comp Lq Sq, we2 e f (Lq z.1) (Sq z.1) Lc Sc u.1 u.2 z.2.1 z.2.2 mc mc' (x z.1) *
        we2 e f (Lq z.1) (Sq z.1) Lp Sp v.1 v.2 z.2.1 z.2.2 mp mp' (x' z.1)) +
      ∑ z : Comp Ls Ss, we2 e f Lc Sc (Ls z.1) (Ss z.1) v.1 v.2 mc mc' z.2.1 z.2.2 (y z.1) *
        we2 e f Lp Sp (Ls z.1) (Ss z.1) u.1 u.2 mp mp' z.2.1 z.2.2 (y' z.1) =
    if u = v ∧ same ∧ mp = mc ∧ mp' = mc' then 1 else 0 := by
  let rv : Fin (e + 1) × Fin (f + 1) → Fin (e + 1) × Fin (f + 1) := fun b => (⟨e - b.1, by omega⟩, ⟨f - b.2, by omega⟩)
  let M : Fin (e + 1) × Fin (f + 1) → Fin (e + 1) × Fin (f + 1) → ℝ := fun a b =>
    mm2 e f Lp Sp Lc Sc Lq Sq x (fun q => tld2 e f (Lq q) (Sq q) Lp Sp (x' q)) mp mp' mc mc' a b
  let N : Fin (e + 1) × Fin (f + 1) → Fin (e + 1) × Fin (f + 1) → ℝ := fun a b =>
    mm2 e f Lp Sp Lc Sc Ls Ss (fun s => tld2 e f Lc Sc (Ls s) (Ss s) (y s)) y' mp mp' mc mc' b a
  let D : ℝ := if same ∧ mp = mc ∧ mp' = mc' then 1 else 0
  have key : (fun a b => M a b + N a b - (-1) ^ (e + f) * (√((e : ℝ) + 1) * √((f : ℝ) + 1)) * D *
      (cg e e e a.1 b.1 0 * cg f f f a.2 b.2 0)) = 0 := by
    refine cg_inv2 fun π π' hπ hπ' t ht t' ht' => ?_
    have e1 := mm2_red (x := x) (y := fun q => tld2 e f (Lq q) (Sq q) Lp Sp (x' q)) (Lq := Lq) (Sq := Sq) hx
      (fun q hq => ⟨tri_rot (hx' q (tld2_ne hq)).1, tri_rot (hx' q (tld2_ne hq)).2⟩) hπ hπ' ht ht' hp hp' hc hc'
    have e2 := mm2_red (x := fun s => tld2 e f Lc Sc (Ls s) (Ss s) (y s)) (y := y') (Lq := Ls) (Sq := Ss)
      (fun s hs => ⟨tri_rot (hy s (tld2_ne hs)).1, tri_rot (hy s (tld2_ne hs)).2⟩) hy' hπ hπ' ht ht' hp hp' hc hc'
    have e3 : ∑ a : Fin (e + 1) × Fin (f + 1), ∑ b : Fin (e + 1) × Fin (f + 1),
        (cg e e ((e + e - π) / 2) a.1 b.1 t * cg f f ((f + f - π') / 2) a.2 b.2 t') * N a b =
        (-1) ^ ((e + e - π) / 2 + (f + f - π') / 2) * we2 π π' Lp Sp Lc Sc t t' mp mp' mc mc'
          (redMul2 e f e f π π' Lp Sp Lc Sc Ls Ss (fun s => tld2 e f Lc Sc (Ls s) (Ss s) (y s)) y') := by
      rw [← e2]
      exact swap_comp π π' _
    have h0 : Tri e e 0 = true := tri_iff.2 ⟨by omega, by omega, by omega, by omega⟩
    have h0' : Tri f f 0 = true := tri_iff.2 ⟨by omega, by omega, by omega, by omega⟩
    have e4 : ∑ a : Fin (e + 1) × Fin (f + 1), ∑ b : Fin (e + 1) × Fin (f + 1),
        (cg e e ((e + e - π) / 2) a.1 b.1 t * cg f f ((f + f - π') / 2) a.2 b.2 t') *
          ((-1) ^ (e + f) * (√((e : ℝ) + 1) * √((f : ℝ) + 1)) * D * (cg e e e a.1 b.1 0 * cg f f f a.2 b.2 0)) =
        (-1) ^ (e + f) * (√((e : ℝ) + 1) * √((f : ℝ) + 1)) * D *
          ((if π = 0 ∧ t = 0 then 1 else 0) * if π' = 0 ∧ t' = 0 then 1 else 0) := by
      have o := cg_orth hπ h0 ht (le_refl 0)
      have o' := cg_orth hπ' h0' ht' (le_refl 0)
      rw [show (e + e - 0) / 2 = e by omega] at o
      rw [show (f + f - 0) / 2 = f by omega] at o'
      have s := sum_pp (fun (a b : Fin (e + 1)) => cg e e ((e + e - π) / 2) a b t * cg e e e a b 0)
        (fun (a b : Fin (f + 1)) => cg f f ((f + f - π') / 2) a b t' * cg f f f a b 0)
      beta_reduce at s
      rw [o, o'] at s
      rw [← s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [e3, e4]
    change (∑ a : Fin (e + 1) × Fin (f + 1), ∑ b : Fin (e + 1) × Fin (f + 1), _) + _ - _ = _
    rw [e1]
    have hh := h π π' hπ hπ'
    have e5 : we2 π π' Lp Sp Lc Sc t t' mp mp' mc mc'
        (redMul2 e f e f π π' Lp Sp Lc Sc Lq Sq x fun q => tld2 e f (Lq q) (Sq q) Lp Sp (x' q)) +
        (-1) ^ ((e + e - π) / 2 + (f + f - π') / 2) * we2 π π' Lp Sp Lc Sc t t' mp mp' mc mc'
          (redMul2 e f e f π π' Lp Sp Lc Sc Ls Ss (fun s => tld2 e f Lc Sc (Ls s) (Ss s) (y s)) y') =
        cg π Lp ((π + Lp - Lc) / 2) t mp mc * cg π' Sp ((π' + Sp - Sc) / 2) t' mp' mc' *
          if π = 0 ∧ π' = 0 ∧ same then (-1) ^ (e + f) * (√((e : ℝ) + 1) * √((f : ℝ) + 1)) else 0 := by
      rw [← hh]; simp only [we2, we]; ring
    rw [e5]
    by_cases hz : π = 0 ∧ π' = 0
    · obtain ⟨rfl, rfl⟩ := hz
      have ht0 : t = 0 := by omega
      have ht0' : t' = 0 := by omega
      subst ht0 ht0'
      by_cases hs : same
      · obtain ⟨hL, hS⟩ := hsame hs
        subst hL hS
        rw [show (0 + Lp - Lp) / 2 = 0 by omega, show (0 + Sp - Sp) / 2 = 0 by omega, cg_scalar_left hp hc,
          cg_scalar_left hp' hc']
        by_cases h1 : mp = mc <;> by_cases h2 : mp' = mc' <;> simp [D, hs, h1, h2]
      · simp [D, hs]
    · by_cases h1 : π = 0
      · have h2 : π' ≠ 0 := fun h2 => hz ⟨h1, h2⟩
        simp [h2]
      · simp [h1]
  have k2 := congrFun (congrFun key u) (rv v)
  simp only [Pi.zero_apply] at k2
  have hv1 : (v.1 : ℕ) ≤ e := Nat.lt_succ_iff.1 v.1.2
  have hv2 : (v.2 : ℕ) ≤ f := Nat.lt_succ_iff.1 v.2.2
  have m1 : M u (rv v) = (-1) ^ ((e - (v.1 : ℕ)) + (f - (v.2 : ℕ))) *
      ∑ z : Comp Lq Sq, we2 e f (Lq z.1) (Sq z.1) Lc Sc u.1 u.2 z.2.1 z.2.2 mc mc' (x z.1) *
        we2 e f (Lq z.1) (Sq z.1) Lp Sp v.1 v.2 z.2.1 z.2.2 mp mp' (x' z.1) := by
    simp only [M, mm2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    change _ * we2 e f Lp Sp (Lq z.1) (Sq z.1) (e - v.1) (f - v.2) mp mp' z.2.1 z.2.2 _ = _
    rw [← we2_tld' (hx' z.1) (Nat.sub_le e v.1) (Nat.sub_le f v.2) (Nat.lt_succ_iff.1 z.2.1.2)
      (Nat.lt_succ_iff.1 z.2.2.2) hp hp', Nat.sub_sub_self hv1, Nat.sub_sub_self hv2]
    ring
  have m2 : N u (rv v) = (-1) ^ ((e - (v.1 : ℕ)) + (f - (v.2 : ℕ))) *
      ∑ z : Comp Ls Ss, we2 e f Lc Sc (Ls z.1) (Ss z.1) v.1 v.2 mc mc' z.2.1 z.2.2 (y z.1) *
        we2 e f Lp Sp (Ls z.1) (Ss z.1) u.1 u.2 mp mp' z.2.1 z.2.2 (y' z.1) := by
    simp only [N, mm2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    change we2 e f (Ls z.1) (Ss z.1) Lc Sc (e - v.1) (f - v.2) z.2.1 z.2.2 mc mc' _ * _ = _
    rw [← we2_tld' (hy z.1) (Nat.sub_le e v.1) (Nat.sub_le f v.2) hc hc' (Nat.lt_succ_iff.1 z.2.1.2)
      (Nat.lt_succ_iff.1 z.2.2.2), Nat.sub_sub_self hv1, Nat.sub_sub_self hv2]
    ring
  have hc1 := cg_zero (n := e) (a := u.1) (b := e - v.1) (Nat.lt_succ_iff.1 u.1.2) (Nat.sub_le e v.1)
  have hc2 := cg_zero (n := f) (a := u.2) (b := f - v.2) (Nat.lt_succ_iff.1 u.2.2) (Nat.sub_le f v.2)
  have m3 : (-1) ^ (e + f) * (√((e : ℝ) + 1) * √((f : ℝ) + 1)) * D * (cg e e e u.1 (rv v).1 0 * cg f f f u.2 (rv v).2 0) =
      (-1) ^ ((e - (v.1 : ℕ)) + (f - (v.2 : ℕ))) * if u = v then D else 0 := by
    change _ * (cg e e e u.1 (e - v.1 : ℕ) 0 * cg f f f u.2 (f - v.2 : ℕ) 0) = _
    trans (-1) ^ (e + f) * D * ((cg e e e u.1 (e - v.1 : ℕ) 0 * √((e : ℝ) + 1)) *
      (cg f f f u.2 (f - v.2 : ℕ) 0 * √((f : ℝ) + 1)))
    · ring
    rw [hc1, hc2]
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left rfl]
      have : (-1 : ℝ) ^ (e + f) * ((-1) ^ (u.1 : ℕ) * (-1) ^ (u.2 : ℕ)) = (-1) ^ ((e - (u.1 : ℕ)) + (f - (u.2 : ℕ))) := by
        rw [← pow_add, ← pow_add]; exact neg_one_pow_congr (by omega)
      rw [← this]; ring
    · rw [ite_eq_right huv]
      by_cases h1 : (u.1 : ℕ) + (e - v.1) = e
      · have h2 : ¬ (u.2 : ℕ) + (f - v.2) = f := fun h2 => huv (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        rw [ite_eq_right h2]; ring
      · rw [ite_eq_right h1]; ring
  rw [m1, m2, m3, ← mul_add, ← mul_sub] at k2
  have k3 := (mul_eq_zero.1 k2).resolve_left (by positivity)
  rw [sub_eq_zero] at k3
  rw [k3]
  simp only [D]
  split_ifs <;> simp_all

/-- `∑ a⁺_u a_u` from its reduced form. -/
theorem num_red2 {Lc Sc Lc' Sc' : ℕ} {Lq Sq : Q → ℕ} {x x' : Q → ℝ} {same : Prop} [Decidable same]
    (hsame : same → Lc = Lc' ∧ Sc = Sc') {n : ℝ}
    (hx : ∀ q, x q ≠ 0 → Tri e (Lq q) Lc = true ∧ Tri f (Sq q) Sc = true)
    (hx' : ∀ q, x' q ≠ 0 → Tri e (Lq q) Lc' = true ∧ Tri f (Sq q) Sc' = true)
    (h : Lc = Lc' → Sc = Sc' → ∑ q, x q * x' q = if same then n else 0) {m m' k k' : ℕ} (hm : m ≤ Lc) (hm' : m' ≤ Lc')
    (hk : k ≤ Sc) (hk' : k' ≤ Sc') :
    ∑ u : Fin (e + 1) × Fin (f + 1), ∑ z : Comp Lq Sq,
      we2 e f (Lq z.1) (Sq z.1) Lc Sc u.1 u.2 z.2.1 z.2.2 m k (x z.1) *
        we2 e f (Lq z.1) (Sq z.1) Lc' Sc' u.1 u.2 z.2.1 z.2.2 m' k' (x' z.1) =
      if same ∧ m = m' ∧ k = k' then n else 0 := by
  have e1 : ∀ q, ∑ u : Fin (e + 1) × Fin (f + 1), ∑ a : Fin (Lq q + 1), ∑ b : Fin (Sq q + 1),
      we2 e f (Lq q) (Sq q) Lc Sc u.1 u.2 a b m k (x q) * we2 e f (Lq q) (Sq q) Lc' Sc' u.1 u.2 a b m' k' (x' q) =
      x q * x' q * ((if Lc = Lc' ∧ m = m' then 1 else 0) * if Sc = Sc' ∧ k = k' then 1 else 0) := by
    intro q
    by_cases h1 : x q = 0
    · simp [h1, we2, we]
    by_cases h2 : x' q = 0
    · simp [h2, we2, we]
    have s := sum4 (fun (a : Fin (e + 1)) (b : Fin (Lq q + 1)) =>
        cg e (Lq q) ((e + Lq q - Lc) / 2) a b m * cg e (Lq q) ((e + Lq q - Lc') / 2) a b m')
      (fun (a : Fin (f + 1)) (b : Fin (Sq q + 1)) =>
        cg f (Sq q) ((f + Sq q - Sc) / 2) a b k * cg f (Sq q) ((f + Sq q - Sc') / 2) a b k')
    beta_reduce at s
    rw [cg_orth (hx q h1).1 (hx' q h2).1 hm hm', cg_orth (hx q h1).2 (hx' q h2).2 hk hk'] at s
    rw [← s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [we2, we]; ring
  simp only [sum_comp (L := Lq) (S := Sq)]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun q _ => e1 q, ← Finset.sum_mul]
  by_cases hL : Lc = Lc' ∧ Sc = Sc'
  · rw [h hL.1 hL.2]
    obtain ⟨rfl, rfl⟩ := hL
    by_cases hs : same <;> by_cases h1 : m = m' <;> by_cases h2 : k = k' <;> simp [hs, h1, h2]
  · have hs : ¬ same := fun h => hL (hsame h)
    by_cases h1 : Lc = Lc'
    · have h2 : Sc ≠ Sc' := fun h2 => hL ⟨h1, h2⟩
      simp [hs, h2]
    · simp [hs, h1]

end RacahGeneral

/-! ### The table -/

namespace LSRed

open RacahGeneral

/-- Terms and reduced elements of `a⁺` in LS coupling, for every number of electrons. -/
structure RedTab2 where
  /-- twice the orbital angular momentum of an electron -/
  e : ℕ
  /-- twice its spin -/
  f : ℕ
  /-- the terms -/
  ι : ℕ → Type
  [fin : ∀ n, Fintype (ι n)]
  [dec : ∀ n, DecidableEq (ι n)]
  /-- twice the orbital angular momentum of a term -/
  L : ∀ n, ι n → ℕ
  /-- twice its spin -/
  S : ∀ n, ι n → ℕ
  /-- the reduced elements -/
  R : ∀ n, ι (n + 1) → ι n → ℝ

namespace RedTab2

attribute [instance] RedTab2.fin RedTab2.dec

variable (T : RedTab2)

/-- The states: a term and `L - M_L`, `S - M_S`. -/
abbrev κ (n : ℕ) := Comp (T.L n) (T.S n)

/-- The orbitals. -/
abbrev Orb := Fin (T.e + 1) × Fin (T.f + 1)

/-- **The matrices of creation**, by the Wigner–Eckart theorem. -/
noncomputable def A (n : ℕ) (u : T.Orb) : Matrix (T.κ (n + 1)) (T.κ n) ℂ := fun c p =>
  (we2 T.e T.f (T.L n p.1) (T.S n p.1) (T.L (n + 1) c.1) (T.S (n + 1) c.1) u.1 u.2 p.2.1 p.2.2 c.2.1 c.2.2
    (T.R n c.1 p.1) : ℂ)

/-- **The relations of `a⁺`, `a` in reduced form**: sums over terms. -/
structure Red : Prop where
  tri : ∀ n c p, T.R n c p ≠ 0 → Tri T.e (T.L n p) (T.L (n + 1) c) = true ∧ Tri T.f (T.S n p) (T.S (n + 1) c) = true
  anti : ∀ n c p π π', Tri T.e T.e π = true → Tri T.f T.f π' = true →
    ((T.e + T.e - π) / 2 + (T.f + T.f - π') / 2) % 2 = 0 →
    redMul2 T.e T.f T.e T.f π π' (T.L n p) (T.S n p) (T.L (n + 2) c) (T.S (n + 2) c) (T.L (n + 1)) (T.S (n + 1))
      (T.R (n + 1) c) (fun q => T.R n q p) = 0
  zero : ∀ c p π π', Tri T.e T.e π = true → Tri T.f T.f π' = true →
    (-1) ^ ((T.e + T.e - π) / 2 + (T.f + T.f - π') / 2) * redMul2 T.e T.f T.e T.f π π' (T.L 0 p) (T.S 0 p) (T.L 0 c)
      (T.S 0 c) (T.L 1) (T.S 1) (fun s => tld2 T.e T.f (T.L 0 c) (T.S 0 c) (T.L 1 s) (T.S 1 s) (T.R 0 s c))
      (fun s => T.R 0 s p) =
        if π = 0 ∧ π' = 0 ∧ p = c then (-1) ^ (T.e + T.f) * (√((T.e : ℝ) + 1) * √((T.f : ℝ) + 1)) else 0
  car : ∀ n c p π π', Tri T.e T.e π = true → Tri T.f T.f π' = true →
    redMul2 T.e T.f T.e T.f π π' (T.L (n + 1) p) (T.S (n + 1) p) (T.L (n + 1) c) (T.S (n + 1) c) (T.L n) (T.S n)
      (T.R n c) (fun q => tld2 T.e T.f (T.L n q) (T.S n q) (T.L (n + 1) p) (T.S (n + 1) p) (T.R n p q)) +
    (-1) ^ ((T.e + T.e - π) / 2 + (T.f + T.f - π') / 2) * redMul2 T.e T.f T.e T.f π π' (T.L (n + 1) p) (T.S (n + 1) p)
      (T.L (n + 1) c) (T.S (n + 1) c) (T.L (n + 2)) (T.S (n + 2))
      (fun s => tld2 T.e T.f (T.L (n + 1) c) (T.S (n + 1) c) (T.L (n + 2) s) (T.S (n + 2) s) (T.R (n + 1) s c))
      (fun s => T.R (n + 1) s p) =
        if π = 0 ∧ π' = 0 ∧ p = c then (-1) ^ (T.e + T.f) * (√((T.e : ℝ) + 1) * √((T.f : ℝ) + 1)) else 0
  num : ∀ n c c', T.L (n + 1) c = T.L (n + 1) c' → T.S (n + 1) c = T.S (n + 1) c' →
    ∑ q, T.R n c q * T.R n c' q = if c = c' then (n + 1 : ℝ) else 0

variable {T}

lemma ite_sigma2 {n : ℕ} (c p : T.κ n) (u v : T.Orb) :
    ((if u = v ∧ p.1 = c.1 ∧ (p.2.1 : ℕ) = c.2.1 ∧ (p.2.2 : ℕ) = c.2.2 then 1 else 0 : ℝ) : ℂ) =
      (if u = v then (1 : Matrix (T.κ n) (T.κ n) ℂ) else 0) c p := by
  obtain ⟨c, m, k⟩ := c
  obtain ⟨p, m', k'⟩ := p
  by_cases huv : u = v
  · subst huv
    by_cases h : p = c
    · subst h
      have e1 : ((m' : ℕ) = m ∧ (k' : ℕ) = k) ↔ (m = m' ∧ k = k') := by
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      simp only [true_and, ite_true, Matrix.one_apply, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, e1]
      split_ifs <;> simp
    · simp [h, Ne.symm h]
  · simp [huv]

/-- **The reduced relations are enough**: the matrices satisfy the anticommutation relations of creation operators. -/
theorem cfp (h : T.Red) : CfpCar.Cfp (κ := T.κ) T.A where
  anti n u v := by
    ext c p
    have e1 := anti_red2 (Lq := T.L (n + 1)) (Sq := T.S (n + 1)) (x := T.R (n + 1) c.1) (y := fun q => T.R n q p.1)
      (fun q => h.tri _ _ _) (fun q => h.tri _ _ _) (h.anti n c.1 p.1) (Nat.lt_succ_iff.1 p.2.1.2)
      (Nat.lt_succ_iff.1 p.2.2.2) (Nat.lt_succ_iff.1 c.2.1.2) (Nat.lt_succ_iff.1 c.2.2.2) u v
    simp only [mm2] at e1
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, A]
    exact_mod_cast e1
  zero u v := by
    ext c p
    have e1 := car_red2 (Q := Empty) (S := T.ι 1) (Lq := fun _ => 0) (Sq := fun _ => 0) (Ls := T.L 1) (Ss := T.S 1)
      (x := fun _ => 0) (x' := fun _ => 0) (y := fun s => T.R 0 s c.1) (y' := fun s => T.R 0 s p.1) (same := p.1 = c.1)
      (fun h => by rw [h]; exact ⟨rfl, rfl⟩) (fun q => q.elim) (fun q => q.elim) (fun s => h.tri _ _ _)
      (fun s => h.tri _ _ _)
      (fun π π' hπ hπ' => by
        rw [← h.zero c.1 p.1 π π' hπ hπ']
        have e0 : ∀ g : Empty → ℝ, redMul2 T.e T.f T.e T.f π π' (T.L 0 p.1) (T.S 0 p.1) (T.L 0 c.1) (T.S 0 c.1)
            (fun _ : Empty => 0) (fun _ : Empty => 0) (fun _ => 0) g = 0 := fun g => by simp [redMul2]
        rw [e0, zero_add])
      (Nat.lt_succ_iff.1 p.2.1.2) (Nat.lt_succ_iff.1 p.2.2.2) (Nat.lt_succ_iff.1 c.2.1.2) (Nat.lt_succ_iff.1 c.2.2.2) u v
    rw [← ite_sigma2 c p u v, ← e1]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
      Complex.star_def, Complex.conj_ofReal]
    push_cast
    rfl
  car n u v := by
    ext c p
    have e1 := car_red2 (Lq := T.L n) (Sq := T.S n) (Ls := T.L (n + 2)) (Ss := T.S (n + 2)) (x := T.R n c.1)
      (x' := T.R n p.1) (y := fun s => T.R (n + 1) s c.1) (y' := fun s => T.R (n + 1) s p.1) (same := p.1 = c.1)
      (fun h => by rw [h]; exact ⟨rfl, rfl⟩) (fun q => h.tri _ _ _) (fun q => h.tri _ _ _) (fun s => h.tri _ _ _)
      (fun s => h.tri _ _ _) (h.car n c.1 p.1) (Nat.lt_succ_iff.1 p.2.1.2) (Nat.lt_succ_iff.1 p.2.2.2)
      (Nat.lt_succ_iff.1 c.2.1.2) (Nat.lt_succ_iff.1 c.2.2.2) u v
    rw [← ite_sigma2 c p u v, ← e1]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, A, Complex.star_def, Complex.conj_ofReal]
    push_cast
    rfl
  num n := by
    ext c c'
    have e1 := num_red2 (e := T.e) (f := T.f) (Lq := T.L n) (Sq := T.S n) (x := T.R n c.1) (x' := T.R n c'.1)
      (same := c'.1 = c.1) (n := (n + 1 : ℝ)) (fun h => by rw [h]; exact ⟨rfl, rfl⟩) (fun q => h.tri _ _ _)
      (fun q => h.tri _ _ _) (fun hL hS => by rw [h.num n c.1 c'.1 hL hS]; simp only [eq_comm])
      (Nat.lt_succ_iff.1 c.2.1.2) (Nat.lt_succ_iff.1 c'.2.1.2) (Nat.lt_succ_iff.1 c.2.2.2) (Nat.lt_succ_iff.1 c'.2.2.2)
    have e2 := ite_sigma2 c c' ((0, 0) : T.Orb) (0, 0)
    simp only [true_and, ite_true] at e2
    rw [Matrix.smul_apply, ← e2, Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A, Complex.star_def, Complex.conj_ofReal]
    have e3 := congrArg (fun x : ℝ => (x : ℂ)) e1
    push_cast at e3
    rw [e3]
    by_cases hs : c'.1 = c.1
    · by_cases hm : (c.2.1 : ℕ) = c'.2.1 <;> by_cases hk : (c.2.2 : ℕ) = c'.2.2
      · simp [hs, hm, hk]
      · simp [hs, hm, hk, Ne.symm hk]
      · simp [hs, hm, hk, Ne.symm hm]
      · simp [hs, hm, hk, Ne.symm hm, Ne.symm hk]
    · simp [hs]

end RedTab2

end LSRed
