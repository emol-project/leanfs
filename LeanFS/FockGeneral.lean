import LeanFS.SecondQuant

/-!
# Fock space for any number of orbitals, and `N`-electron words

`Fock ι` = functions on finite sets of orbitals, with the Jordan–Wigner sign. The
anticommutation relations are proved for every linearly ordered `ι` (no enumeration).
Three-electron states are written with coefficient tensors `t i j k`; the action of one- and
two-body operators on them follows from the relations alone.
-/

open Matrix

namespace FockGeneral

open SecondQuant (CAR oneBody)

section Model

variable {ι : Type*} [LinearOrder ι]

abbrev Fock (ι : Type*) := Finset ι → ℚ

/-- `(-1)^(number of occupied orbitals below k)`. -/
def sg (k : ι) (S : Finset ι) : ℚ := (-1) ^ (S.filter (· < k)).card

lemma sg_sq (k : ι) (S : Finset ι) : sg k S * sg k S = 1 := by
  rw [sg, ← mul_pow]; norm_num

lemma sg_insert {i : ι} (k : ι) {S : Finset ι} (h : i ∉ S) :
    sg k (insert i S) = if i < k then -sg k S else sg k S := by
  unfold sg
  rw [Finset.filter_insert]
  split_ifs with hk
  · rw [Finset.card_insert_of_notMem (fun q => h (Finset.mem_filter.mp q).1), pow_succ]; ring
  · rfl

lemma sg_erase {i : ι} (k : ι) {S : Finset ι} (h : i ∈ S) :
    sg k (S.erase i) = if i < k then -sg k S else sg k S := by
  have := sg_insert k (Finset.notMem_erase i S)
  rw [Finset.insert_erase h] at this
  rw [this]
  split_ifs <;> ring

def crL (k : ι) : Fock ι →ₗ[ℚ] Fock ι where
  toFun v S := if k ∈ S then sg k S * v (S.erase k) else 0
  map_add' v w := by ext S; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c v := by
    ext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

def anL (k : ι) : Fock ι →ₗ[ℚ] Fock ι where
  toFun v S := if k ∈ S then 0 else sg k S * v (insert k S)
  map_add' v w := by ext S; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c v := by
    ext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

lemma cr_apply (k : ι) (v : Fock ι) (S) :
    crL k v S = if k ∈ S then sg k S * v (S.erase k) else 0 := rfl
lemma an_apply (k : ι) (v : Fock ι) (S) :
    anL k v S = if k ∈ S then 0 else sg k S * v (insert k S) := rfl

/-- **Anticommutation relations for any set of orbitals.** -/
theorem car : CAR (A := Module.End ℚ (Fock ι)) crL anL where
  cc i j := by
    ext v S
    change crL i (crL j v) S = -(crL j (crL i v) S)
    simp only [cr_apply, Finset.mem_erase]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases hij : i = j
    all_goals try (subst hij)
    all_goals simp_all
    rw [sg_erase j hi, sg_erase i hj, Finset.erase_right_comm]
    rcases lt_or_gt_of_ne hij with h | h
    · simp [h, not_lt.mpr h.le, Ne.symm hij]; ring
    · simp [h, not_lt.mpr h.le, Ne.symm hij]; ring
  dd i j := by
    ext v S
    change anL i (anL j v) S = -(anL j (anL i v) S)
    simp only [an_apply, Finset.mem_insert]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases hij : i = j
    all_goals try (subst hij)
    all_goals simp_all
    rw [sg_insert j hi, sg_insert i hj, Finset.insert_comm]
    rcases lt_or_gt_of_ne hij with h | h
    · simp [h, not_lt.mpr h.le, Ne.symm hij]; ring
    · simp [h, not_lt.mpr h.le, Ne.symm hij]; ring
  dc i j := by
    ext v S
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      change anL i (crL i v) S = v S - crL i (anL i v) S
      by_cases hi : i ∈ S
      · simp only [an_apply, cr_apply, hi, ite_true, Finset.notMem_erase, ite_false,
          Finset.insert_erase hi, sg_erase i hi, lt_self_iff_false]
        rw [← mul_assoc, sg_sq]; ring
      · simp only [an_apply, cr_apply, hi, ite_false, Finset.mem_insert_self, ite_true,
          Finset.erase_insert hi, sg_insert i hi, lt_self_iff_false]
        rw [← mul_assoc, sg_sq]; ring
    · rw [ite_eq_right hij]
      change anL i (crL j v) S = 0 - crL j (anL i v) S
      have hji : j ≠ i := Ne.symm hij
      by_cases hi : i ∈ S
      · simp [an_apply, cr_apply, hi, hij]
      · by_cases hj : j ∈ S
        · simp only [an_apply, cr_apply, hi, hj, ite_false, ite_true, Finset.mem_insert,
            Finset.mem_erase, hji, false_or, and_false, sg_insert j hi, sg_erase i hj,
            Finset.erase_insert_of_ne hij]
          rcases lt_or_gt_of_ne hij with h | h
          · simp only [h, not_lt.mpr h.le, ite_true, ite_false]; ring
          · simp only [h, not_lt.mpr h.le, ite_true, ite_false]; ring
        · simp [an_apply, cr_apply, hi, hj, hji]

/-- The vacuum. -/
def vac : Fock ι := fun S => if S = ∅ then 1 else 0

lemma an_vac (k : ι) : anL k (vac : Fock ι) = 0 := by
  ext S
  rw [an_apply]
  split_ifs
  · rfl
  · simp [vac]

end Model

/-! ## Three-electron states from coefficient tensors -/

section Three

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

abbrev T3 (ι : Type*) := ι → ι → ι → ℚ

/-- `a†_i a†_j a†_k |0⟩`. -/
def word (i j k : ι) : Fock ι := crL i (crL j (crL k vac))

/-- `∑ t i j k a†_i a†_j a†_k |0⟩`. -/
def state (t : T3 ι) : Fock ι := ∑ i, ∑ j, ∑ k, t i j k • word i j k

omit [Fintype ι] in
lemma cc_apply (i j : ι) (v : Fock ι) : crL i (crL j v) = -crL j (crL i v) :=
  LinearMap.congr_fun (car.cc i j) v

omit [Fintype ι] in
lemma word_swap12 (i j k : ι) : word i j k = -word j i k := cc_apply i j _

omit [Fintype ι] in
lemma word_swap23 (i j k : ι) : word i j k = -word i k j := by
  rw [word, word, cc_apply j k, map_neg]

/-- Antisymmetrization, six terms. -/
def alt (t : T3 ι) : T3 ι := fun i j k =>
  t i j k - t j i k - t i k j - t k j i + t j k i + t k i j

/-- Sums over all permutations of the indices agree with `alt`. -/
lemma state_alt (t : T3 ι) : state (alt t) = (6 : ℚ) • state t := by
  have p12 : ∀ t : T3 ι, state (fun i j k => t j i k) = -state t := by
    intro t
    simp only [state]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [word_swap12 j i, smul_neg]
  have p23 : ∀ t : T3 ι, state (fun i j k => t i k j) = -state t := by
    intro t
    simp only [state]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [word_swap23 i k j, smul_neg]
  have a1 := p12 t
  have a2 := p23 t
  have a3 : state (fun i j k => t j k i) = state t := by
    rw [p12 (fun i j k => t i k j), p23, neg_neg]
  have a4 : state (fun i j k => t k i j) = state t := by
    rw [p23 (fun i j k => t j i k), p12, neg_neg]
  have a5 : state (fun i j k => t k j i) = -state t := by
    rw [p12 (fun i j k => t k i j), a4]
  have e : state (alt t) = state t - state (fun i j k => t j i k) - state (fun i j k => t i k j)
      - state (fun i j k => t k j i) + state (fun i j k => t j k i)
      + state (fun i j k => t k i j) := by
    simp only [state, alt, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    module
  rw [e, a1, a2, a3, a4, a5]
  module

/-- Two tensors give the same state if their antisymmetrizations agree for `i < j < k`. -/
theorem state_congr {t t' : T3 ι} (h : ∀ i j k, i < j → j < k → alt t i j k = alt t' i j k) :
    state t = state t' := by
  have hs12 : ∀ (t : T3 ι) i j k, alt t i j k = -alt t j i k := by
    intro t i j k; simp only [alt]; ring
  have hs23 : ∀ (t : T3 ι) i j k, alt t i j k = -alt t i k j := by
    intro t i j k; simp only [alt]; ring
  have hd12 : ∀ (t : T3 ι) i k, alt t i i k = 0 := by
    intro t i k; simp only [alt]; ring
  have hd23 : ∀ (t : T3 ι) i j, alt t i j j = 0 := by
    intro t i j; simp only [alt]; ring
  have hd13 : ∀ (t : T3 ι) i j, alt t i j i = 0 := by
    intro t i j; simp only [alt]; ring
  have key : alt t = alt t' := by
    funext i j k
    rcases lt_trichotomy i j with a | a | a
    · rcases lt_trichotomy j k with b | b | b
      · exact h i j k a b
      · subst b; rw [hd23, hd23]
      · rcases lt_trichotomy i k with c | c | c
        · rw [hs23 t, hs23 t', h i k j c b]
        · subst c; rw [hd13, hd13]
        · rw [hs23 t, hs23 t', hs12 t, hs12 t', h k i j c a]
    · subst a; rw [hd12, hd12]
    · rcases lt_trichotomy i k with b | b | b
      · rw [hs12 t, hs12 t', h j i k a b]
      · subst b; rw [hd13, hd13]
      · rcases lt_trichotomy j k with c | c | c
        · rw [hs12 t, hs12 t', hs23 t, hs23 t', h j k i c b]
        · subst c; rw [hd23, hd23]
        · rw [hs12 t, hs12 t', hs23 t, hs23 t', hs12 t, hs12 t', h k j i c a]
  have e := state_alt t
  rw [key, state_alt t'] at e
  have h6 : (6 : ℚ) ≠ 0 := by norm_num
  exact (smul_right_injective _ h6 e).symm

lemma state_add (t t' : T3 ι) : state (fun i j k => t i j k + t' i j k) = state t + state t' := by
  simp only [state, add_smul, Finset.sum_add_distrib]

lemma state_smul (c : ℚ) (t : T3 ι) : state (fun i j k => c * t i j k) = c • state t := by
  simp only [state, Finset.smul_sum, smul_smul]

/-! ### One-body operators -/

/-- `Û X` as an operator on Fock space. -/
def U (X : Matrix ι ι ℚ) : Module.End ℚ (Fock ι) := oneBody crL anL X

omit [Fintype ι] in
lemma dc_apply (i j : ι) (v : Fock ι) :
    anL i (crL j v) = (if i = j then v else 0) - crL j (anL i v) := by
  have := LinearMap.congr_fun (car.dc i j) v
  split_ifs with h
  · rw [ite_eq_left h] at this; exact this
  · rw [ite_eq_right h] at this; exact this

lemma U_apply (X : Matrix ι ι ℚ) (v : Fock ι) :
    U X v = ∑ i, ∑ j, X i j • crL i (anL j v) := by
  simp only [U, oneBody, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

lemma U_cr (X : Matrix ι ι ℚ) (k : ι) (v : Fock ι) :
    U X (crL k v) = ∑ i, X i k • crL i v + crL k (U X v) := by
  rw [U_apply, U_apply]
  have e : ∀ i j, X i j • crL i (anL j (crL k v))
      = (if j = k then X i j • crL i v else 0) + crL k (X i j • crL i (anL j v)) := by
    intro i j
    rw [dc_apply, map_sub, cc_apply i k]
    split_ifs with h
    · rw [map_smul]; module
    · rw [map_smul, map_zero]; module
  simp only [e, Finset.sum_add_distrib, map_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma U_vac (X : Matrix ι ι ℚ) : U X vac = 0 := by
  rw [U_apply]
  simp [an_vac]

/-- Action on tensors: `X` acts on each index. -/
def act (X : Matrix ι ι ℚ) (t : T3 ι) : T3 ι := fun i j k =>
  ∑ l, (X i l * t l j k + X j l * t i l k + X k l * t i j l)

theorem U_state (X : Matrix ι ι ℚ) (t : T3 ι) : U X (state t) = state (act X t) := by
  have hw : ∀ i j k, U X (word i j k) = ∑ l, X l i • word l j k + ∑ l, X l j • word i l k
      + ∑ l, X l k • word i j l := by
    intro i j k
    simp only [word, U_cr, U_vac, map_zero, add_zero, map_add, map_sum, map_smul, add_assoc]
  have e : state (act X t) = state (fun i j k => ∑ l, X i l * t l j k)
      + state (fun i j k => ∑ l, X j l * t i l k) + state (fun i j k => ∑ l, X k l * t i j l) := by
    rw [← state_add, ← state_add]
    refine congrArg state (funext fun i => funext fun j => funext fun k => ?_)
    unfold act
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [e]
  simp only [state, map_sum, map_smul, hw, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
    smul_smul, Finset.sum_smul]
  congr 1
  · congr 1
    · -- first index
      have : ∀ f : ι → ι → ι → ι → Fock ι, ∑ i, ∑ j, ∑ k, ∑ l, f i j k l
          = ∑ l, ∑ j, ∑ k, ∑ i, f i j k l := by
        intro f
        calc _ = ∑ i, ∑ j, ∑ l, ∑ k, f i j k l :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ i, ∑ l, ∑ j, ∑ k, f i j k l :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ l, ∑ i, ∑ j, ∑ k, f i j k l := Finset.sum_comm
          _ = ∑ l, ∑ j, ∑ i, ∑ k, f i j k l :=
              Finset.sum_congr rfl fun l _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
      rw [this]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by
        rw [mul_comm]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have : ∀ f : ι → ι → ι → Fock ι, ∑ j, ∑ k, ∑ l, f j k l = ∑ l, ∑ k, ∑ j, f j k l := by
        intro f
        calc _ = ∑ j, ∑ l, ∑ k, f j k l := Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ l, ∑ j, ∑ k, f j k l := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun l _ => Finset.sum_comm
      rw [this]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        rw [mul_comm]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [mul_comm]

/-! ### Two-body operators -/

/-- `∑ O i j k l a†_i a†_j a_l a_k`. -/
def twoBody (O : ι → ι → ι → ι → ℚ) (v : Fock ι) : Fock ι :=
  ∑ i, ∑ j, ∑ k, ∑ l, O i j k l • crL i (crL j (anL l (anL k v)))

omit [Fintype ι] in
lemma an_an_word (k l a b c : ι) : anL l (anL k (word a b c)) =
    (if k = a then if l = b then crL c vac else 0 else 0)
    - (if k = b then if l = a then crL c vac else 0 else 0)
    - (if k = a then if l = c then crL b vac else 0 else 0)
    - (if k = c then if l = b then crL a vac else 0 else 0)
    + (if k = c then if l = a then crL b vac else 0 else 0)
    + (if k = b then if l = c then crL a vac else 0 else 0) := by
  have h2 : ∀ l b c : ι, anL l (crL b (crL c vac))
      = (if l = b then crL c (vac : Fock ι) else 0) - (if l = c then crL b vac else 0) := by
    intro l b c
    rw [dc_apply, dc_apply, an_vac, map_zero, sub_zero]
    split_ifs <;> first | rfl | simp
  have h3 : anL k (word a b c) = (if k = a then crL b (crL c (vac : Fock ι)) else 0)
      - (if k = b then crL a (crL c vac) else 0) + (if k = c then crL a (crL b vac) else 0) := by
    rw [word, dc_apply, h2, map_sub]
    split_ifs <;> (try simp only [map_zero]) <;> abel
  have hz : ∀ (p : Prop) [Decidable p] (v : Fock ι),
      anL l (if p then v else 0) = if p then anL l v else 0 := by
    intro p _ v
    split_ifs
    · rfl
    · exact map_zero _
  have hd : ∀ (p : Prop) [Decidable p] (v w : Fock ι),
      (if p then v - w else 0) = (if p then v else 0) - (if p then w else 0) := by
    intro p _ v w
    split_ifs <;> first | rfl | simp
  rw [h3, map_add, map_sub, hz, hz, hz, h2, h2, h2, hd, hd, hd]
  abel

/-- Two annihilators on a state leave one index of `alt t`. -/
lemma an_an_state (k l : ι) (t : T3 ι) :
    anL l (anL k (state t)) = ∑ m, alt t k l m • crL m vac := by
  have h1 : ∀ t : T3 ι, (∑ a, ∑ b, ∑ c, t a b c •
      (if k = a then if l = b then crL c (vac : Fock ι) else 0 else 0))
      = ∑ m, t k l m • crL m vac := by
    intro t
    rw [Finset.sum_eq_single k, Finset.sum_eq_single l]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  have h2 : (∑ a, ∑ b, ∑ c, t a b c •
      (if k = b then if l = a then crL c (vac : Fock ι) else 0 else 0))
      = ∑ m, t l k m • crL m vac := by
    rw [Finset.sum_comm]
    exact h1 fun b a c => t a b c
  have h3 : (∑ a, ∑ b, ∑ c, t a b c •
      (if k = a then if l = c then crL b (vac : Fock ι) else 0 else 0))
      = ∑ m, t k m l • crL m vac := by
    rw [← h1 fun a c b => t a b c]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have h4 : (∑ a, ∑ b, ∑ c, t a b c •
      (if k = c then if l = b then crL a (vac : Fock ι) else 0 else 0))
      = ∑ m, t m l k • crL m vac := by
    rw [← h1 fun c b a => t a b c]
    calc _ = ∑ a, ∑ c, ∑ b, _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, _ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm
  have h5 : (∑ a, ∑ b, ∑ c, t a b c •
      (if k = c then if l = a then crL b (vac : Fock ι) else 0 else 0))
      = ∑ m, t l m k • crL m vac := by
    rw [← h1 fun c a b => t a b c]
    calc _ = ∑ a, ∑ c, ∑ b, _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have h6 : (∑ a, ∑ b, ∑ c, t a b c •
      (if k = b then if l = c then crL a (vac : Fock ι) else 0 else 0))
      = ∑ m, t m k l • crL m vac := by
    rw [← h1 fun b c a => t a b c]
    calc _ = ∑ b, ∑ a, ∑ c, _ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun b _ => Finset.sum_comm
  simp only [state, map_sum, map_smul, an_an_word, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, h1, h2, h3, h4, h5, h6]
  simp only [alt, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  module

/-- Action on tensors. -/
def act2 (O : ι → ι → ι → ι → ℚ) (t : T3 ι) : T3 ι := fun i j m =>
  ∑ k, ∑ l, O i j k l * alt t k l m

theorem twoBody_state (O : ι → ι → ι → ι → ℚ) (t : T3 ι) :
    twoBody O (state t) = state (act2 O t) := by
  simp only [twoBody, an_an_state, map_sum, map_smul, Finset.smul_sum, smul_smul]
  simp only [state, act2, Finset.sum_smul, word]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  calc _ = ∑ k, ∑ m, ∑ l, (O i j k l * alt t k l m) • crL i (crL j (crL m vac)) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

end Three

end FockGeneral
