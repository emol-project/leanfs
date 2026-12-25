import LeanFS.LSPair

/-!
# A shell cut at `N` electrons (hexpr R39; `docs/SHELL_ENGINE.md` section 2, "Shells cut at N electrons")

hexpr builds the products of the operators inside a shell (`CA`, `CC`, `AA`, `CCA`, `CAA`, `CCAA`, section 2) from the
tables of `a⁺` and `ã` by the product formula `⟨b|(X Y)|a⟩ = Σ_r U ⟨b|X|r⟩⟨r|Y|a⟩` (section 23, item 3; `Acts2.comp`),
and wants to keep only the states with at most `N` electrons.

**1. The product formula, number by number.** `Tree`: a product tree whose leaves are tables that change the number of
electrons by `d`, and whose nodes have any weights `U b r a` (the recoupling coefficients of any group).
* **`Tree.val_cut`** : if the way from `a` never has more than `N` electrons (`peak`), the sums over the states with at
  most `N` electrons give the element of the whole shell. Any `N`, nested products included.
* **`peak_CA` … `peak_CCAA`** : the six products never go above the larger of the two ends; **`peak_AC`** : `ã a⁺` does
  (the control).

**2. A restriction of the configurations.** `cut_word` : for a projector `P` with `P c = P c P` (raising operators) and
`a P = P a P` (lowering operators), a normal-ordered word between kept states is the same word of the cut operators.
`proj` : the projector on the states whose occupations lie in a set `D` closed downwards (`ν k ≤ N k` for some
shells, or a bound on the electrons of several shells together); **`proj_cre`**, **`proj_an`** give the hypotheses.
**`cut_lin`** (hexpr R40): the same for any linear combination of normal-ordered words, so for every component of the
operators with a rank (sections 19, 26); **`cut_basis`**: a change of basis that commutes with the projector (the states
of `J` made from the components of one CSF) commutes with the cut.

**3. The six products on at most two electrons, every `l`** (`LSPair`, section 23, items 2 and 3): `acts_CA_one`,
`acts_CA_two`, `acts_CC`, `acts_AA`, `acts_CCA`, `acts_CAA`, `acts_CCAA`, each `Acts2.comp` once or twice, with the
intermediate states among those of 0, 1 and 2 electrons only. **`rAA_zero`** : the pair annihilator of rank 0 sees only
the term `L = S = 0` (seniority `v = 0`; the other terms of two electrons have `v = 2`).
-/

namespace CfpCar
namespace Cut

/-! ### 1. The product formula, number by number -/
section Table
variable {I : Type*}

/-- A product tree: the table of a leaf is given with the change of the number of electrons `d`; a product has any
weights `U b r a` (the recoupling coefficients; `b`, `r`, `a` are states). -/
inductive Tree (I : Type*) where
  | leaf (d : ℤ) (R : I → I → ℂ) : Tree I
  | mul (U : I → I → I → ℂ) (X Y : Tree I) : Tree I

namespace Tree
/-- the change of the number of electrons -/
def dn : Tree I → ℤ
  | leaf d _ => d
  | mul _ X Y => X.dn + Y.dn

/-- the largest number of electrons on the way, starting from `n` electrons, the ends included -/
def peak : Tree I → ℤ → ℤ
  | leaf d _, n => max n (n + d)
  | mul _ X Y, n => max (Y.peak n) (X.peak (n + Y.dn))

/-- the leaves change the number of electrons as they say -/
def Ok (n : I → ℤ) : Tree I → Prop
  | leaf d R => ∀ b a, R b a ≠ 0 → n b = n a + d
  | mul _ X Y => X.Ok n ∧ Y.Ok n

/-- the table, the sums over the states in `K` -/
def val [Fintype I] (K : I → Prop) [DecidablePred K] : Tree I → I → I → ℂ
  | leaf _ R, b, a => R b a
  | mul U X Y, b, a => ∑ r, if K r then U b r a * X.val K b r * Y.val K r a else 0

lemma val_ne [Fintype I] {n : I → ℤ} (K : I → Prop) [DecidablePred K] : ∀ {T : Tree I}, T.Ok n → ∀ {b a}, T.val K b a ≠ 0 → n b = n a + T.dn
  | leaf _ _, h, b, a, h0 => h b a h0
  | mul U X Y, h, b, a, h0 => by
    obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    split_ifs at hr with hK
    · have hx := val_ne K h.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hr))
      have hy := val_ne K h.2 (right_ne_zero_of_mul hr)
      rw [hx, hy, dn]; ring
    · exact absurd rfl hr

lemma start_le_peak : ∀ (T : Tree I) (n : ℤ), n ≤ T.peak n
  | leaf _ _, _ => le_max_left _ _
  | mul _ _ Y, n => (start_le_peak Y n).trans (le_max_left _ _)

/-- **Cutting the table**: if the way from `a` never has more than `N` electrons, the sums over the states with at most
`N` electrons give the element of the whole shell. -/
theorem val_cut [Fintype I] {n : I → ℤ} (N : ℤ) : ∀ {T : Tree I}, T.Ok n → ∀ {b a}, T.peak (n a) ≤ N →
    T.val (fun r => n r ≤ N) b a = T.val (fun _ => True) b a
  | leaf _ _, _, _, _, _ => rfl
  | mul U X Y, h, b, a, hp => by
    rw [val, val]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hY := val_cut N h.2 (b := r) ((le_max_left _ _).trans hp)
    rw [ite_eq_left trivial, hY]
    by_cases h0 : Y.val (fun _ => True) r a = 0
    · simp [h0]
    have hr := val_ne _ h.2 h0
    have hX : X.peak (n r) ≤ N := by rw [hr]; exact (le_max_right _ _).trans hp
    rw [ite_eq_left ((start_le_peak X _).trans hX), val_cut N h.1 hX]
end Tree

variable (C A : I → I → ℂ) (U V W : I → I → I → ℂ)

/-- `(a⁺ ã)` -/
def CA : Tree I := .mul U (.leaf 1 C) (.leaf (-1) A)
/-- `(a⁺ a⁺)` -/
def CC : Tree I := .mul U (.leaf 1 C) (.leaf 1 C)
/-- `(ã ã)` -/
def AA : Tree I := .mul U (.leaf (-1) A) (.leaf (-1) A)
/-- `((a⁺ a⁺) ã)` -/
def CCA : Tree I := .mul U (CC C V) (.leaf (-1) A)
/-- `(a⁺ (ã ã))` -/
def CAA : Tree I := .mul U (.leaf 1 C) (AA A V)
/-- `((a⁺ a⁺) (ã ã))` -/
def CCAA : Tree I := .mul U (CC C V) (AA A W)
/-- `(ã a⁺)`, not normal-ordered: the control -/
def AC : Tree I := .mul U (.leaf (-1) A) (.leaf 1 C)

theorem peak_CA (n : ℤ) : (CA C A U).peak n = n := by simp only [CA, Tree.peak, Tree.dn]; omega
theorem peak_CC (n : ℤ) : (CC C U).peak n = n + 2 := by simp only [CC, Tree.peak, Tree.dn]; omega
theorem peak_AA (n : ℤ) : (AA A U).peak n = n := by simp only [AA, Tree.peak, Tree.dn]; omega
theorem peak_CCA (n : ℤ) : (CCA C A U V).peak n = n + 1 := by simp only [CCA, CC, Tree.peak, Tree.dn]; omega
theorem peak_CAA (n : ℤ) : (CAA C A U V).peak n = n := by simp only [CAA, AA, Tree.peak, Tree.dn]; omega
theorem peak_CCAA (n : ℤ) : (CCAA C A U V W).peak n = n := by simp only [CCAA, CC, AA, Tree.peak, Tree.dn]; omega
/-- `ã a⁺` passes through `n + 1` electrons, above both ends. -/
theorem peak_AC (n : ℤ) : (AC C A U).peak n = n + 1 := by simp only [AC, Tree.peak, Tree.dn]; omega

/-- The six products: the peak is the larger of the two ends (`n` and `n + dn`). -/
theorem peak_six (n : ℤ) :
    (CA C A U).peak n = max n (n + (CA C A U).dn) ∧ (CC C U).peak n = max n (n + (CC C U).dn) ∧
    (AA A U).peak n = max n (n + (AA A U).dn) ∧ (CCA C A U V).peak n = max n (n + (CCA C A U V).dn) ∧
    (CAA C A U V).peak n = max n (n + (CAA C A U V).dn) ∧
    (CCAA C A U V W).peak n = max n (n + (CCAA C A U V W).dn) := by
  simp only [CA, CC, AA, CCA, CAA, CCAA, Tree.peak, Tree.dn]; omega
end Table

/-! ### 2. Normal-ordered words and a restriction of the configurations -/
section Word
variable {R : Type*} [Monoid R]

lemma cut_cre (P : R) (hP : P * P = P) : ∀ C : List R, (∀ c ∈ C, P * c = P * c * P) →
    P * (C.map fun c => P * c * P).prod = P * C.prod
  | [], _ => rfl
  | c :: C, h => by
    have h1 := h c List.mem_cons_self
    have ih := cut_cre P hP C fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.prod_cons, List.prod_cons]
    calc P * (P * c * P * (C.map fun c => P * c * P).prod)
        = (P * P) * c * (P * (C.map fun c => P * c * P).prod) := by simp only [mul_assoc]
      _ = (P * c * P) * C.prod := by rw [hP, ih]; simp only [mul_assoc]
      _ = P * (c * C.prod) := by rw [← h1, mul_assoc]

lemma keep_an (P : R) (hP : P * P = P) : ∀ A : List R, (∀ a ∈ A, a * P = P * a * P) → P * (A.prod * P) = A.prod * P
  | [], _ => by simp [hP]
  | a :: A, h => by
    have h1 := h a List.mem_cons_self
    have ih := keep_an P hP A fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons]
    calc P * (a * A.prod * P) = P * a * (A.prod * P) := by simp only [mul_assoc]
      _ = (P * a * P) * (A.prod * P) := by rw [← ih]; simp only [← mul_assoc]; simp only [mul_assoc, hP]
      _ = a * (P * (A.prod * P)) := by rw [← h1, mul_assoc]
      _ = a * A.prod * P := by rw [ih, mul_assoc]

lemma cut_an (P : R) (hP : P * P = P) : ∀ A : List R, (∀ a ∈ A, a * P = P * a * P) →
    (A.map fun a => P * a * P).prod * P = A.prod * P
  | [], _ => rfl
  | a :: A, h => by
    have h1 := h a List.mem_cons_self
    have h2 : ∀ x ∈ A, x * P = P * x * P := fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.prod_cons, List.prod_cons, mul_assoc, cut_an P hP A h2, ← h1, mul_assoc,
      keep_an P hP A h2, mul_assoc]

theorem cut_word (P : R) (hP : P * P = P) (C A : List R)
    (hC : ∀ c ∈ C, P * c = P * c * P) (hA : ∀ a ∈ A, a * P = P * a * P) :
    P * (C.prod * A.prod) * P = P * ((C.map fun c => P * c * P).prod * (A.map fun a => P * a * P).prod) * P := by
  calc P * (C.prod * A.prod) * P = (P * C.prod) * (A.prod * P) := by simp only [mul_assoc]
    _ = _ := by rw [← cut_cre P hP C hC, ← cut_an P hP A hA]; simp only [mul_assoc]

/-- A change of basis that does not mix kept and dropped states (the states of `J` of the CSFs: `V` acts on the
components of one CSF) commutes with the cut. -/
theorem cut_basis (P V W O : R) (hV : P * V = V * P) (hW : P * W = W * P) : P * (V * O * W) * P = V * (P * O * P) * W := by
  calc P * (V * O * W) * P = (P * V) * O * (W * P) := by simp only [mul_assoc]
    _ = V * (P * O * P) * W := by rw [hV, ← hW]; simp only [mul_assoc]
end Word

section Lin
variable {R : Type*} [Ring R] [Algebra ℂ R] {ι : Type*}

/-- **Any linear combination of normal-ordered words** (a component of an operator of any rank, with its integrals and
its couplings, the scalars `H_SO`, `H_SS` included) between kept states is the same combination of the words of the cut
operators. -/
theorem cut_lin (P : R) (hP : P * P = P) (s : Finset ι) (x : ι → ℂ) (C A : ι → List R)
    (hC : ∀ i ∈ s, ∀ c ∈ C i, P * c = P * c * P) (hA : ∀ i ∈ s, ∀ a ∈ A i, a * P = P * a * P) :
    P * (∑ i ∈ s, x i • ((C i).prod * (A i).prod)) * P
      = P * (∑ i ∈ s, x i • (((C i).map fun c => P * c * P).prod * ((A i).map fun a => P * a * P).prod)) * P := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_congr rfl fun i hi => by rw [cut_word P hP _ _ (hC i hi) (hA i hi)]
end Lin

section Occ
variable {I K : Type*} [Fintype I] [DecidableEq I]
open Matrix
/-- The projector on the states whose occupations `ν` lie in `D`. -/
def proj (ν : I → K → ℕ) (D : Set (K → ℕ)) [DecidablePred (· ∈ D)] : Matrix I I ℂ := diagonal fun i => if ν i ∈ D then 1 else 0

variable (ν : I → K → ℕ) (D : Set (K → ℕ)) [DecidablePred (· ∈ D)]
lemma proj_sq : proj ν D * proj ν D = proj ν D := by simp [proj, diagonal_mul_diagonal]

/-- `D` closed downwards (for example `ν k ≤ N k` for some shells `k`, or a bound on the external electrons). -/
lemma proj_cre (hD : IsLowerSet D) {c : Matrix I I ℂ} (h : ∀ i j, c i j ≠ 0 → ν j ≤ ν i) :
    proj ν D * c = proj ν D * c * proj ν D := by
  ext i j
  simp only [proj, diagonal_mul, mul_diagonal]
  by_cases h0 : c i j = 0
  · simp [h0]
  by_cases hi : ν i ∈ D
  · simp [hi, hD (h i j h0) hi]
  · simp [hi]

lemma proj_an (hD : IsLowerSet D) {a : Matrix I I ℂ} (h : ∀ i j, a i j ≠ 0 → ν i ≤ ν j) :
    a * proj ν D = proj ν D * a * proj ν D := by
  ext i j
  simp only [proj, diagonal_mul, mul_diagonal]
  by_cases h0 : a i j = 0
  · simp [h0]
  by_cases hj : ν j ∈ D
  · simp [hj, hD (h i j h0) hj]
  · simp [hj]
end Occ
end Cut
end CfpCar

/-! ### 3. The six products on at most two electrons, every `l` -/
namespace LSPair
open RacahGeneral
variable {e f : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {S : CfpCar.Fock F (Fin (e + 1) × Fin (f + 1))}

/-- reduced elements of `(a⁺ a⁺)^(π π')` from the vacuum -/
noncomputable def rCC (e f π π' : ℕ) (p : P2 e f) : ℝ :=
  redMul2 (Q := Unit) e f e f π π' 0 0 p.tL p.tS (fun _ => e) (fun _ => f) (fun _ => √2) (fun _ => 1)
/-- reduced elements of `(ã ã)^(π π')` to the vacuum -/
noncomputable def rAA (e f π π' : ℕ) (p : P2 e f) : ℝ :=
  redMul2 (Q := Unit) e f e f π π' p.tL p.tS 0 0 (fun _ => e) (fun _ => f) (fun _ => tld2 e f 0 0 e f 1)
    (fun _ => tld2 e f e f p.tL p.tS √2)

section
variable {π π' : ℕ} (h : Tri e e π = true) (h' : Tri f f π' = true)
include h h'

theorem acts_CA_one : Acts2 π π' (cpl2 e f e f π π' (cr S) (tl S)) (fun _ : Unit => e) (fun _ => f) (fun _ => one S)
    (fun _ : Unit => e) (fun _ => f) (fun _ => one S) fun _ _ =>
      redMul2 (Q := Unit) e f e f π π' e f e f (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => tld2 e f 0 0 e f 1) :=
  acts_zero.comp acts_tl_one h h'

theorem acts_CA_two : Acts2 π π' (cpl2 e f e f π π' (cr S) (tl S)) (fun p : P2 e f => p.tL) (fun p => p.tS)
    (fun p => pr S p.tL p.tS) (fun p : P2 e f => p.tL) (fun p => p.tS) (fun p => pr S p.tL p.tS) fun c p =>
      redMul2 (Q := Unit) e f e f π π' p.tL p.tS c.tL c.tS (fun _ => e) (fun _ => f) (fun _ => √2)
        (fun _ => tld2 e f e f p.tL p.tS √2) :=
  acts_one.comp acts_tl_two h h'

theorem acts_CC : Acts2 π π' (cpl2 e f e f π π' (cr S) (cr S)) (fun _ : Unit => 0) (fun _ => 0) (fun _ _ _ => S.vac)
    (fun p : P2 e f => p.tL) (fun p => p.tS) (fun p => pr S p.tL p.tS) fun c _ => rCC e f π π' c :=
  acts_one.comp acts_zero h h'

theorem acts_AA : Acts2 π π' (cpl2 e f e f π π' (tl S) (tl S)) (fun p : P2 e f => p.tL) (fun p => p.tS)
    (fun p => pr S p.tL p.tS) (fun _ : Unit => 0) (fun _ => 0) (fun _ _ _ => S.vac) fun _ p => rAA e f π π' p :=
  acts_tl_one.comp acts_tl_two h h'

variable {κ κ' : ℕ}
theorem acts_CCA (hk : Tri π e κ = true) (hk' : Tri π' f κ' = true) :
    Acts2 κ κ' (cpl2 π π' e f κ κ' (cpl2 e f e f π π' (cr S) (cr S)) (tl S)) (fun _ : Unit => e) (fun _ => f) (fun _ => one S)
      (fun p : P2 e f => p.tL) (fun p => p.tS) (fun p => pr S p.tL p.tS) fun c _ =>
      redMul2 (Q := Unit) π π' e f κ κ' e f c.tL c.tS (fun _ => 0) (fun _ => 0) (fun _ => rCC e f π π' c)
        (fun _ => tld2 e f 0 0 e f 1) :=
  (acts_CC h h').comp acts_tl_one hk hk'

theorem acts_CAA (hk : Tri e π κ = true) (hk' : Tri f π' κ' = true) :
    Acts2 κ κ' (cpl2 e f π π' κ κ' (cr S) (cpl2 e f e f π π' (tl S) (tl S))) (fun p : P2 e f => p.tL) (fun p => p.tS)
      (fun p => pr S p.tL p.tS) (fun _ : Unit => e) (fun _ => f) (fun _ => one S) fun _ p =>
      redMul2 (Q := Unit) e f π π' κ κ' p.tL p.tS e f (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => rAA e f π π' p) :=
  acts_zero.comp (acts_AA h h') hk hk'

theorem acts_CCAA {ρ ρ' : ℕ} (g : Tri e e ρ = true) (g' : Tri f f ρ' = true) (hk : Tri π ρ κ = true)
    (hk' : Tri π' ρ' κ' = true) :
    Acts2 κ κ' (cpl2 π π' ρ ρ' κ κ' (cpl2 e f e f π π' (cr S) (cr S)) (cpl2 e f e f ρ ρ' (tl S) (tl S)))
      (fun p : P2 e f => p.tL) (fun p => p.tS) (fun p => pr S p.tL p.tS)
      (fun p : P2 e f => p.tL) (fun p => p.tS) (fun p => pr S p.tL p.tS) fun c p =>
      redMul2 (Q := Unit) π π' ρ ρ' κ κ' p.tL p.tS c.tL c.tS (fun _ => 0) (fun _ => 0) (fun _ => rCC e f π π' c)
        (fun _ => rAA e f ρ ρ' p) :=
  (acts_CC h h').comp (acts_AA g g') hk hk'
end

/-- The pair annihilator of rank 0 sees only the term `L = S = 0`: the others have seniority 2. -/
theorem rAA_zero {p : P2 e f} (hp : ¬ (p.tL = 0 ∧ p.tS = 0)) : rAA e f 0 0 p = 0 := by
  rw [rAA, redMul2, ite_eq_right]
  rintro ⟨h1, h2⟩
  have a := tri_iff.1 h1; have b := tri_iff.1 h2
  exact hp ⟨by omega, by omega⟩

end LSPair
