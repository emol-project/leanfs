import LeanFS.SymOp

/-!
# Symbolic orbitals: patterns, and how many symbolic shells are enough (hexpr R32, step 4a)

The coefficients of a matrix element depend only on the **pattern** of the pair of CSFs: the states of the shells of
the bra and of the ket in their order, and which shell of the bra is which shell of the ket
(`notes/PLAN_symbolic_20261217_ja.md`, step 4a; `docs/SHELL_ENGINE.md` sections 8 and 27).

The shells of a CSF are given by **positions**: the `i`-th non-empty shell of the bra, the `j`-th of the ket
(`I ⊕ J`); a map `p : I ⊕ J → P` names them. The renaming of `SymChain` appears only in the proofs.

**A. The coefficient depends on the pattern only.**
* `named`, `chain_named` : the steps of the positions with the names `p`.
* **`same_pattern`** : if two namings `p`, `p'` coincide at the same places, every matrix element is the same, for
  every operator and every component of bra and ket. **`same_pattern_label`** : the coefficient of an integral whose
  label is written in the positions (`f : K → I ⊕ J`) is the same. `named_eq` : closed shells anywhere.

**B. The labels lie on the shells of the pair.**
* `WT` : the span of the creation words in the orbitals `T`; `chain_WT` : a CSF lies on its shells.
* **`word_zero`** : a normal-ordered word `c⁺ … d …` between them vanishes unless every created orbital is in a shell
  of the bra and every annihilated orbital in a shell of the ket. (That the operators of section 5 are normal-ordered
  is read off their definition.)

**C. The pattern as data.** `pat` : (states of the bra, states of the ket, table of coincidences). **`pat_sound`** :
equal patterns give the hypothesis of `same_pattern`. The irrep of a shell is part of its state `σ`.

**D. How many symbolic shells.** **`small_space`** : if the shells are grouped by kind and no kind has more than `N`
positions, they go into `N` shells of every kind, keeping the kinds and the order. Any number of kinds and any
dimension of the shells; `N = 4` for at most two open shells in the bra and two in the ket.

**E. The 21 symbolic matrices of Liu and Yoshimine** (`C1`, at most two external electrons). **`ly_21`** : 21
patterns over 4 external orbitals; **`ly_complete`** : over any number of external orbitals every pair has one of
them; `ly_3` : 20 over 3, so 4 are needed; `ly_ord` : 33 when bra and ket are told apart. By `decide +kernel`.

**Not here:** the link between `Sys.csf` and `chain` (by reading the definitions, as in `SymChain`); the sign of the
representative of a label (section 5); the counts of groups with degenerate irreps (`checks/check_pattern.py`).
-/

open scoped InnerProductSpace
namespace CfpCar
namespace Fock
variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup F'] [InnerProductSpace ℂ F']

/-! ### A. The coefficient depends on the pattern only -/
section Pattern
variable {P P' Q I J K : Type*} [DecidableEq P] [DecidableEq P'] [DecidableEq Q]

/-- the steps `A` of the positions `I`, with the shells `p` -/
def named (p : I → P) (A : List (I × Step Q)) : List (P × Step Q) := A.map (Prod.map p id)

omit [DecidableEq P] [DecidableEq P'] [DecidableEq Q] in
lemma chain_named (τ : P' → P) (q : I → P') (A : List (I × Step Q)) (g : ℕ) :
    ren (Prod.map τ id) (chain (named q A) g) = chain (named (τ ∘ q) A) g := by
  rw [chain_ren, named, named, List.map_map]; rfl

/-- **The element depends on the pattern only.** `A`, `B` are the steps of bra and ket on their positions `I`, `J`; `p` and
`p'` name the shells of the positions, in two spaces. If they coincide at the same places, the elements are equal. -/
theorem same_pattern (S : Fock F (P × Q)) (S' : Fock F' (P' × Q)) {p : I ⊕ J → P} {p' : I ⊕ J → P'}
    (h : ∀ x y, p x = p y ↔ p' x = p' y) (A : List (I × Step Q)) (B : List (J × Step Q)) (O : Alg ((I ⊕ J) × Q)) (g g' : ℕ) :
    ⟪S.st (chain (named (p ∘ Sum.inl) A) g), S.ev (ren (Prod.map p id) O) (S.st (chain (named (p ∘ Sum.inr) B) g'))⟫_ℂ =
      ⟪S'.st (chain (named (p' ∘ Sum.inl) A) g), S'.ev (ren (Prod.map p' id) O) (S'.st (chain (named (p' ∘ Sum.inr) B) g'))⟫_ℂ := by
  let U := Set.range p'
  let q : I ⊕ J → U := Set.rangeFactorization p'
  let π : U → P := fun u => p u.2.choose
  have hπq : π ∘ q = p := funext fun x => (h _ _).2 (q x).2.choose_spec
  have hπ : Function.Injective π := fun u v e => Subtype.ext (by
    rw [← u.2.choose_spec, ← v.2.choose_spec]; exact (h _ _).1 e)
  have hv : (Subtype.val : U → P') ∘ q = p' := rfl
  have e1 : Function.Injective (Prod.map π (id : Q → Q)) := hπ.prodMap Function.injective_id
  have e2 : Function.Injective (Prod.map (Subtype.val : U → P') (id : Q → Q)) := Subtype.val_injective.prodMap Function.injective_id
  have m := (me_ren S (S'.comap _ e2) _ e1 (chain (named (q ∘ Sum.inl) A) g) (ren (Prod.map q id) O) (chain (named (q ∘ Sum.inr) B) g')).trans
    (me_ren S' (S'.comap _ e2) _ e2 _ _ _).symm
  rw [chain_named, chain_named, chain_named, chain_named, ren_comp, ren_comp, Prod.map_comp_map, Prod.map_comp_map] at m
  rw [← hπq]
  exact m

/-- **The coefficient of an integral label**, the label written in the positions of bra and ket. -/
theorem same_pattern_label (S : Fock F (P × Q)) (S' : Fock F' (P' × Q)) {p : I ⊕ J → P} {p' : I ⊕ J → P'}
    (h : ∀ x y, p x = p y ↔ p' x = p' y) (A : List (I × Step Q)) (B : List (J × Step Q)) (f : K → I ⊕ J) (Z : Alg (K × Q)) (g g' : ℕ) :
    ⟪S.st (chain (named (p ∘ Sum.inl) A) g), S.ev (opAt (p ∘ f) Z) (S.st (chain (named (p ∘ Sum.inr) B) g'))⟫_ℂ =
      ⟪S'.st (chain (named (p' ∘ Sum.inl) A) g), S'.ev (opAt (p' ∘ f) Z) (S'.st (chain (named (p' ∘ Sum.inr) B) g'))⟫_ℂ := by
  rw [← ren_opAt, ← ren_opAt]
  exact same_pattern S S' h A B _ g g'

/-- The closed shells anywhere: a CSF with the open steps of `named p A` and its closed shells in any order. -/
theorem named_eq (S : Fock F (P × Q)) {p : I → P} {A : List (I × Step Q)} {A' : List (P × Step Q)} {n g : ℕ}
    (hA : Fit A n) (hA' : Fit A' n) (cA : AllCr A) (cA' : AllCr A') (hg : g < n)
    (o : opens A' = (opens A).map (Prod.map p id)) (l : (live A').Perm ((live A).map (Prod.map p id))) :
    S.st (chain A' g) = S.st (chain (named p A) g) :=
  st_eq S ((fit_map p A n).2 hA) hA' (cA.map p) cA' hg (by rw [o, named, opens_map]) (by rw [named, live_map]; exact l)
end Pattern

/-! ### B. Only shells of the bra are filled, only shells of the ket are emptied -/
section Zero
variable {ι : Type*} [DecidableEq ι]

/-- the states of the creation words with letters in `T` -/
def WT (S : Fock F ι) (T : Set ι) : Submodule ℂ F := Submodule.span ℂ (S.crw '' {l | ∀ u ∈ l, u ∈ T})

lemma anw_sub (v : ι) (T : Set ι) : ∀ l : List ι, (∀ u ∈ l, u ∈ T) → ∀ q ∈ anw v l, (∀ u ∈ q.2, u ∈ T) ∧ v ∈ T
  | [], _, q, h => by simp [anw] at h
  | u :: l, hl, q, h => by
    simp only [anw, List.mem_append, List.mem_map] at h
    have hl' : ∀ w ∈ l, w ∈ T := fun w hw => hl w (List.mem_cons_of_mem _ hw)
    rcases h with h | ⟨r, hr, rfl⟩
    · split_ifs at h with huv
      · simp only [List.mem_singleton] at h; subst h; exact ⟨hl', huv ▸ hl u List.mem_cons_self⟩
      · simp at h
    · obtain ⟨h1, h2⟩ := anw_sub v T l hl' r hr
      exact ⟨fun w hw => (List.mem_cons.1 hw).elim (fun e => e ▸ hl u List.mem_cons_self) (h1 w), h2⟩

lemma an_WT (S : Fock F ι) (T : Set ι) (v : ι) {x : F} (h : x ∈ S.WT T) : S.an v x ∈ S.WT T ∧ (v ∉ T → S.an v x = 0) := by
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨l, hl, rfl⟩ := h
    rw [an_crw]
    refine ⟨list_sum_mem fun y hy => ?_, fun hv => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q.2, (anw_sub v T l hl q hq).1, rfl⟩)
    · have : anw v l = [] := List.eq_nil_iff_forall_not_mem.2 fun q hq => hv (anw_sub v T l hl q hq).2
      rw [this]; rfl
  | zero => simp
  | add a b _ _ ha hb => exact ⟨by rw [map_add]; exact Submodule.add_mem _ ha.1 hb.1, fun hv => by rw [map_add, ha.2 hv, hb.2 hv, add_zero]⟩
  | smul c a _ ha => exact ⟨by rw [map_smul]; exact Submodule.smul_mem _ c ha.1, fun hv => by rw [map_smul, ha.2 hv, smul_zero]⟩

/-- a word of annihilation operators -/
def anws (S : Fock F ι) : List ι → F → F
  | [], x => x
  | v :: l, x => S.an v (anws S l x)

lemma anws_WT (S : Fock F ι) (T : Set ι) {x : F} (h : x ∈ S.WT T) : ∀ d : List ι, S.anws d x ∈ S.WT T ∧ ((∃ v ∈ d, v ∉ T) → S.anws d x = 0)
  | [] => ⟨h, by simp⟩
  | v :: d => by
    obtain ⟨h1, h2⟩ := anws_WT S T h d
    refine ⟨(S.an_WT T v h1).1, ?_⟩
    rintro ⟨w, hw, hT⟩
    rcases List.mem_cons.1 hw with rfl | hw
    · exact (S.an_WT T w h1).2 hT
    · change S.an v (S.anws d x) = 0
      rw [h2 ⟨w, hw, hT⟩, map_zero]

/-- **The zero rule of the labels**: a normal-ordered word `c† … d …` between a bra with orbitals in `T` and a ket with
orbitals in `T'` vanishes unless every created orbital is in `T` and every annihilated one in `T'`. (`c` from the left.) -/
theorem word_zero (S : Fock F ι) {T T' : Set ι} {x y : F} (hx : x ∈ S.WT T) (hy : y ∈ S.WT T') (c d : List ι)
    (h : (∃ u ∈ c, u ∉ T) ∨ ∃ v ∈ d, v ∉ T') : ⟪x, c.foldr (fun u z => S.cr u z) (S.anws d y)⟫_ℂ = 0 := by
  have e : ∀ (c : List ι) (x z : F), ⟪x, c.foldr (fun u z => S.cr u z) z⟫_ℂ = ⟪S.anws c.reverse x, z⟫_ℂ := by
    intro c
    induction c with
    | nil => intro x z; rfl
    | cons u c ih =>
      intro x z
      have a : ∀ (l : List ι) (x : F), S.anws (l ++ [u]) x = S.anws l (S.an u x) := by
        intro l; induction l with
        | nil => intro x; rfl
        | cons v l ih => intro x; simp only [List.cons_append, anws, ih]
      rw [List.foldr_cons, ← inner_conj_symm, S.adj, inner_conj_symm, ih, List.reverse_cons, a]
  rcases h with ⟨u, hu, hT⟩ | h
  · rw [e, (S.anws_WT T hx c.reverse).2 ⟨u, List.mem_reverse.2 hu, hT⟩, inner_zero_left]
  · rw [(S.anws_WT T' hy d).2 h, e, inner_zero_right]

variable {P Q : Type*} [DecidableEq P] [DecidableEq Q]
lemma cr_WT (S : Fock F ι) {T : Set ι} {X : Alg ι} (hX : X ∈ Algebra.adjoin ℂ (cre '' T)) : ∀ {x : F}, x ∈ S.WT T → S.ev X x ∈ S.WT T := by
  induction hX using Algebra.adjoin_induction with
  | mem X h =>
    obtain ⟨u, hu, rfl⟩ := h
    intro x hx
    rw [ev_cre]
    have : S.WT T ≤ (S.WT T).comap (S.cr u) := by
      rw [WT, Submodule.span_le]; rintro _ ⟨l, hl, rfl⟩
      exact Submodule.subset_span ⟨u :: l, fun w hw => (List.mem_cons.1 hw).elim (fun e => e ▸ hu) (hl w), rfl⟩
    exact this hx
  | algebraMap c => intro x hx; rw [AlgHom.commutes]; exact Submodule.smul_mem _ c hx
  | add a b _ _ ha hb => intro x hx; rw [map_add]; exact Submodule.add_mem _ (ha hx) (hb hx)
  | mul a b _ _ ha hb => intro x hx; rw [map_mul]; exact ha (hb hx)

omit [DecidableEq P] [DecidableEq Q] in
lemma ren_adj (p : P) {X : Alg Q} (h : X ∈ Cr Q) {T : Set (P × Q)} (hT : ∀ q, (p, q) ∈ T) : ren (Prod.mk p) X ∈ Algebra.adjoin ℂ (cre '' T) := by
  have : (Cr Q).map (ren (Prod.mk p)) ≤ Algebra.adjoin ℂ (cre '' T) := by
    rw [Cr, AlgHom.map_adjoin]
    apply Algebra.adjoin_mono
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨(p, u), hT u, (ren_cre _ u).symm⟩
  exact this (Subalgebra.mem_map.2 ⟨X, h, rfl⟩)

/-- a CSF lives on its shells -/
lemma chain_WT (S : Fock F (P × Q)) {T : Set P} : ∀ {L : List (P × Step Q)}, AllCr L → (∀ x ∈ L, x.1 ∈ T) → ∀ g,
    S.st (chain L g) ∈ S.WT (Prod.fst ⁻¹' T) := by
  have key : ∀ {L : List (P × Step Q)}, AllCr L → (∀ x ∈ L, x.1 ∈ T) → ∀ g, chain L g ∈ Algebra.adjoin ℂ (cre '' (Prod.fst ⁻¹' T : Set (P × Q))) := by
    intro L
    induction L with
    | nil => intro _ _ g; simp only [chain]; split_ifs <;> simp
    | cons x l ih =>
      intro h hT g
      obtain ⟨p, s⟩ := x
      simp only [chain]
      refine Subalgebra.sum_mem _ fun i hi => Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (Subalgebra.mul_mem _ ?_ ?_) _
      · exact ren_adj p (h _ List.mem_cons_self i (Finset.mem_range.1 hi)) fun q => hT _ List.mem_cons_self
      · exact ih h.tail (fun y hy => hT y (List.mem_cons_of_mem _ hy)) j
  intro L h hT g
  exact S.cr_WT (key h hT g) (Submodule.subset_span ⟨[], by simp, rfl⟩)
end Zero
end Fock

/-! ### C. The pattern as data -/
namespace Pat
variable {E E' σ : Type*} [DecidableEq E] [DecidableEq E']

/-- The pattern of a pair: the states of the shells of bra and ket in their order, and the table of coincidences. -/
def pat (A B : List (E × σ)) : List σ × List σ × List (List Bool) :=
  (A.map Prod.snd, B.map Prod.snd, A.map fun x => B.map fun y => decide (x.1 = y.1))

omit [DecidableEq E] in
lemma exists_ofFn (l : List (E × σ)) : ∃ (n : ℕ) (p : Fin n → E) (s : Fin n → σ), l = List.ofFn fun i => (p i, s i) :=
  ⟨l.length, fun i => l[i].1, fun i => l[i].2, by simp [List.ofFn_getElem]⟩

/-- **Equal patterns are the hypothesis of `same_pattern`**: the shells of each CSF are different. -/
theorem pat_sound {A B : List (E × σ)} {A' B' : List (E' × σ)} (h : pat A B = pat A' B')
    (nA : (A.map Prod.fst).Nodup) (nB : (B.map Prod.fst).Nodup) (nA' : (A'.map Prod.fst).Nodup) (nB' : (B'.map Prod.fst).Nodup) :
    ∃ (r s : ℕ) (a : Fin r → σ) (b : Fin s → σ) (p : Fin r ⊕ Fin s → E) (p' : Fin r ⊕ Fin s → E'),
      (∀ x y, p x = p y ↔ p' x = p' y) ∧
      A = List.ofFn (fun i => (p (.inl i), a i)) ∧ B = List.ofFn (fun j => (p (.inr j), b j)) ∧
      A' = List.ofFn (fun i => (p' (.inl i), a i)) ∧ B' = List.ofFn (fun j => (p' (.inr j), b j)) := by
  obtain ⟨r, p, a, rfl⟩ := exists_ofFn A
  obtain ⟨s, q, b, rfl⟩ := exists_ofFn B
  obtain ⟨r', p', a', rfl⟩ := exists_ofFn A'
  obtain ⟨s', q', b', rfl⟩ := exists_ofFn B'
  simp only [pat, Prod.mk.injEq, List.map_ofFn] at h nA nB nA' nB'
  obtain ⟨h1, h2, h3⟩ := h
  have l1 : r = r' := by simpa using congrArg List.length h1
  have l2 : s = s' := by simpa using congrArg List.length h2
  subst l1 l2
  have e1 : a = a' := List.ofFn_injective h1
  have e2 : b = b' := List.ofFn_injective h2
  subst e1 e2
  have e3 : ∀ i j, p i = q j ↔ p' i = q' j := fun i j => by
    have t := congrFun (List.ofFn_injective h3) i
    have t' := congrFun (List.ofFn_injective t) j
    simpa using t'
  have i1 := List.nodup_ofFn.1 nA; have i2 := List.nodup_ofFn.1 nB
  have i3 := List.nodup_ofFn.1 nA'; have i4 := List.nodup_ofFn.1 nB'
  refine ⟨r, s, a, b, Sum.elim p q, Sum.elim p' q', ?_, rfl, rfl, rfl, rfl⟩
  rintro (i | i) (j | j)
  · exact ⟨fun e => by rw [i1 e], fun e => by rw [i3 e]⟩
  · exact e3 i j
  · exact ⟨fun e => ((e3 j i).1 e.symm).symm, fun e => ((e3 j i).2 e.symm).symm⟩
  · exact ⟨fun e => by rw [i2 e], fun e => by rw [i4 e]⟩

/-! ### D. How many symbolic shells are enough -/

omit [DecidableEq E] in
/-- **`N` shells of every kind are enough**, if no kind has more than `N` positions; the shells are grouped by kind
(`κ` monotone). The order of all positions is kept, so also their coincidences. -/
theorem small_space {X Γ : Type*} [Fintype X] [LinearOrder E] [LinearOrder Γ] (κ : E → Γ) (hκ : Monotone κ) (p : X → E) (N : ℕ)
    (hN : ∀ γ, (Finset.univ.filter fun x => κ (p x) = γ).card ≤ N) :
    ∃ p' : X → Γ ×ₗ Fin N, (∀ x, (ofLex (p' x)).1 = κ (p x)) ∧ ∀ x y, p x < p y ↔ p' x < p' y := by
  let R : X → Finset X := fun x => Finset.univ.filter fun y => κ (p y) = κ (p x) ∧ p y < p x
  have hR : ∀ x, (R x).card < N := fun x => lt_of_lt_of_le (Finset.card_lt_card (by
    refine ⟨fun y hy => ?_, fun h => ?_⟩
    · simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy.1
    · have := h (show x ∈ Finset.univ.filter fun y => κ (p y) = κ (p x) by simp)
      simp [R] at this)) (hN (κ (p x)))
  have mono : ∀ x y, p x < p y → toLex (κ (p x), (⟨_, hR x⟩ : Fin N)) < toLex (κ (p y), (⟨_, hR y⟩ : Fin N)) := by
    intro x y h
    rcases (hκ h.le).lt_or_eq with h1 | h1
    · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h1)
    · refine Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨h1, Fin.mk_lt_mk.2 (Finset.card_lt_card ⟨fun z hz => ?_, fun hs => ?_⟩)⟩)
      · simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact ⟨hz.1.trans h1, hz.2.trans h⟩
      · have := hs (show x ∈ R y by simp [R, h, h1])
        simp [R] at this
  refine ⟨fun x => toLex (κ (p x), ⟨_, hR x⟩), fun x => rfl, fun x y => ⟨mono x y, fun h => ?_⟩⟩
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with h1 | h1
  · exact lt_asymm h (mono y x h1)
  · have : R y = R x := by simp only [R, h1]
    simp only [h1, this] at h
    exact lt_irrefl _ h

/-! ### E. The 21 symbolic matrices of Liu and Yoshimine (`C1`) -/

/-- The external shells of `C1` over `n` orbitals, at most two electrons, highest first; `true`: doubly occupied. -/
def confs (n : ℕ) : List (List (Fin n × Bool)) :=
  [[]] ++ (List.finRange n).map (fun a => [(a, false)]) ++ (List.finRange n).map (fun a => [(a, true)]) ++
    (List.finRange n).flatMap fun a => ((List.finRange n).filter (· < a)).map fun b => [(a, false), (b, false)]

/-- The patterns over `n` orbitals, bra and ket not distinguished. -/
def pats (n : ℕ) : List (Sym2 (List Bool × List Bool × List (List Bool))) :=
  ((confs n).flatMap fun A => (confs n).map fun B => s(pat A B, pat B A)).dedup

/-- The same with bra and ket distinguished. -/
def pats2 (n : ℕ) : List (List Bool × List Bool × List (List Bool)) :=
  ((confs n).flatMap fun A => (confs n).map fun B => pat A B).dedup

theorem ly_21 : (pats 4).length = 21 := by decide +kernel
theorem ly_3 : (pats 3).length = 20 := by decide +kernel
theorem ly_ord : (pats2 4).length = 33 := by decide +kernel

/-- an external configuration of `C1` -/
def IsConf [LinearOrder E] (A : List (E × Bool)) : Prop :=
  (A.Pairwise fun a b => b.1 < a.1) ∧ (A.map fun x => if x.2 then 2 else 1).sum ≤ 2

lemma mem_confs {n : ℕ} : ∀ {A : List (Fin n × Bool)}, IsConf A → A ∈ confs n
  | [], _ => by simp [confs]
  | [(a, b)], _ => by cases b <;> simp [confs]
  | [(a, x), (b, y)], h => by
    have h1 : b < a := by simpa using h.1
    have h2 := h.2
    cases x <;> cases y <;> simp at h2
    simp [confs, h1]
  | (a, x) :: (b, y) :: (c, z) :: l, h => by
    have h2 := h.2
    cases x <;> cases y <;> cases z <;> simp at h2 <;> omega

/-- **Completeness**: whatever the number of external orbitals, every pair has one of the 21 patterns. -/
theorem ly_complete [LinearOrder E] {A B : List (E × Bool)} (hA : IsConf A) (hB : IsConf B) :
    s(pat A B, pat B A) ∈ pats 4 := by
  have len : ∀ {A : List (E × Bool)}, IsConf A → A.length ≤ 2 := by
    intro A h
    refine le_trans ?_ h.2
    clear h
    induction A with
    | nil => simp
    | cons x l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; split_ifs <;> omega
  obtain ⟨p', -, h⟩ := small_space (fun _ : E => ()) (fun _ _ _ => le_rfl)
    (Sum.elim (fun i : Fin A.length => A[i].1) (fun j : Fin B.length => B[j].1)) 4 (fun _ => by
      refine (Finset.card_le_univ _).trans ?_
      have := len hA; have := len hB
      simp; omega)
  let p : Fin A.length ⊕ Fin B.length → Fin 4 := fun x => (ofLex (p' x)).2
  have hp : ∀ x y, Sum.elim (fun i : Fin A.length => A[i].1) (fun j : Fin B.length => B[j].1) x <
      Sum.elim (fun i : Fin A.length => A[i].1) (fun j : Fin B.length => B[j].1) y ↔ p x < p y := fun x y => by
    rw [h, ← toLex_ofLex (p' x), ← toLex_ofLex (p' y), Prod.Lex.toLex_lt_toLex]; simp [p]
  have hq : ∀ x y, Sum.elim (fun i : Fin A.length => A[i].1) (fun j : Fin B.length => B[j].1) x =
      Sum.elim (fun i : Fin A.length => A[i].1) (fun j : Fin B.length => B[j].1) y ↔ p x = p y := fun x y => by
    have a := hp x y; have b := hp y x
    constructor <;> intro e <;> refine le_antisymm (not_lt.1 ?_) (not_lt.1 ?_) <;> simp_all
  let A' : List (Fin 4 × Bool) := List.ofFn fun i : Fin A.length => (p (.inl i), A[i].2)
  let B' : List (Fin 4 × Bool) := List.ofFn fun i : Fin B.length => (p (.inr i), B[i].2)
  have eA : pat A B = pat A' B' := by
    simp only [pat, A', B', Prod.mk.injEq]
    refine ⟨List.ext_getElem (by simp) (by simp), List.ext_getElem (by simp) (by simp), List.ext_getElem (by simp) fun i h1 h2 => ?_⟩
    refine List.ext_getElem (by simp) fun j h3 h4 => ?_
    have := hq (.inl ⟨i, by simpa using h1⟩) (.inr ⟨j, by simpa using h3⟩)
    simpa using this
  have eB : pat B A = pat B' A' := by
    simp only [pat, A', B', Prod.mk.injEq]
    refine ⟨List.ext_getElem (by simp) (by simp), List.ext_getElem (by simp) (by simp), List.ext_getElem (by simp) fun i h1 h2 => ?_⟩
    refine List.ext_getElem (by simp) fun j h3 h4 => ?_
    have := hq (.inr ⟨i, by simpa using h1⟩) (.inl ⟨j, by simpa using h3⟩)
    simpa using this
  have cA : IsConf A' := by
    refine ⟨List.pairwise_ofFn.2 fun i j hij => (hp (.inl j) (.inl i)).1 (List.pairwise_iff_getElem.1 hA.1 i j i.2 j.2 hij), ?_⟩
    have : A'.map Prod.snd = A.map Prod.snd := List.ext_getElem (by simp [A']) (by simp [A'])
    have t := congrArg (fun l => (l.map fun x : Bool => if x then 2 else 1).sum) this
    simp only [List.map_map] at t
    exact t.trans_le hA.2
  have cB : IsConf B' := by
    refine ⟨List.pairwise_ofFn.2 fun i j hij => (hp (.inr j) (.inr i)).1 (List.pairwise_iff_getElem.1 hB.1 i j i.2 j.2 hij), ?_⟩
    have : B'.map Prod.snd = B.map Prod.snd := List.ext_getElem (by simp [B']) (by simp [B'])
    have t := congrArg (fun l => (l.map fun x : Bool => if x then 2 else 1).sum) this
    simp only [List.map_map] at t
    exact t.trans_le hB.2
  rw [eA, eB, pats, List.mem_dedup]
  exact List.mem_flatMap.2 ⟨A', mem_confs cA, List.mem_map.2 ⟨B', mem_confs cB, rfl⟩⟩
end Pat
end CfpCar
