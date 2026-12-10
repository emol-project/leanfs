import LeanFS.AbelPG
import LeanFS.TabCertQ

/-!
# Certified tables of the cyclic groups, for every order

The tables of `C₅`, `C₅ₕ`, `S₈`, … and of their double groups: the group is cyclic of order `N`, every irrep is
one-dimensional, and every coupling and every 6-Γ of the table is `1`. `AbelPG` proves for every `N` that this is right:
the channels `χ_k` of `Z_N` with the couplings `z ⊗ w ↦ z w`. What is left of a table is which label is which `χ_k`, and
which label is the product of two.

* `CycTab` : the weights `w` of the labels and the label `z x y` of the coupling `x ⊗ y`; `ok` : the finite check.
* **`cert`** : the irreps of the table are all the channels of `Z_N`, once each (`AbelPG.distinct`: irreducible and
  pairwise inequivalent); `z x y` is the channel of `x ⊗ y`; the two trees of three labels end in the same label, and
  the recoupling number between them is `1`.
-/

namespace TabCyc

open TabCertQ

/-- A table of a cyclic group of order `N`. -/
structure CycTab (N : ℕ) where
  /-- the weights of the labels -/
  w : Fin N → ℕ
  /-- the coupling `x ⊗ y → z x y` -/
  z : Fin N → Fin N → Fin N

variable {N : ℕ}

/-- The check: the weights are distinct modulo `N`, and add up. -/
def CycTab.ok (T : CycTab N) : Bool :=
  allF N (fun x => allF N fun y => decide (x = y) || decide (T.w x % N ≠ T.w y % N)) &&
    allF N fun x => allF N fun y => decide (T.w (T.z x y) % N = (T.w x + T.w y) % N)

variable [NeZero N] (T : CycTab N)

/-- The channel of `Z_N` of a label. -/
def CycTab.ch (x : Fin N) : ZMod N := (T.w x : ZMod N)

/-- **What is certified of a table**: its irreps are all the channels of `Z_N`, once each, irreducible and pairwise
inequivalent; `z x y` is the channel of `x ⊗ y`; the trees `(ab)c` and `a(bc)` end in the same label, and the recoupling
number between them is `1`. -/
def CycTab.Cert : Prop := Function.Bijective T.ch ∧ Corep.Distinct (fun x => AbelPG.chi N (T.ch x)) ∧
    (∀ x y, T.ch (T.z x y) = T.ch x + T.ch y) ∧
    (∀ a b c, T.z (T.z a b) c = T.z a (T.z b c)) ∧
    ∀ {a b c : Fin N} (p₁ : AbelPG.L N (T.ch a) (T.ch b) (T.ch (T.z a b)))
      (q : AbelPG.L N (T.ch (T.z a b)) (T.ch c) (T.ch (T.z (T.z a b) c)))
      (p₀ : AbelPG.L N (T.ch b) (T.ch c) (T.ch (T.z b c)))
      (p : AbelPG.L N (T.ch a) (T.ch (T.z b c)) (T.ch (T.z (T.z a b) c))),
      (AbelPG.csysZ N).IsRecL p₁ q p₀ p 1

/-- **A checked table is right.** -/
theorem cert (h : T.ok = true) : T.Cert := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  have inj : Function.Injective T.ch := fun x y e => by
    rcases Bool.or_eq_true_iff.1 (allF_sound (allF_sound h1 x) y) with q | q
    · exact of_decide_eq_true q
    · exact absurd ((ZMod.natCast_eq_natCast_iff' _ _ _).1 e) (of_decide_eq_true q)
  have add : ∀ x y, T.ch (T.z x y) = T.ch x + T.ch y := fun x y => by
    have := (ZMod.natCast_eq_natCast_iff' _ _ N).2 (of_decide_eq_true (allF_sound (allF_sound h2 x) y))
    rw [CycTab.ch, this, Nat.cast_add]
    rfl
  refine ⟨(Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by rw [Fintype.card_fin, ZMod.card]⟩,
    ⟨fun x => (AbelPG.distinct N).1 _, fun x y hxy => (AbelPG.distinct N).2 _ _ fun e => hxy (inj e)⟩, add,
    fun a b c => inj ?_, fun p₁ q p₀ p => AbelPG.recL_one N p₁ q p₀ p⟩
  rw [add, add, add, add, add_assoc]

end TabCyc
