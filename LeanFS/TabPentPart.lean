import LeanFS.PentPart
import LeanFS.TabPent

/-!
# The pentagon of a certified table that is cut off

As `TabPent`, for a table that lists its 6-Γ blocks `(a b c d)` only for labels in a range `inn` (the linear groups:
`Λ ≤ 4`, `Ω ≤ 7/2`; the intermediate labels of a block may lie outside).

* `Tab.sixD s a b c d` : the kernel check that the block `(a b c d)` recouples; `Tab.sixAt` is its soundness.
* `PentIn inn s G` : the pentagon equation for all labels and trees such that the labels of every block in it lie in
  the range. **`Tab.pentagonIn`** derives it from `orthOK` and the checks `sixD` of the range.
-/

open Matrix PentMat TabCertQ

namespace TabPent

/-- **The pentagon equation within the range `inn`**: the five outer labels and all labels that join two blocks (`x`,
`y`, every `f`, every `g'` and every `h'` of the trees) lie in the range. -/
def PentIn {K : Type*} [CommRing K] {C : Type*} [Fintype C] {M : C → C → C → Type*} [∀ x y z, Fintype (M x y z)]
    (inn : C → Prop) (s : K) (G : ∀ a b c d : C, Matrix (Lx M a b c d) (Rx M a b c d) K) : Prop :=
  ∀ (a b c d e x : C) (r : M a b x) (y : C) (i : M x c y) (q : M y d e)
    (h : C) (r1 : M c d h) (g : C) (r2 : M b h g) (q2 : M a g e),
    inn a → inn b → inn c → inn d → inn e → inn x → inn y → (∀ f, M b c f → M a f y → inn f) →
    (∀ f g', M b c f → M f d g' → M a g' e → inn g') → (∀ h', M c d h' → M x h' e → inn h') →
    s * ∑ q1 : M x h e, G x c d e ⟨y, i, q⟩ ⟨h, r1, q1⟩ * G a b h e ⟨x, r, q1⟩ ⟨g, r2, q2⟩ =
      ∑ f : C, ∑ rf : M b c f, ∑ ry : M a f y, ∑ rg : M f d g,
        G a b c y ⟨x, r, i⟩ ⟨f, rf, ry⟩ * G a f d e ⟨y, ry, q⟩ ⟨g, rg, q2⟩ * G b c d g ⟨f, rf, rg⟩ ⟨h, r1, r2⟩

theorem pentIn_of {K : Type*} [CommRing K] {C : Type*} [Fintype C] [DecidableEq C] {V : C → Type*}
    [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)] {M : C → C → C → Type*} [∀ x y z, Fintype (M x y z)]
    [∀ x y z, DecidableEq (M x y z)] (B : ∀ x y z, M x y z → Matrix (V x × V y) (V z) K)
    (Bd : ∀ x y z, M x y z → Matrix (V z) (V x × V y) K) {s : K}
    {G : ∀ a b c d : C, Matrix (Lx M a b c d) (Rx M a b c d) K} {inn : C → Prop}
    (hG : ∀ a b c d, inn a → inn b → inn c → inn d → SixAt B s G a b c d) (ho : Orth B Bd s)
    (hK : Canc6 s) (v : ∀ x, V x) : PentIn inn s G :=
  fun a b c d e x r y i q h r1 g r2 q2 ha hb hc hd he hx hy hf hg hh =>
    pentagonAt B a b c d e Bd ho.1 ho.2 hK (v e) x r y i q h r1 g r2 q2 (hG _ _ _ _ ha hb hc hy)
      (fun f rf ry => hG _ _ _ _ ha (hf f rf ry) hd he)
      (fun f g' rf rg q' => hG _ _ _ _ hb hc hd (hg f g' rf rg q')) (hG _ _ _ _ hx hc hd he)
      (fun h' r' q' => hG _ _ _ _ ha hb (hh h' r' q') he)

namespace Tab

variable (T : Tab)

/-- The rows `x` of `orthOK`. -/
def orthRow (s : ℤ) (x : T.L) : Bool :=
  allF T.n fun y => allF T.n fun z => allF T.n fun z' =>
    allF (T.mult x y z) fun r => allF (T.mult x y z') fun r' =>
      allF (T.dim z) fun q => allF (T.dim z') fun q' =>
        OQ.eq (sumV (T.dim x) fun i => sumV (T.dim y) fun j =>
            OQ.mul (T.ce x y z r i j q) (cjV (T.ce x y z' r' i j q')))
          (if z = z' ∧ r.val = r'.val ∧ q.val = q'.val then OQ.lit (s ^ 2) else V.z)

theorem orthOK_of_rows {T : Tab} {s : ℤ} (h : ∀ x, T.orthRow s x = true) : T.orthOK s = true := allF_of_forall h

/-- The recoupling `s L i = ∑ j, G i j • R j` of the block `(a b c d)`, entry by entry. -/
def sixD (s : ℤ) (a b c d : T.L) : Bool :=
  allF T.n fun e =>
    allF (T.mult a b e) fun k1 => allF (T.mult e c d) fun k2 =>
      allF (T.dim a) fun u => allF (T.dim b) fun v => allF (T.dim c) fun w => allF (T.dim d) fun t =>
        OQ.eq (scV s (T.tL a b c d e k1 k2 u v w t))
          (sumV T.n fun f => sumV (T.mult b c f) fun k3 => sumV (T.mult a f d) fun k4 =>
            OQ.mul (T.six a b c d (T.posL a b c d e k1 k2) (T.posR a b c d f k3 k4))
              (T.tR a b c d f k3 k4 u v w t))

/-- The check for `a b c` and all `d` of the range. -/
def sixIn (s : ℤ) (inn : ℕ → Bool) (a b c : T.L) : Bool :=
  allF T.n fun d => if inn d = true then T.sixD s a b c d else true

variable {T}

theorem sixAt {s : ℤ} {a b c d : T.L} (h : T.sixD s a b c d = true) : SixAt T.B (s : Zq) T.G a b c d := by
  intro i
  obtain ⟨e, k1, k2⟩ := i
  refine Matrix.ext fun p t => ?_
  obtain ⟨⟨u, v⟩, w⟩ := p
  have h0 := dq_eq.1 (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound
    h e) k1) k2) u) v) w) t)
  rw [dq_sc, dq_sumV] at h0
  simp only [dq_sumV, dq_mul] at h0
  rw [Matrix.smul_apply, ltr_apply, Matrix.sum_apply, Fintype.sum_sigma]
  dsimp only
  rw [smul_eq_mul, ← zsmul_eq_mul, h0]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k3 _ => Finset.sum_congr rfl fun k4 _ => ?_
  rw [Matrix.smul_apply, rtr'_apply, smul_eq_mul, G]

variable (T)

/-- The pentagon equation of the table `T` with scale `s` within the range `inn`. -/
def PentR (s : ℤ) (inn : ℕ → Bool) : Prop := PentIn (fun x : T.L => inn x = true) (s : Zq) T.G

variable {T}

/-- **The pentagon of a certified table that is cut off.** -/
theorem pentagonIn {s : ℤ} {inn : ℕ → Bool} (hs : s ≠ 0) (hdim : ∀ x : T.L, 0 < T.dim x) (ho : T.orthOK s = true)
    (h6 : ∀ a b c : T.L, inn a = true → inn b = true → inn c = true → T.sixIn s inn a b c = true) : T.PentR s inn :=
  pentIn_of T.B T.Bd (fun a b c d ha hb hc hd => sixAt (by
    have h := allF_sound (h6 a b c ha hb hc) d
    rwa [ite_eq_left hd] at h)) (orth ho) (cancel6 hs) fun e => ⟨0, hdim e⟩

end Tab

end TabPent
