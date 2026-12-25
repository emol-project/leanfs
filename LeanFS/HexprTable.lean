import LeanFS.HexprChainRep

/-!
# The rows of hexpr's chain table as identities of operators (stage H5)

hexpr reduces the two-electron spin tensors `O^{(k₁k₂)K}(ijkl) = a†_i a†_k ã_l ã_j`, with `(i j)` coupled to `k₁`,
`(k l)` to `k₂` and these to `K`, by a table: each is a combination of chains, `∑_c coef_c (chain c)`.
* `embAt` : `a†` and `ã` of the orbital `p` among `m + 1` orbitals (`embT`, `embL`); `rep_embAt`.
* `U4`, `shuf`, `rep_target` : the product of four such operators with the couplings above.
* `tgtBlk` : **the operator `O^{(k₁k₂)K}(ijkl)`** on `m + 1` orbitals; `rhsBlk` : **the combination of chains** of a row
  (`chainBlk`: the operator of a chain, as in `reduce_correct`).
* `Row.check`, `Row.sound` : **if the check of a row succeeds, the row is an identity of operators**,
  `tgtBlk = rhsBlk`, on the whole Fock space of the `m + 1` orbitals.
-/

open TensorProduct exteriorPower Corep

namespace Hexpr

open Su2Corep Su2Coupling RacahGeneral

/-! ### `a†` and `ã` of one orbital among many -/

/-- An operator `X` of the orbital `p` (of parity `pX`) on `m + 1` orbitals; the orbitals are counted from `0`, the
lowest. -/
noncomputable def embAt (X : Blk (V 1) (V 1)) (pX p : ℕ) : ∀ m, Blk (V 1) (Sys.Sp (V 1) m)
  | 0 => X
  | m + 1 => if p = m + 1 then embT (F := Sys.Sp (V 1) m) X else embL (E := V 1) pX (embAt X pX p m)

noncomputable def embM (f : Fin 2 → St → List (St × Q4)) (pX p : ℕ) :
    ∀ m, Fin 2 → (fbS m).S → List ((fbS m).S × Q4)
  | 0 => f
  | m + 1 => if p = m + 1 then fun q (s : St × (fbS m).S) => (f q s.1).map fun x => ((x.1, s.2), x.2)
    else fun q (s : St × (fbS m).S) =>
      (embM f pX p m q s.2).map fun x => ((s.1, x.1), (Q4.ofQ ((-1) ^ (pX * cnt1 s.1))).mul x.2)

theorem rep_embAt {X : Blk (V 1) (V 1)} {f : Fin 2 → St → List (St × Q4)} (hX : Rep FB1 X f) (pX p : ℕ) :
    ∀ m, Rep (fbS m) (embAt X pX p m) (embM f pX p m)
  | 0 => hX
  | m + 1 => by
    by_cases hp : p = m + 1
    · subst hp
      simp only [embAt, embM, ↓reduceIte]
      exact rep_embT (BE := FB1) (BF := fbS m) hX
    · simp only [embAt, embM, hp, ↓reduceIte]
      exact rep_embL (BE := FB1) (BF := fbS m) (rep_embAt hX pX p m) pX

/-! ### The product of four operators -/

/-- `(i ⊗ j) ⊗ (k ⊗ l) ↦ i ⊗ (k ⊗ (l ⊗ j))`: the order of the operators `a†_i a†_k ã_l ã_j`. -/
noncomputable def shuf : (V 1 ⊗[ℂ] V 1) ⊗[ℂ] (V 1 ⊗[ℂ] V 1) →ₗ[ℂ] V 1 ⊗[ℂ] (V 1 ⊗[ℂ] (V 1 ⊗[ℂ] V 1)) :=
  ((TensorProduct.comm ℂ (V 1) (V 1)).toLinearMap.lTensor (V 1)).lTensor (V 1) ∘ₗ
    (TensorProduct.assoc ℂ (V 1) (V 1) (V 1 ⊗[ℂ] V 1)).toLinearMap ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℂ (V 1) (V 1) (V 1) (V 1)).toLinearMap

lemma shuf_tmul (i j k l : V 1) : shuf ((i ⊗ₜ j) ⊗ₜ (k ⊗ₜ l)) = i ⊗ₜ (k ⊗ₜ (l ⊗ₜ j)) := by
  simp [shuf]

section Target

variable {F : Type} [AddCommGroup F] [Module ℂ F] {B : FB F}

/-- The product `C_i C_k A_l A_j` with all its components. -/
noncomputable def U4 (Ci Ck Al Aj : Blk (V 1) F) : Blk (V 1 ⊗[ℂ] (V 1 ⊗[ℂ] (V 1 ⊗[ℂ] V 1))) F :=
  compBlk Ci (compBlk Ck (compBlk Al Aj (-1)) (-2)) (-1)

lemma U4_apply {Ci Ck Al Aj : Blk (V 1) F} {fi fk fl fj : Fin 2 → B.S → List (B.S × Q4)} (hi : Rep B Ci fi)
    (hk : Rep B Ck fk) (hl : Rep B Al fl) (hj : Rep B Aj fj) (i k l j : Fin 2) (s : B.S) (l' : ℕ) :
    U4 Ci Ck Al Aj (B.cnt s) l' ((vk 1 i ⊗ₜ (vk 1 k ⊗ₜ (vk 1 l ⊗ₜ vk 1 j))) ⊗ₜ B.vec s) =
      B.sem l' (app B.cnt fi i ((B.cnt s : ℤ) + -1).toNat (app B.cnt fk k ((B.cnt s : ℤ) + -2).toNat
        (app B.cnt fl l ((B.cnt s : ℤ) + -1).toNat (fj j s)))) := by
  rw [U4, compBlk_tmul, compBlk_tmul, compBlk_tmul, hj j s, hl.app, hk.app, hi.app]

/-- The lists of the product of four operators with the couplings `(i j) → k₁`, `(k l) → k₂`, `(k₁ k₂) → K`. -/
def tgtM {S : Type} (cnt : S → ℕ) {K k1 k2 : ℕ} (cK : Fin (K + 1) → Fin (k1 + 1) → Fin (k2 + 1) → Q4)
    (c1 : Fin (k1 + 1) → Fin 2 → Fin 2 → Q4) (c2 : Fin (k2 + 1) → Fin 2 → Fin 2 → Q4)
    (fi fk fl fj : Fin 2 → S → List (S × Q4)) (q : Fin (K + 1)) (s : S) : List (S × Q4) :=
  (List.finRange (k1 + 1)).flatMap fun m1 => (List.finRange (k2 + 1)).flatMap fun m2 =>
    if cK q m1 m2 = Q4.zero then [] else
      (List.finRange 2).flatMap fun i => (List.finRange 2).flatMap fun j =>
        if c1 m1 i j = Q4.zero then [] else
          (List.finRange 2).flatMap fun k => (List.finRange 2).flatMap fun l =>
            if c2 m2 k l = Q4.zero then [] else
              scaleL ((cK q m1 m2).mul ((c1 m1 i j).mul (c2 m2 k l)))
                (app cnt fi i ((cnt s : ℤ) + -1).toNat (app cnt fk k ((cnt s : ℤ) + -2).toNat
                  (app cnt fl l ((cnt s : ℤ) + -1).toNat (fj j s))))

theorem rep_target {Ci Ck Al Aj : Blk (V 1) F} {fi fk fl fj : Fin 2 → B.S → List (B.S × Q4)} (hi : Rep B Ci fi)
    (hk : Rep B Ck fk) (hl : Rep B Al fl) (hj : Rep B Aj fj) {K k1 k2 : ℕ} {bK : V K →ₗ[ℂ] V k1 ⊗[ℂ] V k2}
    {b1 : V k1 →ₗ[ℂ] V 1 ⊗[ℂ] V 1} {b2 : V k2 →ₗ[ℂ] V 1 ⊗[ℂ] V 1}
    {cK : Fin (K + 1) → Fin (k1 + 1) → Fin (k2 + 1) → Q4} {c1 : Fin (k1 + 1) → Fin 2 → Fin 2 → Q4}
    {c2 : Fin (k2 + 1) → Fin 2 → Fin 2 → Q4} (hK : IsCg bK cK) (h1 : IsCg b1 c1) (h2 : IsCg b2 c2) :
    Rep B (fun n n' => U4 Ci Ck Al Aj n n' ∘ₗ (shuf ∘ₗ TensorProduct.map b1 b2 ∘ₗ bK).rTensor _)
      (tgtM B.cnt cK c1 c2 fi fk fl fj) := fun q s l' => by
  -- the bilinear map `(x, y) ↦ U4 (shuf (x ⊗ y) ⊗ e_s)`
  let G : V 1 ⊗[ℂ] (V 1 ⊗[ℂ] (V 1 ⊗[ℂ] V 1)) →ₗ[ℂ] ⋀[ℂ]^l' F :=
    U4 Ci Ck Al Aj (B.cnt s) l' ∘ₗ (TensorProduct.mk ℂ _ _).flip (B.vec s)
  have hG : ∀ y, G y = U4 Ci Ck Al Aj (B.cnt s) l' (y ⊗ₜ B.vec s) := fun y => rfl
  clear_value G
  let H : V 1 ⊗[ℂ] V 1 →ₗ[ℂ] V 1 ⊗[ℂ] V 1 →ₗ[ℂ] ⋀[ℂ]^l' F := (TensorProduct.mk ℂ _ _).compr₂ (G ∘ₗ shuf)
  have hH : ∀ x y, H x y = G (shuf (x ⊗ₜ y)) := fun x y => rfl
  clear_value H
  have key : (U4 Ci Ck Al Aj (B.cnt s) l' ∘ₗ (shuf ∘ₗ TensorProduct.map b1 b2 ∘ₗ bK).rTensor _) (vk K q ⊗ₜ B.vec s) =
      ∑ m1, ∑ m2, (((cK q m1 m2).eval : ℝ) : ℂ) • ∑ i, ∑ j, (((c1 m1 i j).eval : ℝ) : ℂ) • ∑ k, ∑ l,
        (((c2 m2 k l).eval : ℝ) : ℂ) • B.sem l' (app B.cnt fi i ((B.cnt s : ℤ) + -1).toNat
          (app B.cnt fk k ((B.cnt s : ℤ) + -2).toNat (app B.cnt fl l ((B.cnt s : ℤ) + -1).toNat (fj j s)))) := by
    rw [LinearMap.comp_apply, LinearMap.rTensor_tmul, ← hG, LinearMap.comp_apply, LinearMap.comp_apply, hK q]
    simp only [map_sum, map_smul, TensorProduct.map_tmul]
    refine Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun m2 _ => ?_
    congr 1
    rw [← hH, h1 m1]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [h2 m2]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hH, shuf_tmul, hG, U4_apply hi hk hl hj]
  refine key.trans ?_
  rw [tgtM, FB.sem_finRange]
  refine Finset.sum_congr rfl fun m1 _ => ?_
  rw [FB.sem_finRange]
  refine Finset.sum_congr rfl fun m2 _ => ?_
  split_ifs with hz
  · rw [hz]
    simp
  rw [FB.sem_finRange, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FB.sem_finRange, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hz1
  · rw [hz1]
    simp
  rw [FB.sem_finRange, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [FB.sem_finRange, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hz2
  · rw [hz2]
    simp
  rw [FB.sem_scale, Q4.eval_mul, Q4.eval_mul, smul_smul, smul_smul]
  push_cast
  congr 1
  ring

/-- A sum of multiples of operators. -/
lemma rep_listSum {n : ℕ} {ι : Type} (L : List ι) (O : ι → Blk (V n) F) (f : ι → Fin (n + 1) → B.S → List (B.S × Q4))
    (c : ι → Q4) (h : ∀ x ∈ L, Rep B (O x) (f x)) :
    Rep B (fun k k' => (L.map fun x => (((c x).eval : ℝ) : ℂ) • O x k k').sum)
      (fun q s => L.flatMap fun x => scaleL (c x) (f x q s)) := fun q s l' => by
  induction L with
  | nil => simp
  | cons x L ih =>
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    beta_reduce at ih' ⊢
    rw [List.map_cons, List.sum_cons, LinearMap.add_apply, LinearMap.smul_apply, List.flatMap_cons, FB.sem_append,
      FB.sem_scale, h x List.mem_cons_self q s l', ih']

lemma rep_castK {K K' : ℕ} (h : K' = K) {O : Blk (V K') F} {f : Fin (K' + 1) → B.S → List (B.S × Q4)}
    (hO : Rep B O f) : Rep B (h ▸ O) (fun q s => f (Fin.cast (by rw [h]) q) s) := by
  subst h
  exact hO

end Target

/-! ### The rows -/

/-- A chain from its lists: the operators of the orbitals `0, 1, …` (the identity above) and the ranks (doubled)
after the orbitals `1, 2, …` (`K` above). -/
def mkChain (ops : List Op) (ths : List ℕ) (K : ℕ) : Chain := ⟨fun j => ops.getD j .I, fun j => ths.getD j K⟩

lemma getD_ge {α : Type} (L : List α) (d : α) (j : ℕ) (h : L.length ≤ j) : L.getD j d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

lemma mkChain_ok {ops : List Op} {ths : List ℕ} {K m : ℕ} (hO : ops.length ≤ m + 1) (hT : ths.length ≤ m)
    (hK : (mkChain ops ths K).θ m = K)
    (h : ∀ j < m, IsTri ((mkChain ops ths K).op (j + 1)).rank ((mkChain ops ths K).θ j) ((mkChain ops ths K).θ (j + 1))) :
    (mkChain ops ths K).Ok := fun j => by
  by_cases hj : j < m
  · exact h j hj
  have hop : (mkChain ops ths K).op (j + 1) = .I := getD_ge _ _ _ (by omega)
  have h1 : (mkChain ops ths K).θ (j + 1) = K := getD_ge _ _ _ (by omega)
  have h0 : (mkChain ops ths K).θ j = K := by
    rcases Nat.lt_or_ge m j with h' | h'
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact getD_ge _ _ _ (by omega)
    · obtain rfl : j = m := by omega
      exact hK
  rw [hop, h1, h0]
  unfold IsTri
  simp only [Op.rank]
  omega

/-- **The operator of a chain** on `m + 1` orbitals, of rank `K/2` (zero if the chain is not one of that rank). -/
noncomputable def chainBlk (c : Chain) (m K : ℕ) : Blk (V K) (Sys.Sp (V 1) m) := by
  classical
  exact if h : c.Ok ∧ c.θ m = K then h.2 ▸ (sysU.towerOp (a := fun j => (c.op j).rank) (A := fun j => (c.op j).blk)
    (fun j => (c.op j).comm) (θ := c.θ) (B₀ := (c.op 0).blk) (c.op 0).comm (c.lab h.1) c.pB m).1 else 0

noncomputable def chainM (c : Chain) (m K : ℕ) (q : Fin (K + 1)) (s : (fbS m).S) : List ((fbS m).S × Q4) :=
  if h : c.θ m = K then c.model m (Fin.cast (by rw [h]) q) s else []

lemma rep_chainBlk (c : Chain) (m K : ℕ) (hok : c.Ok) (hθ : c.θ m = K) (hs : c.SqOk m) :
    Rep (fbS m) (chainBlk c m K) (chainM c m K) := by
  have h := rep_castK hθ (rep_chain c hok m hs)
  unfold chainBlk chainM
  rw [dite_eq_left ⟨hok, hθ⟩]
  simp only [dite_eq_left hθ]
  exact h

/-- **The two-electron spin tensor** `O^{(k₁k₂)K}(ijkl) = a†_i a†_k ã_l ã_j` on `m + 1` orbitals, `(i j)` coupled to
`k₁`, `(k l)` to `k₂`, these to `K` (all doubled), with the unitary couplings. -/
noncomputable def tgtBlk (m k1 k2 K i j k l : ℕ) : Blk (V K) (Sys.Sp (V 1) m) :=
  if h : IsTri 1 1 k1 ∧ IsTri 1 1 k2 ∧ IsTri k1 k2 K then fun n n' =>
    U4 (embAt Cb 1 i m) (embAt Cb 1 k m) (embAt At 1 l m) (embAt At 1 j m) n n' ∘ₗ
      (shuf ∘ₗ TensorProduct.map ((sysU.coup 1 1).b k1 (labOfIsTri h.1)) ((sysU.coup 1 1).b k2 (labOfIsTri h.2.1)) ∘ₗ
        (sysU.coup k1 k2).b K (labOfIsTri h.2.2)).rTensor _
  else 0

/-- A row of the table: the orbitals, the ranks (doubled), the places of `i, j, k, l`, and the chains with their
coefficients `sgn √(num/den)`. -/
structure Row where
  m : ℕ
  k1 : ℕ
  k2 : ℕ
  K : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  chs : List ((ℤ × ℕ × ℕ) × List Op × List ℕ)

/-- The coefficient `sgn √(num/den)`. -/
def coefQ (x : ℤ × ℕ × ℕ) : Q4 := (Q4.ofQ x.1).mul (Q4.sq ((x.2.1 : ℚ) / x.2.2))

namespace Row

/-- **The right side of a row**: the combination of the chains. -/
noncomputable def rhsBlk (r : Row) : Blk (V r.K) (Sys.Sp (V 1) r.m) := fun n n' =>
  (r.chs.map fun x => (((coefQ x.1).eval : ℝ) : ℂ) • chainBlk (mkChain x.2.1 x.2.2 r.K) r.m r.K n n').sum

/-- A chain of the row is a chain of rank `K`, with its numbers in `Q4`. -/
def ChOk (m K : ℕ) (x : (ℤ × ℕ × ℕ) × List Op × List ℕ) : Prop :=
  x.2.1.length ≤ m + 1 ∧ x.2.2.length ≤ m ∧ (mkChain x.2.1 x.2.2 K).θ m = K ∧
    (∀ j < m, IsTri ((mkChain x.2.1 x.2.2 K).op (j + 1)).rank ((mkChain x.2.1 x.2.2 K).θ j)
      ((mkChain x.2.1 x.2.2 K).θ (j + 1))) ∧
    (mkChain x.2.1 x.2.2 K).SqOk m ∧ Q4.IsSq (Q4.sq ((x.1.2.1 : ℚ) / x.1.2.2)) ((x.1.2.1 : ℚ) / x.1.2.2)

instance (m K : ℕ) (x : (ℤ × ℕ × ℕ) × List Op × List ℕ) : Decidable (ChOk m K x) := by
  unfold ChOk Chain.SqOk
  infer_instance

/-- The row is well formed. -/
def Valid (r : Row) : Prop :=
  IsTri 1 1 r.k1 ∧ IsTri 1 1 r.k2 ∧ IsTri r.k1 r.k2 r.K ∧
    Q4.IsSq (Q4.sq (normK 1 1 ((1 + 1 - r.k1) / 2))) (normK 1 1 ((1 + 1 - r.k1) / 2)) ∧
    Q4.IsSq (Q4.sq (normK 1 1 ((1 + 1 - r.k2) / 2))) (normK 1 1 ((1 + 1 - r.k2) / 2)) ∧
    Q4.IsSq (Q4.sq (normK r.k1 r.k2 ((r.k1 + r.k2 - r.K) / 2))) (normK r.k1 r.k2 ((r.k1 + r.k2 - r.K) / 2)) ∧
    ∀ x ∈ r.chs, ChOk r.m r.K x

instance (r : Row) : Decidable r.Valid := by
  unfold Valid
  infer_instance

end Row

/-- All states of `m + 1` orbitals. -/
noncomputable def allS : ∀ m, List (fbS m).S
  | 0 => [St.e, St.u, St.d, St.f]
  | m + 1 => ([St.e, St.u, St.d, St.f] : List St).flatMap fun o => (allS m).map fun s => ((o, s) : St × (fbS m).S)

lemma mem_all1 (t : St) : t ∈ [St.e, St.u, St.d, St.f] := by cases t <;> decide

lemma mem_allS : ∀ m (s : (fbS m).S), s ∈ allS m
  | 0, s => mem_all1 s
  | m + 1, s => by
    obtain ⟨o, t⟩ : St × (fbS m).S := s
    exact List.mem_flatMap.mpr ⟨o, mem_all1 o, List.mem_map.mpr ⟨t, mem_allS m t, rfl⟩⟩

namespace Row

/-- The lists of the two sides of a row. -/
noncomputable def lhsM (r : Row) (q : Fin (r.K + 1)) (s : (fbS r.m).S) : List ((fbS r.m).S × Q4) :=
  tgtM (fbS r.m).cnt (fun q q1 q2 => cgT r.k1 r.k2 ((r.k1 + r.k2 - r.K) / 2) q q1 q2)
    (fun q q1 q2 => cgT 1 1 ((1 + 1 - r.k1) / 2) q q1 q2) (fun q q1 q2 => cgT 1 1 ((1 + 1 - r.k2) / 2) q q1 q2)
    (embM (fun q s => opT .C q s) 1 r.i r.m) (embM (fun q s => opT .C q s) 1 r.k r.m)
    (embM (fun q s => opT .A q s) 1 r.l r.m) (embM (fun q s => opT .A q s) 1 r.j r.m) q s

noncomputable def rhsM (r : Row) (q : Fin (r.K + 1)) (s : (fbS r.m).S) : List ((fbS r.m).S × Q4) :=
  r.chs.flatMap fun x => scaleL (coefQ x.1) (chainM (mkChain x.2.1 x.2.2 r.K) r.m r.K q s)

/-- **The check of a row**: it is well formed, and for every state and component the two sides give the same
vector. -/
noncomputable def check (r : Row) : Bool :=
  decide r.Valid && (allS r.m).all fun s => (List.finRange (r.K + 1)).all fun q =>
    isZero (r.lhsM q s ++ scaleL (Q4.ofQ (-1)) (r.rhsM q s))

/-- **A row that passes the check is an identity of operators** on the Fock space of the `m + 1` orbitals:
`O^{(k₁k₂)K}(ijkl) = ∑_c coef_c (chain c)`. -/
theorem sound (r : Row) (h : r.check = true) : r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by
  rw [check, Bool.and_eq_true] at h
  obtain ⟨hv, hz⟩ := h
  have hv' : r.Valid := of_decide_eq_true hv
  refine ⟨hv', ?_⟩
  obtain ⟨t1, t2, tK, s1, s2, sK, hc⟩ := hv'
  have hL : Rep (fbS r.m) (tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l) r.lhsM := by
    rw [tgtBlk, dite_eq_left ⟨t1, t2, tK⟩]
    exact rep_target (rep_embAt (rep_opT .C) 1 r.i r.m) (rep_embAt (rep_opT .C) 1 r.k r.m)
      (rep_embAt (rep_opT .A) 1 r.l r.m) (rep_embAt (rep_opT .A) 1 r.j r.m) (isCg_coupT (labOfIsTri tK) sK)
      (isCg_coupT (labOfIsTri t1) s1) (isCg_coupT (labOfIsTri t2) s2)
  have hR : Rep (fbS r.m) r.rhsBlk r.rhsM :=
    rep_listSum r.chs (fun x => chainBlk (mkChain x.2.1 x.2.2 r.K) r.m r.K)
      (fun x => chainM (mkChain x.2.1 x.2.2 r.K) r.m r.K) (fun x => coefQ x.1) fun x hx => by
        obtain ⟨hO, hT, hK, hT', hS, -⟩ := hc x hx
        exact rep_chainBlk _ _ _ (mkChain_ok hO hT hK hT') hK hS
  refine rep_ext hL hR fun q s => ?_
  exact List.all_eq_true.mp (List.all_eq_true.mp hz s (mem_allS r.m s)) q (List.mem_finRange q)

end Row

end Hexpr
