import research.sN.tr_two_layers.N_Width
import MaxCaterpillar.Compilation

/-! # Lane N, step N2 (part 2): the network and its evaluation

The first hidden layer is the repository's compact feature layer `compactFeatureLayer n`
(`relu (x 0)`, `relu (−x 0)`, `relu (x (i+1) − x 0)`, and one hinge per unordered pair), with zero
biases.  The second hidden layer is indexed by `trIndex n`:

* the baseline units `relu (relu (x 0))` (output weight `+1`) and `relu (relu (−x 0))`
  (output weight `−1`), whose combination is `x 0`;
* for a level `m < n`, a chain `(π, M)` and `S ⊆ J(π, M)`, the unit with preactivation
  `−v 0 − ∑_{j ∈ S} v (succ j) − ∑_{j ∉ S} relu (v (succ j))`, `v = coframe π M y^{(m)}`
  (eq. (6.6)), and output weight `(−1)^(|M| + |S|) / (m+1)!`.

Every `v i` is a difference `x a − x b` of two input coordinates (`trN2_coframe`), so the
preactivation is an integer combination of the compact coordinate and hinge readouts.
-/

open BigOperators

namespace MaxCaterpillar.TR

open MaxNN.Caterpillar.Corrections

/-- Position `p` of the level-`m` chain reads the input coordinate `castLE p`. -/
def trEmb {n : ℕ} (m : Fin n) (p : Fin ((m : ℕ) + 1)) : Fin (n + 1) :=
  Fin.castLE (Nat.succ_le_succ m.isLt.le) p

/-- The local input `y^{(m)} p = x (castLE p) − x (m + 1)` of level `m`. -/
noncomputable def trLocal {n : ℕ} (x : Fin (n + 1) → ℝ) (m : Fin n) :
    Fin ((m : ℕ) + 1) → ℝ :=
  fun p => x (trEmb m p) - x (Fin.succ m)

/-- The subtracted coordinate of `v i`: the label at the nearest later masked position, or the
coordinate `m + 1` if there is none. -/
noncomputable def trLow {n : ℕ} (m : Fin n) (π : Equiv.Perm (Fin ((m : ℕ) + 1)))
    (M : Finset (Fin m)) (i : Fin ((m : ℕ) + 1)) : Fin (n + 1) :=
  if h : (laterMasked M i).Nonempty then trEmb m (π (Fin.succ ((laterMasked M i).min' h)))
  else Fin.succ m

/-- Every coframe coordinate is a difference of two input coordinates. -/
theorem trN2_coframe {n : ℕ} (x : Fin (n + 1) → ℝ) (m : Fin n)
    (π : Equiv.Perm (Fin ((m : ℕ) + 1))) (M : Finset (Fin m)) (i : Fin ((m : ℕ) + 1)) :
    coframe π M (trLocal x m) i = x (trEmb m (π i)) - x (trLow m π M i) := by
  unfold coframe trLow trLocal
  by_cases h : (laterMasked M i).Nonempty
  · rw [dif_pos h, dif_pos h]
    ring
  · rw [dif_neg h, dif_neg h]
    ring

/-! ## Linear readouts of the compact features -/

theorem trN2_lin_sub {n : ℕ} (a b f : Fin (compactWidth n) → ℝ) :
    ∑ k, (a - b) k * f k = ∑ k, a k * f k - ∑ k, b k * f k := by
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem trN2_lin_neg {n : ℕ} (a f : Fin (compactWidth n) → ℝ) :
    ∑ k, (-a) k * f k = -∑ k, a k * f k := by
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem trN2_lin_sum {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → Fin (compactWidth n) → ℝ)
    (f : Fin (compactWidth n) → ℝ) :
    ∑ k, (∑ i in s, c i) k * f k = ∑ i in s, ∑ k, c i k * f k := by
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem trN2_coord {n : ℕ} (x : Fin (n + 1) → ℝ) (a : Fin (n + 1)) :
    ∑ k, compactCoordCoeff a k * compactFeat n x k = x a := by
  rw [sum_compactCoordCoeff, compactCoordLin_feat]

theorem trN2_hinge {n : ℕ} (x : Fin (n + 1) → ℝ) (a b : Fin (n + 1)) :
    ∑ k, compactHingeCoeff a b k * compactFeat n x k = relu (x a - x b) := by
  rw [sum_compactHingeCoeff, compactHingeLin_feat]
  rfl

/-! ## The second-layer rows -/

/-- The weight row of the unit `(m, π, M, S)` on the compact features. -/
noncomputable def trRow {n : ℕ} (m : Fin n) (π : Equiv.Perm (Fin ((m : ℕ) + 1)))
    (M S : Finset (Fin m)) : Fin (compactWidth n) → ℝ :=
  -(compactCoordCoeff (trEmb m (π 0)) - compactCoordCoeff (trLow m π M 0))
    - ∑ j in S, (compactCoordCoeff (trEmb m (π (Fin.succ j))) -
        compactCoordCoeff (trLow m π M (Fin.succ j)))
    - ∑ j in Finset.univ \ S,
        compactHingeCoeff (trEmb m (π (Fin.succ j))) (trLow m π M (Fin.succ j))

/-- The unit `(m, π, M, S)` has the preactivation (6.6). -/
theorem trN2_row {n : ℕ} (x : Fin (n + 1) → ℝ) (m : Fin n)
    (π : Equiv.Perm (Fin ((m : ℕ) + 1))) (M S : Finset (Fin m)) :
    ∑ k, trRow m π M S k * compactFeat n x k =
      -(coframe π M (trLocal x m) 0) - ∑ j in S, coframe π M (trLocal x m) (Fin.succ j)
        - ∑ j in Finset.univ \ S, relu (coframe π M (trLocal x m) (Fin.succ j)) := by
  unfold trRow
  simp only [trN2_lin_sub, trN2_lin_neg, trN2_lin_sum, trN2_coord, trN2_hinge, trN2_coframe]

/-- The second-layer weight rows, indexed by `trIndex n`. -/
noncomputable def trRowOf {n : ℕ} : trIndex n → Fin (compactWidth n) → ℝ :=
  Sum.elim
    (fun i : Fin 2 =>
      if i = 0 then compactUnitCoeff compactPosZeroIdx else compactUnitCoeff compactNegZeroIdx)
    (fun t => trRow t.1 t.2.1 t.2.2.1 t.2.2.2.1)

/-- The output weights, indexed by `trIndex n`. -/
noncomputable def trOutOf {n : ℕ} : trIndex n → ℝ :=
  Sum.elim (fun i : Fin 2 => if i = 0 then (1 : ℝ) else -1)
    (fun t => (-1 : ℝ) ^ (t.2.2.1.card + t.2.2.2.1.card) / (Nat.factorial ((t.1 : ℕ) + 1) : ℝ))

/-- **The Tallavarjula–Rastegar network** for `n + 1` inputs: first layer the compact feature
layer, second layer the rows `trRowOf`, output weights `trOutOf`, all biases zero. -/
noncomputable def trNet (n : ℕ) :
    Network (n + 1) (compactWidth n) (Fintype.card (trIndex n)) where
  W₁ := (compactFeatureLayer n).A
  b₁ := 0
  W₂ := fun k => trRowOf ((Fintype.equivFin (trIndex n)).symm k)
  b₂ := 0
  w₃ := fun k => trOutOf ((Fintype.equivFin (trIndex n)).symm k)
  b₃ := 0

/-! ## Evaluation -/

/-- The compact feature layer has zero biases. -/
theorem trN2_featureLayer_b (n : ℕ) : (compactFeatureLayer n).b = 0 :=
  (ofCompact_hasZeroBiases (n := n) ∅ (fun _ => 0) (fun _ => 0)).1

theorem trN2_relu_relu (t : ℝ) : relu (MaxNN.relu t) = MaxNN.relu t :=
  MaxNN.relu_of_nonneg (MaxNN.relu_nonneg t)

/-- The network as a sum over the index type. -/
theorem trN2_eval_index (n : ℕ) (x : Fin (n + 1) → ℝ) :
    (trNet n).eval x =
      ∑ i : trIndex n, trOutOf i * relu (∑ k, trRowOf i k * compactFeat n x k) := by
  have hfeat : ∀ j : Fin (compactWidth n),
      relu (∑ i, (compactFeatureLayer n).A j i * x i) = compactFeat n x j := by
    intro j
    have hb : (compactFeatureLayer n).b j = 0 := congrFun (trN2_featureLayer_b n) j
    unfold compactFeat MaxNN.Affine.eval
    rw [hb, add_zero]
    rfl
  unfold Network.eval trNet
  simp only [Pi.zero_apply, add_zero, hfeat]
  exact Equiv.sum_comp (Fintype.equivFin (trIndex n)).symm
    (fun i => trOutOf i * relu (∑ k, trRowOf i k * compactFeat n x k))

theorem trN2_sum_sigma {α : Type*} {β : α → Type*} [Fintype α] [∀ a, Fintype (β a)]
    (f : Sigma β → ℝ) : ∑ t, f t = ∑ a, ∑ b, f ⟨a, b⟩ := by
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]

theorem trN2_sum_subset {α : Type*} [DecidableEq α] (J : Finset α)
    [Fintype {S : Finset α // S ⊆ J}] (g : Finset α → ℝ) :
    ∑ S : {S : Finset α // S ⊆ J}, g S.1 = ∑ S in J.powerset, g S :=
  (Finset.sum_subtype J.powerset (fun _ => Finset.mem_powerset) g).symm

/-- The two baseline units compute the root coordinate. -/
theorem trN2_baseline {n : ℕ} (x : Fin (n + 1) → ℝ) :
    trOutOf (n := n) (Sum.inl 0) * relu (∑ k, trRowOf (Sum.inl 0) k * compactFeat n x k) +
      trOutOf (n := n) (Sum.inl 1) * relu (∑ k, trRowOf (Sum.inl 1) k * compactFeat n x k) =
      x 0 := by
  have h0 : trOutOf (n := n) (Sum.inl 0) = 1 := rfl
  have h1 : trOutOf (n := n) (Sum.inl 1) = -1 := rfl
  have r0 : trRowOf (n := n) (Sum.inl 0) = compactUnitCoeff compactPosZeroIdx := rfl
  have r1 : trRowOf (n := n) (Sum.inl 1) = compactUnitCoeff compactNegZeroIdx := rfl
  rw [h0, h1, r0, r1, sum_compactUnitCoeff, sum_compactUnitCoeff, compactFeat_pos_zero,
    compactFeat_neg_zero, trN2_relu_relu, trN2_relu_relu]
  have := MaxNN.relu_sub_relu_neg (x 0)
  linarith

/-- One level of the network computes the shallow sum of its local input. -/
theorem trN2_level {n : ℕ} (x : Fin (n + 1) → ℝ) (m : Fin n) :
    ∑ π : Equiv.Perm (Fin ((m : ℕ) + 1)), ∑ M : Finset (Fin m),
        ∑ S : {S : Finset (Fin m) // S ⊆ Jset π M},
          (-1 : ℝ) ^ (M.card + S.1.card) / (Nat.factorial ((m : ℕ) + 1) : ℝ) *
            relu (∑ k, trRow m π M S.1 k * compactFeat n x k) =
      shallowSum m (trLocal x m) := by
  unfold shallowSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun M _ => ?_)
  rw [trN2_sum_subset (Jset π M) (fun S => (-1 : ℝ) ^ (M.card + S.card) /
    (Nat.factorial ((m : ℕ) + 1) : ℝ) * relu (∑ k, trRow m π M S k * compactFeat n x k))]
  unfold chainSource source
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [trN2_row, pow_add]
  ring

/-- **Evaluation (§6).** The network computes the root coordinate plus the shallow sums of the
local inputs `y^{(m)} p = x (castLE p) − x (m + 1)`. -/
theorem trNet_eval (n : ℕ) (x : Fin (n + 1) → ℝ) :
    (trNet n).eval x = x 0 + ∑ m : Fin n,
      shallowSum m (fun p => x (Fin.castLE (Nat.succ_le_succ m.isLt.le) p) - x (Fin.succ m)) := by
  rw [trN2_eval_index, Fintype.sum_sum_type, Fin.sum_univ_two, trN2_baseline]
  congr 1
  rw [trN2_sum_sigma]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  show _ = shallowSum m (trLocal x m)
  rw [← trN2_level x m, trN2_sum_sigma]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  rw [trN2_sum_sigma]
  rfl

/-! ## Rationality and zero biases -/

theorem trN2_ratVec_row {n : ℕ} (m : Fin n) (π : Equiv.Perm (Fin ((m : ℕ) + 1)))
    (M S : Finset (Fin m)) : RatVec (trRow m π M S) := by
  unfold trRow
  refine (((ratVec_compactCoordCoeff _).sub (ratVec_compactCoordCoeff _)).neg.sub ?_).sub ?_
  · exact ratVec_sum _ (fun j _ => (ratVec_compactCoordCoeff _).sub (ratVec_compactCoordCoeff _))
  · exact ratVec_sum _ (fun j _ => ratVec_compactHingeCoeff _ _)

theorem trN2_ratVec_rowOf {n : ℕ} (i : trIndex n) : RatVec (trRowOf i) := by
  rcases i with i | ⟨m, π, M, S⟩
  · show RatVec (if i = 0 then compactUnitCoeff compactPosZeroIdx
      else compactUnitCoeff compactNegZeroIdx)
    split_ifs
    · exact ratVec_compactUnitCoeff _
    · exact ratVec_compactUnitCoeff _
  · exact trN2_ratVec_row m π M S.1

theorem trN2_rat_outOf {n : ℕ} (i : trIndex n) : ∃ q : ℚ, (q : ℝ) = trOutOf i := by
  rcases i with i | ⟨m, π, M, S⟩
  · show ∃ q : ℚ, (q : ℝ) = if i = 0 then (1 : ℝ) else -1
    split_ifs
    · exact ⟨1, Rat.cast_one⟩
    · exact ⟨-1, by push_cast; rfl⟩
  · show ∃ q : ℚ, (q : ℝ) =
      (-1 : ℝ) ^ (M.card + S.1.card) / (Nat.factorial ((m : ℕ) + 1) : ℝ)
    exact ⟨(-1 : ℚ) ^ (M.card + S.1.card) / (Nat.factorial ((m : ℕ) + 1) : ℚ), by push_cast; rfl⟩

/-- All weights of the network are rational. -/
theorem trNet_rational (n : ℕ) : (trNet n).HasRationalWeights := by
  refine ⟨fun j i => ?_, fun k j => ?_, fun k => ?_⟩
  · exact mem_ratField_iff.mp (ofCompact_W₁ (n := n) ∅ (fun _ => 0) (fun _ => 0) j i)
  · exact mem_ratField_iff.mp (trN2_ratVec_rowOf _ j)
  · exact trN2_rat_outOf _

/-- All biases of the network vanish. -/
theorem trNet_zeroBiases (n : ℕ) : (trNet n).HasZeroBiases :=
  ⟨rfl, rfl, rfl⟩

end MaxCaterpillar.TR

#print axioms MaxCaterpillar.TR.card_trIndex
#print axioms MaxCaterpillar.TR.trNet_eval
#print axioms MaxCaterpillar.TR.trNet_rational
#print axioms MaxCaterpillar.TR.trNet_zeroBiases
