import research.sN.tr_two_layers.N_Integral

/-! # Lane N, optional step N4 (part 2): size of the second-layer weights

Every coordinate difference `compactCoordCoeff a − compactCoordCoeff b` and every hinge vector
`compactHingeCoeff a b` has entries in `[−1, 1]`: after the cancellation of the root features,
its positive unit vectors sit at pairwise distinct features, and so do its negative ones.  The row
of the unit `(m, π, M, S)` is a signed sum of `m + 1` such vectors, so its entries are at most
`m + 1 ≤ n` in absolute value; the baseline rows are unit vectors.  Hence every second-layer weight
of `trNet n` is at most `max 1 n ≤ n + 1 = N` in absolute value (§6.3 of the paper).
-/

open BigOperators

namespace MaxCaterpillar.TR

open MaxNN.Caterpillar.Corrections MaxNN.Width

section Compact

variable {n : ℕ}

/-! ## Unit vectors -/

theorem trN4_unit_apply (u k : Fin (compactWidth n)) :
    compactUnitCoeff u k = if k = u then 1 else 0 := rfl

theorem trN4_unit_nonneg (u k : Fin (compactWidth n)) : 0 ≤ compactUnitCoeff u k := by
  rw [trN4_unit_apply]
  split_ifs <;> norm_num

theorem trN4_unit_le_one (u k : Fin (compactWidth n)) : compactUnitCoeff u k ≤ 1 := by
  rw [trN4_unit_apply]
  split_ifs <;> norm_num

theorem trN4_unit_add_le {p q : Fin (compactWidth n)} (hpq : p ≠ q) (k : Fin (compactWidth n)) :
    compactUnitCoeff p k + compactUnitCoeff q k ≤ 1 := by
  rw [trN4_unit_apply, trN4_unit_apply]
  by_cases hp : k = p
  · rw [if_pos hp, if_neg (fun hq => hpq (hp.symm.trans hq))]
    norm_num
  · rw [if_neg hp]
    split_ifs <;> norm_num

theorem trN4_unit_add3_le {p q r : Fin (compactWidth n)} (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (k : Fin (compactWidth n)) :
    compactUnitCoeff p k + compactUnitCoeff q k + compactUnitCoeff r k ≤ 1 := by
  rw [trN4_unit_apply, trN4_unit_apply, trN4_unit_apply]
  by_cases hp : k = p
  · rw [if_pos hp, if_neg (fun hq => hpq (hp.symm.trans hq)),
      if_neg (fun hr => hpr (hp.symm.trans hr))]
    norm_num
  · rw [if_neg hp]
    by_cases hq : k = q
    · rw [if_pos hq, if_neg (fun hr => hqr (hq.symm.trans hr))]
      norm_num
    · rw [if_neg hq]
      split_ifs <;> norm_num

/-! ## Distinct feature indices -/

theorem trN4_rev_ne_pair (j : Fin n) (q : Fin ((n + 1).choose 2)) :
    compactReverseIdx j ≠ compactPairIdx q := by
  intro h
  have h' : (compactReverseIdx j).val = (compactPairIdx q).val := congrArg Fin.val h
  change 2 + (j : ℕ) = 2 + (n + (q : ℕ)) at h'
  have := j.isLt
  omega

theorem trN4_pairIdx_inj {q q' : Fin ((n + 1).choose 2)}
    (h : compactPairIdx (n := n) q = compactPairIdx q') : q = q' := by
  have h' : (compactPairIdx (n := n) q).val = (compactPairIdx (n := n) q').val :=
    congrArg Fin.val h
  change 2 + (n + (q : ℕ)) = 2 + (n + (q' : ℕ)) at h'
  exact Fin.ext (by omega)

theorem trN4_pair_ne {a b c d : Fin (n + 1)} (h : a < b) (h' : c < d) (hac : a ≠ c) :
    compactPairIdx (n := n) (prIdxOf a b h) ≠ compactPairIdx (prIdxOf c d h') := by
  intro he
  have hq := congrArg prFst (trN4_pairIdx_inj he)
  rw [prFst_prIdxOf, prFst_prIdxOf] at hq
  exact hac hq

/-! ## Coordinate differences and hinges -/

theorem trN4_coord_zero_apply (k : Fin (compactWidth n)) :
    compactCoordCoeff (n := n) 0 k =
      compactUnitCoeff compactPosZeroIdx k - compactUnitCoeff compactNegZeroIdx k := by
  unfold compactCoordCoeff
  rw [Fin.cases_zero]
  all_goals rfl

theorem trN4_coord_succ_apply (j : Fin n) (k : Fin (compactWidth n)) :
    compactCoordCoeff (n := n) j.succ k =
      compactUnitCoeff compactPosZeroIdx k - compactUnitCoeff compactNegZeroIdx k +
        compactUnitCoeff (compactReverseIdx j) k -
        compactUnitCoeff (compactPairIdx (prIdxOf 0 j.succ (Fin.succ_pos j))) k := by
  unfold compactCoordCoeff
  rw [Fin.cases_succ]
  all_goals rfl

/-- Entries of a coordinate difference lie in `[−1, 1]`. -/
theorem trN4_coordDiff_abs_le (a b : Fin (n + 1)) (k : Fin (compactWidth n)) :
    |compactCoordCoeff a k - compactCoordCoeff b k| ≤ 1 := by
  have h0 := fun u => trN4_unit_nonneg (n := n) u k
  have h1 := fun u => trN4_unit_le_one (n := n) u k
  refine Fin.cases ?_ (fun j => ?_) a
  · refine Fin.cases ?_ (fun j' => ?_) b
    · rw [sub_self, abs_zero]
      norm_num
    · rw [trN4_coord_zero_apply, trN4_coord_succ_apply, abs_le]
      have := h0 (compactReverseIdx j')
      have := h1 (compactReverseIdx j')
      have := h0 (compactPairIdx (prIdxOf 0 j'.succ (Fin.succ_pos j')))
      have := h1 (compactPairIdx (prIdxOf 0 j'.succ (Fin.succ_pos j')))
      constructor <;> linarith
  · refine Fin.cases ?_ (fun j' => ?_) b
    · rw [trN4_coord_zero_apply, trN4_coord_succ_apply, abs_le]
      have := h0 (compactReverseIdx j)
      have := h1 (compactReverseIdx j)
      have := h0 (compactPairIdx (prIdxOf 0 j.succ (Fin.succ_pos j)))
      have := h1 (compactPairIdx (prIdxOf 0 j.succ (Fin.succ_pos j)))
      constructor <;> linarith
    · rw [trN4_coord_succ_apply, trN4_coord_succ_apply, abs_le]
      have := h0 (compactReverseIdx j)
      have := h0 (compactReverseIdx j')
      have := h0 (compactPairIdx (prIdxOf 0 j.succ (Fin.succ_pos j)))
      have := h0 (compactPairIdx (prIdxOf 0 j'.succ (Fin.succ_pos j')))
      have := trN4_unit_add_le (trN4_rev_ne_pair j (prIdxOf 0 j'.succ (Fin.succ_pos j'))) k
      have := trN4_unit_add_le (trN4_rev_ne_pair j' (prIdxOf 0 j.succ (Fin.succ_pos j))) k
      constructor <;> linarith

/-- Entries of a hinge vector lie in `[−1, 1]`. -/
theorem trN4_hinge_abs_le (a b : Fin (n + 1)) (k : Fin (compactWidth n)) :
    |compactHingeCoeff a b k| ≤ 1 := by
  have h0 := fun u => trN4_unit_nonneg (n := n) u k
  have h1 := fun u => trN4_unit_le_one (n := n) u k
  unfold compactHingeCoeff
  by_cases hab : a < b
  · rw [dif_pos hab, abs_of_nonneg (h0 _)]
    exact h1 _
  · rw [dif_neg hab]
    clear hab
    by_cases hba : b < a
    · rw [dif_pos hba]
      simp only [Pi.add_apply, Pi.sub_apply]
      revert hba
      refine Fin.cases ?_ (fun j => ?_) a
      · intro hba
        exact absurd hba (Fin.not_lt_zero b)
      · refine Fin.cases ?_ (fun j' => ?_) b
        · intro hba
          have hidx : prIdxOf (0 : Fin (n + 1)) j.succ hba =
              prIdxOf 0 j.succ (Fin.succ_pos j) := rfl
          rw [hidx, trN4_coord_zero_apply, trN4_coord_succ_apply, abs_le]
          have := h0 (compactReverseIdx j)
          have := h1 (compactReverseIdx j)
          constructor <;> linarith
        · intro hba
          rw [trN4_coord_succ_apply, trN4_coord_succ_apply, abs_le]
          have := h0 (compactReverseIdx j)
          have := h0 (compactReverseIdx j')
          have := h0 (compactPairIdx (prIdxOf 0 j.succ (Fin.succ_pos j)))
          have := h0 (compactPairIdx (prIdxOf 0 j'.succ (Fin.succ_pos j')))
          have := h0 (compactPairIdx (prIdxOf j'.succ j.succ hba))
          have := trN4_unit_add_le (trN4_rev_ne_pair j' (prIdxOf 0 j.succ (Fin.succ_pos j))) k
          have := trN4_unit_add3_le (trN4_rev_ne_pair j (prIdxOf 0 j'.succ (Fin.succ_pos j')))
            (trN4_rev_ne_pair j (prIdxOf j'.succ j.succ hba))
            (trN4_pair_ne (Fin.succ_pos j') hba (Fin.succ_ne_zero j').symm) k
          constructor <;> linarith
    · rw [dif_neg hba]
      simp

end Compact

/-! ## Rows -/

theorem trN4_abs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, |f i| ≤ 1) :
    |∑ i in s, f i| ≤ s.card := by
  refine (Finset.abs_sum_le_sum_abs f s).trans ?_
  have := Finset.sum_le_card_nsmul s (fun i => |f i|) 1 hf
  simpa using this

/-- The row of the unit `(m, π, M, S)` has entries at most `m + 1` in absolute value. -/
theorem trN4_row_abs_le {n : ℕ} (m : Fin n) (π : Equiv.Perm (Fin ((m : ℕ) + 1)))
    (M S : Finset (Fin m)) (k : Fin (compactWidth n)) :
    |trRow m π M S k| ≤ ((m : ℕ) : ℝ) + 1 := by
  unfold trRow
  simp only [Pi.sub_apply, Pi.neg_apply, Finset.sum_apply]
  have hx := trN4_coordDiff_abs_le (trEmb m (π 0)) (trLow m π M 0) k
  have hA : |∑ j in S, (compactCoordCoeff (trEmb m (π (Fin.succ j))) k -
      compactCoordCoeff (trLow m π M (Fin.succ j)) k)| ≤ S.card :=
    trN4_abs_sum_le S _ (fun j _ => trN4_coordDiff_abs_le _ _ k)
  have hB : |∑ j in Finset.univ \ S, compactHingeCoeff (trEmb m (π (Fin.succ j)))
      (trLow m π M (Fin.succ j)) k| ≤ (Finset.univ \ S).card :=
    trN4_abs_sum_le _ _ (fun j _ => trN4_hinge_abs_le _ _ k)
  have hc : ((Finset.univ \ S).card : ℝ) + S.card = ((m : ℕ) : ℝ) := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  rw [abs_le] at hx hA hB ⊢
  constructor <;> linarith [hx.1, hx.2, hA.1, hA.2, hB.1, hB.2]

/-- Every second-layer row has entries at most `max 1 n` in absolute value. -/
theorem trN4_rowOf_abs_le {n : ℕ} (i : trIndex n) (k : Fin (compactWidth n)) :
    |trRowOf i k| ≤ max 1 (n : ℝ) := by
  rcases i with i | ⟨m, π, M, S⟩
  · show |(if i = 0 then compactUnitCoeff compactPosZeroIdx
      else compactUnitCoeff compactNegZeroIdx) k| ≤ _
    refine le_trans ?_ (le_max_left _ _)
    split_ifs
    · rw [abs_of_nonneg (trN4_unit_nonneg _ _)]
      exact trN4_unit_le_one _ _
    · rw [abs_of_nonneg (trN4_unit_nonneg _ _)]
      exact trN4_unit_le_one _ _
  · refine le_trans (trN4_row_abs_le m π M S.1 k) (le_trans ?_ (le_max_right _ _))
    have : (m : ℕ) + 1 ≤ n := m.isLt
    exact_mod_cast this

/-- **Second-layer weights are at most `n + 1 = N` in absolute value.** -/
theorem trNet_W₂_abs_le (n : ℕ) (k) (j : Fin (compactWidth n)) :
    |(trNet n).W₂ k j| ≤ n + 1 := by
  show |trRowOf ((Fintype.equivFin (trIndex n)).symm k) j| ≤ (n : ℝ) + 1
  refine (trN4_rowOf_abs_le _ j).trans (max_le ?_ ?_)
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · linarith

/-- Sharper: for `n ≥ 1` (at least two inputs), second-layer weights are at most `n = N − 1` in
absolute value. -/
theorem trNet_W₂_abs_le_of_pos (n : ℕ) (hn : 1 ≤ n) (k) (j : Fin (compactWidth n)) :
    |(trNet n).W₂ k j| ≤ n := by
  show |trRowOf ((Fintype.equivFin (trIndex n)).symm k) j| ≤ (n : ℝ)
  refine (trN4_rowOf_abs_le _ j).trans (max_le ?_ le_rfl)
  exact_mod_cast hn

/-- **Theorem 2 of Tallavarjula–Rastegar, with the integrality claims and the size bound on the
second-layer weights** (at most `N` in absolute value). -/
theorem tr_net_integral_bounded (N : ℕ) [NeZero N] :
    ∃ net : Network N (firstWidth N) (trSecondWidth N),
      (∀ x, net.eval x = Maximum N x) ∧ net.HasZeroBiases ∧
      (∀ j i, net.W₁ j i = -1 ∨ net.W₁ j i = 0 ∨ net.W₁ j i = 1) ∧
      (∀ k j, ∃ z : ℤ, net.W₂ k j = z) ∧ (∀ k j, |net.W₂ k j| ≤ N) ∧
      (∀ k, ∃ (s : ℤ) (r : ℕ), (s = 1 ∨ s = -1) ∧ r ≤ N - 1 ∧
        net.w₃ k = s / (Nat.factorial r : ℝ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos N)).symm⟩
  obtain ⟨net, hev, hP⟩ := trN4_cast (compactWidth_eq_firstWidth n) (card_trIndex n) (trNet n)
    (fun {a b} (net : Network (n + 1) a b) => net.HasZeroBiases ∧
      (∀ j i, net.W₁ j i = -1 ∨ net.W₁ j i = 0 ∨ net.W₁ j i = 1) ∧
      (∀ k j, ∃ z : ℤ, net.W₂ k j = z) ∧ (∀ k j, |net.W₂ k j| ≤ ((n + 1 : ℕ) : ℝ)) ∧
      (∀ k, ∃ (s : ℤ) (r : ℕ), (s = 1 ∨ s = -1) ∧ r ≤ n + 1 - 1 ∧
        net.w₃ k = s / (Nat.factorial r : ℝ)))
  have h₃ : ∀ k, ∃ (s : ℤ) (r : ℕ), (s = 1 ∨ s = -1) ∧ r ≤ n + 1 - 1 ∧
      (trNet n).w₃ k = s / (Nat.factorial r : ℝ) := by
    intro k
    obtain ⟨s, r, hs, hr, hw⟩ := trNet_w₃_form n k
    exact ⟨s, r, hs, by rw [Nat.add_sub_cancel]; exact hr, hw⟩
  have h₄ : ∀ k j, |(trNet n).W₂ k j| ≤ ((n + 1 : ℕ) : ℝ) := by
    intro k j
    push_cast
    exact trNet_W₂_abs_le n k j
  obtain ⟨hz, h₁, h₂, h₄', h₃'⟩ :=
    hP ⟨trNet_zeroBiases n, trNet_W₁_signs n, trNet_W₂_int n, h₄, h₃⟩
  refine ⟨net, fun x => ?_, hz, h₁, h₂, h₄', h₃'⟩
  rw [hev, trNet_eval]
  refine Eq.trans ?_ (maximum_eq_root_add_sum n x).symm
  simp only [shallow_identity]

end MaxCaterpillar.TR

#print axioms MaxCaterpillar.TR.trNet_W₂_abs_le
#print axioms MaxCaterpillar.TR.trNet_W₂_abs_le_of_pos
#print axioms MaxCaterpillar.TR.tr_net_integral_bounded
