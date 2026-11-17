import research.sN.tr_two_layers.F_Main

/-! # Lane N, optional step N4: integrality of the weights

The remaining claims of Theorem 2 of Tallavarjula–Rastegar concern the weights of the explicit
network `trNet n` (for `N = n + 1` inputs):

* every first-layer weight is `−1`, `0` or `1` (the rows of the compact feature layer are
  `± e 0` and differences `e a − e b` of two distinct unit vectors);
* every second-layer weight is an integer (the rows are `±`-combinations of the compact
  coordinate, hinge and unit coefficient vectors, whose entries are integers);
* every output weight is `±1 / r!` with `r ≤ n = N − 1` (the baseline units have `±1 = ±1/0!`,
  the unit `(m, π, M, S)` has `(−1)^(|M| + |S|) / (m + 1)!` with `m + 1 ≤ n`).

`tr_net_integral` carries these properties through the casts of the declared widths and combines
them with the evaluation of `tr_net`.
-/

open BigOperators

namespace MaxCaterpillar.TR

open MaxNN.Caterpillar.Corrections MaxNN.Width

/-! ## Integer vectors -/

/-- Every entry of a real vector is an integer. -/
def trN4IntVec {m : ℕ} (v : Fin m → ℝ) : Prop := ∀ i, ∃ z : ℤ, v i = z

section IntVec

variable {m : ℕ} {v w : Fin m → ℝ}

theorem trN4_intVec_zero : trN4IntVec (0 : Fin m → ℝ) := fun _ => ⟨0, by simp⟩

theorem trN4IntVec.add (hv : trN4IntVec v) (hw : trN4IntVec w) : trN4IntVec (v + w) := by
  intro i
  obtain ⟨a, ha⟩ := hv i
  obtain ⟨b, hb⟩ := hw i
  exact ⟨a + b, by rw [Pi.add_apply, ha, hb, Int.cast_add]⟩

theorem trN4IntVec.sub (hv : trN4IntVec v) (hw : trN4IntVec w) : trN4IntVec (v - w) := by
  intro i
  obtain ⟨a, ha⟩ := hv i
  obtain ⟨b, hb⟩ := hw i
  exact ⟨a - b, by rw [Pi.sub_apply, ha, hb, Int.cast_sub]⟩

theorem trN4IntVec.neg (hv : trN4IntVec v) : trN4IntVec (-v) := by
  intro i
  obtain ⟨a, ha⟩ := hv i
  exact ⟨-a, by rw [Pi.neg_apply, ha, Int.cast_neg]⟩

theorem trN4_intVec_sum {ι : Type*} (s : Finset ι) {f : ι → Fin m → ℝ}
    (hf : ∀ i ∈ s, trN4IntVec (f i)) : trN4IntVec (∑ i in s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      exact trN4_intVec_zero
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end IntVec

/-! ## The compact coefficient vectors are integral -/

section Compact

variable {n : ℕ}

theorem trN4_intVec_unit (u : Fin (compactWidth n)) : trN4IntVec (compactUnitCoeff u) := by
  intro k
  by_cases h : k = u
  · exact ⟨1, by simp [compactUnitCoeff, h]⟩
  · exact ⟨0, by simp [compactUnitCoeff, h]⟩

theorem trN4_intVec_coord (i : Fin (n + 1)) : trN4IntVec (compactCoordCoeff (n := n) i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · unfold compactCoordCoeff
    rw [Fin.cases_zero]
    exact (trN4_intVec_unit _).sub (trN4_intVec_unit _)
  · unfold compactCoordCoeff
    rw [Fin.cases_succ]
    exact (((trN4_intVec_unit _).sub (trN4_intVec_unit _)).add (trN4_intVec_unit _)).sub
      (trN4_intVec_unit _)

theorem trN4_intVec_hinge (a b : Fin (n + 1)) : trN4IntVec (compactHingeCoeff (n := n) a b) := by
  unfold compactHingeCoeff
  split_ifs
  · exact trN4_intVec_unit _
  · exact ((trN4_intVec_coord _).sub (trN4_intVec_coord _)).add (trN4_intVec_unit _)
  · exact trN4_intVec_zero

end Compact

/-! ## Second-layer weights -/

theorem trN4_intVec_row {n : ℕ} (m : Fin n) (π : Equiv.Perm (Fin ((m : ℕ) + 1)))
    (M S : Finset (Fin m)) : trN4IntVec (trRow m π M S) := by
  unfold trRow
  refine (((trN4_intVec_coord _).sub (trN4_intVec_coord _)).neg.sub ?_).sub ?_
  · exact trN4_intVec_sum _ (fun j _ => (trN4_intVec_coord _).sub (trN4_intVec_coord _))
  · exact trN4_intVec_sum _ (fun j _ => trN4_intVec_hinge _ _)

theorem trN4_intVec_rowOf {n : ℕ} (i : trIndex n) : trN4IntVec (trRowOf i) := by
  rcases i with i | ⟨m, π, M, S⟩
  · show trN4IntVec (if i = 0 then compactUnitCoeff compactPosZeroIdx
      else compactUnitCoeff compactNegZeroIdx)
    split_ifs
    · exact trN4_intVec_unit _
    · exact trN4_intVec_unit _
  · exact trN4_intVec_row m π M S.1

/-- **Second-layer weights are integers.** -/
theorem trNet_W₂_int (n : ℕ) (k) (j : Fin (compactWidth n)) :
    ∃ z : ℤ, (trNet n).W₂ k j = z := by
  show ∃ z : ℤ, trRowOf ((Fintype.equivFin (trIndex n)).symm k) j = z
  exact trN4_intVec_rowOf _ j

/-! ## First-layer weights -/

theorem trN4_sign_sub {α : Type*} (i p q : α) [Decidable (i = p)] [Decidable (i = q)]
    (hpq : p ≠ q) :
    (if i = p then (1 : ℝ) else 0) - (if i = q then 1 else 0) = -1 ∨
      (if i = p then (1 : ℝ) else 0) - (if i = q then 1 else 0) = 0 ∨
      (if i = p then (1 : ℝ) else 0) - (if i = q then 1 else 0) = 1 := by
  by_cases hp : i = p
  · have hq : ¬ i = q := fun hq => hpq (hp.symm.trans hq)
    rw [if_pos hp, if_neg hq]
    norm_num
  · by_cases hq : i = q
    · rw [if_neg hp, if_pos hq]
      norm_num
    · rw [if_neg hp, if_neg hq]
      norm_num

/-- **First-layer weights lie in `{−1, 0, 1}`.** -/
theorem trNet_W₁_signs (n : ℕ) (j : Fin (compactWidth n)) (i : Fin (n + 1)) :
    (trNet n).W₁ j i = -1 ∨ (trNet n).W₁ j i = 0 ∨ (trNet n).W₁ j i = 1 := by
  change (compactFeatureLayer n).A j i = -1 ∨ (compactFeatureLayer n).A j i = 0 ∨
    (compactFeatureLayer n).A j i = 1
  unfold compactFeatureLayer
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [stack_A_castAdd]
    unfold rootSignRows
    dsimp only
    split_ifs <;> norm_num
  · rw [stack_A_natAdd]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [stack_A_castAdd]
      exact trN4_sign_sub i j.succ 0 (Fin.succ_ne_zero j)
    · rw [stack_A_natAdd]
      exact trN4_sign_sub i (prFst j) (prSnd j) (ne_of_lt (prFst_lt_prSnd j))

/-! ## Output weights -/

/-- **Output weights are `±1 / r!` with `r ≤ n`.** -/
theorem trNet_w₃_form (n : ℕ) (k) :
    ∃ (s : ℤ) (r : ℕ), (s = 1 ∨ s = -1) ∧ r ≤ n ∧ (trNet n).w₃ k = s / (Nat.factorial r : ℝ) := by
  show ∃ (s : ℤ) (r : ℕ), (s = 1 ∨ s = -1) ∧ r ≤ n ∧
    trOutOf ((Fintype.equivFin (trIndex n)).symm k) = s / (Nat.factorial r : ℝ)
  generalize (Fintype.equivFin (trIndex n)).symm k = t
  rcases t with i | ⟨m, π, M, S⟩
  · refine ⟨if i = 0 then 1 else -1, 0, ?_, Nat.zero_le _, ?_⟩
    · split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    · show (if i = 0 then (1 : ℝ) else -1) = _
      split_ifs <;> simp
  · refine ⟨(-1) ^ (M.card + S.1.card), (m : ℕ) + 1, neg_one_pow_eq_or ℤ _,
      Nat.succ_le_of_lt m.isLt, ?_⟩
    show (-1 : ℝ) ^ (M.card + S.1.card) / (Nat.factorial ((m : ℕ) + 1) : ℝ) = _
    rw [Int.cast_pow, Int.cast_neg, Int.cast_one]

/-! ## Assembly -/

/-- Changing both declared widths along equalities preserves the computed function and every
property of networks stated uniformly in the widths. -/
theorem trN4_cast {M h₁ h₁' h₂ h₂' : ℕ} (e₁ : h₁ = h₁') (e₂ : h₂ = h₂')
    (net : Network M h₁ h₂) (P : ∀ {a b : ℕ}, Network M a b → Prop) :
    ∃ net' : Network M h₁' h₂', (∀ x, net'.eval x = net.eval x) ∧ (P net → P net') := by
  subst e₁
  subst e₂
  exact ⟨net, fun _ => rfl, id⟩

/-- **Theorem 2 of Tallavarjula–Rastegar, with the integrality claims.** For every `N ≥ 1`, a
zero-bias network with first hidden layer of width `firstWidth N = N.choose 2 + N + 1` and second
hidden layer of width `trSecondWidth N` computes `Maximum N`; its first-layer weights lie in
`{−1, 0, 1}`, its second-layer weights are integers, and its output weights are `±1 / r!` with
`r ≤ N − 1`. -/
theorem tr_net_integral (N : ℕ) [NeZero N] :
    ∃ net : Network N (firstWidth N) (trSecondWidth N),
      (∀ x, net.eval x = Maximum N x) ∧ net.HasZeroBiases ∧
      (∀ j i, net.W₁ j i = -1 ∨ net.W₁ j i = 0 ∨ net.W₁ j i = 1) ∧
      (∀ k j, ∃ z : ℤ, net.W₂ k j = z) ∧
      (∀ k, ∃ (s : ℤ) (r : ℕ), (s = 1 ∨ s = -1) ∧ r ≤ N - 1 ∧
        net.w₃ k = s / (Nat.factorial r : ℝ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos N)).symm⟩
  obtain ⟨net, hev, hP⟩ := trN4_cast (compactWidth_eq_firstWidth n) (card_trIndex n) (trNet n)
    (fun {a b} (net : Network (n + 1) a b) => net.HasZeroBiases ∧
      (∀ j i, net.W₁ j i = -1 ∨ net.W₁ j i = 0 ∨ net.W₁ j i = 1) ∧
      (∀ k j, ∃ z : ℤ, net.W₂ k j = z) ∧
      (∀ k, ∃ (s : ℤ) (r : ℕ), (s = 1 ∨ s = -1) ∧ r ≤ n + 1 - 1 ∧
        net.w₃ k = s / (Nat.factorial r : ℝ)))
  have h₃ : ∀ k, ∃ (s : ℤ) (r : ℕ), (s = 1 ∨ s = -1) ∧ r ≤ n + 1 - 1 ∧
      (trNet n).w₃ k = s / (Nat.factorial r : ℝ) := by
    intro k
    obtain ⟨s, r, hs, hr, hw⟩ := trNet_w₃_form n k
    exact ⟨s, r, hs, by rw [Nat.add_sub_cancel]; exact hr, hw⟩
  obtain ⟨hz, h₁, h₂, h₃'⟩ :=
    hP ⟨trNet_zeroBiases n, trNet_W₁_signs n, trNet_W₂_int n, h₃⟩
  refine ⟨net, fun x => ?_, hz, h₁, h₂, h₃'⟩
  rw [hev, trNet_eval]
  refine Eq.trans ?_ (maximum_eq_root_add_sum n x).symm
  simp only [shallow_identity]

/-! ## Sanity checks (`n = 1`, i.e. two inputs) -/

example : (trNet 1).W₁ (compactPosZeroIdx (n := 1)) 0 = 1 := by
  change (compactFeatureLayer 1).A (compactPosZeroIdx (n := 1)) 0 = 1
  unfold compactFeatureLayer compactPosZeroIdx
  rw [stack_A_castAdd]
  simp [rootSignRows]

example : (trNet 1).W₁ (compactNegZeroIdx (n := 1)) 0 = -1 := by
  change (compactFeatureLayer 1).A (compactNegZeroIdx (n := 1)) 0 = -1
  unfold compactFeatureLayer compactNegZeroIdx
  rw [stack_A_castAdd]
  simp [rootSignRows]

end MaxCaterpillar.TR

#print axioms MaxCaterpillar.TR.trNet_W₁_signs
#print axioms MaxCaterpillar.TR.trNet_W₂_int
#print axioms MaxCaterpillar.TR.trNet_w₃_form
#print axioms MaxCaterpillar.TR.tr_net_integral
