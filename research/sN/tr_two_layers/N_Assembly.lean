import research.sN.tr_two_layers.N_Network
import research.sN.tr_two_layers.N_Telescope

/-! # Lane N, step N3: conditional assembly

Given the shallow identity `Fd m = shallowSum m` for every level `m`, the network `trNet n` of
step N2 computes `Maximum (n + 1)`: by `trNet_eval` it computes the root coordinate plus the
shallow sums of the local inputs, and by the telescoping `maximum_eq_root_add_sum` of step N1 the
maximum is the root coordinate plus the incremental maxima `Fd m` of the same local inputs.  The
declared widths are cast with `compactWidth_eq_firstWidth n` (first hidden layer) and
`card_trIndex n` (second hidden layer).
-/

open BigOperators

namespace MaxCaterpillar.TR

open MaxNN.Caterpillar.Corrections

/-- Changing both declared widths along equalities preserves the computed function, rational
weights and zero biases (the casts of `Network.cast_first_*`, `Network.cast_second_*`). -/
theorem trN3_cast {M h₁ h₁' h₂ h₂' : ℕ} (e₁ : h₁ = h₁') (e₂ : h₂ = h₂')
    (net : Network M h₁ h₂) :
    ∃ net' : Network M h₁' h₂', (∀ x, net'.eval x = net.eval x) ∧
      (net.HasRationalWeights → net'.HasRationalWeights) ∧
      (net.HasZeroBiases → net'.HasZeroBiases) := by
  refine ⟨e₂ ▸ (e₁ ▸ net : Network M h₁' h₂), fun x => ?_, fun hr => ?_, fun hz => ?_⟩
  · rw [Network.cast_second_eval, Network.cast_first_eval]
  · exact (Network.cast_second_props e₂ _).1 ((Network.cast_first_props e₁ _).1 hr)
  · exact (Network.cast_second_props e₂ _).2 ((Network.cast_first_props e₁ _).2 hz)

/-- **Conditional assembly (N3).** If the shallow identity holds at every level, then for every
`N ≥ 1` there is a zero-bias network with rational weights, first hidden layer of width
`firstWidth N = N.choose 2 + N + 1` and second hidden layer of width `trSecondWidth N`, that
computes `Maximum N`. -/
theorem tr_net_of_shallow (hS : ∀ m (x : Fin (m + 1) → ℝ), Fd m x = shallowSum m x) (N : ℕ)
    [NeZero N] :
    ∃ net : Network N (firstWidth N) (trSecondWidth N),
      (∀ x, net.eval x = Maximum N x) ∧ net.HasRationalWeights ∧ net.HasZeroBiases := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos N)).symm⟩
  obtain ⟨net, hev, hrat, hzero⟩ :=
    trN3_cast (compactWidth_eq_firstWidth n) (card_trIndex n) (trNet n)
  refine ⟨net, fun x => ?_, hrat (trNet_rational n), hzero (trNet_zeroBiases n)⟩
  rw [hev, trNet_eval]
  refine Eq.trans ?_ (maximum_eq_root_add_sum n x).symm
  simp only [hS]

/-! Sanity check (`N = 2`, i.e. `n = 1`, the only level is `m = 0`): the declared widths are
`firstWidth 2 = 4` and `trSecondWidth 2 = 2 + 0! (4 − 3) = 3`. -/
example : firstWidth 2 = 4 := rfl
example : trSecondWidth 2 = 3 := by decide

#print axioms trN3_cast
#print axioms tr_net_of_shallow

end MaxCaterpillar.TR
