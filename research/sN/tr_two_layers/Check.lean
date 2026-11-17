import research.sN.tr_two_layers.F_Main

/-! # Exact-statement and axiom receipt for the TR relay headline theorems -/

open MaxCaterpillar MaxCaterpillar.TR

example (m : ℕ) (x : Fin (m + 1) → ℝ) : Fd m x = shallowSum m x :=
  MaxCaterpillar.TR.shallow_identity m x

example (N : ℕ) [NeZero N] :
    ∃ net : Network N (firstWidth N) (trSecondWidth N),
      (∀ x, net.eval x = Maximum N x) ∧ net.HasRationalWeights ∧ net.HasZeroBiases :=
  MaxCaterpillar.TR.tr_net N

/-! The first hidden layer width is `N.choose 2 + N + 1`; the second hidden layer widths of
eq. (1.3) for `N = 4, 5, 6`. -/
example (N : ℕ) : firstWidth N = N.choose 2 + N + 1 := rfl
example : trSecondWidth 4 = 84 := by decide
example : trSecondWidth 5 = 1134 := by decide
example : trSecondWidth 6 = 19878 := by decide

#check @MaxCaterpillar.TR.shallow_identity
#check @MaxCaterpillar.TR.tr_net
#print axioms MaxCaterpillar.TR.shallow_identity
#print axioms MaxCaterpillar.TR.tr_net
