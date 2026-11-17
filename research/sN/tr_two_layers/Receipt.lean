import research.sN.tr_two_layers.F_Main

/-! # Coordinator receipt for the Tallavarjula–Rastegar network (2026-11-14)

Restates the two headline theorems by `example`, checks the width formula and the
table values of the paper, and prints the axioms.  Imported by nobody. -/

open BigOperators MaxCaterpillar MaxCaterpillar.TR

/-- Theorem 2 of Tallavarjula–Rastegar (width and rationality part), in the repository's model. -/
example (N : ℕ) [NeZero N] :
    ∃ net : Network N (firstWidth N) (trSecondWidth N),
      (∀ x, net.eval x = Maximum N x) ∧ net.HasRationalWeights ∧ net.HasZeroBiases :=
  tr_net N

/-- Theorem 11 of the paper: the incremental maximum is the signed average of the sources. -/
example (m : ℕ) (x : Fin (m + 1) → ℝ) : Fd m x = shallowSum m x := shallow_identity m x

/-- The incremental maximum is `relu (−max)`; the first width is the caterpillar first width. -/
example (m : ℕ) (x : Fin (m + 1) → ℝ) : Fd m x = relu (-(Maximum (m + 1) x)) := rfl
example (N : ℕ) : firstWidth N = N.choose 2 + N + 1 := rfl
example (N : ℕ) : trSecondWidth N =
    2 + ∑ m in Finset.range (N - 1), Nat.factorial m * (4 ^ (m + 1) - 3 ^ (m + 1)) := rfl

/-- Table 1 of the paper. -/
example : trSecondWidth 2 = 3 := by decide
example : trSecondWidth 3 = 10 := by decide
example : trSecondWidth 4 = 84 := by decide
example : trSecondWidth 5 = 1134 := by decide
example : trSecondWidth 6 = 19878 := by decide
example : firstWidth 5 = 16 := by decide

-- For comparison, the caterpillar second widths (expected `314`, `9702`, `315872`).
#eval secondWidth 4
#eval secondWidth 5
#eval secondWidth 6

#print axioms MaxCaterpillar.TR.tr_net
#print axioms MaxCaterpillar.TR.shallow_identity
#print axioms MaxCaterpillar.TR.laplace_uniqueness
#print axioms MaxCaterpillar.TR.chain_identity
