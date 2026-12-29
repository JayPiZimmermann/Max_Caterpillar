import Proof.Profile
open BigOperators Finset Real
open Exchange.Counting.Perm.Strong.Density
open scoped Classical
noncomputable section
namespace MaxWidth
variable {n a b : ℕ}

/-- Distinct nonempty supports of the zero-sum rows of the first weight matrix. -/
def supports (net : Network n a b) : Finset (Finset (Fin n)) :=
  univ.filter fun R : Finset (Fin n) => 0 < R.card ∧ rows net R

def supportCount (net : Network n a b) (U : Finset (Fin n)) :=
  ((supports net).filter (· ⊆ U)).card

/-- One inequality, simultaneous over every subset of at least four input labels. -/
def SupportLaw (net : Network n a b) : Prop :=
  ∀ U : Finset (Fin n), 4 ≤ U.card →
    (U.card:ℝ)^3 < (10000^2:ℝ) * supportCount net U *
      (log b / log U.card)^2

end MaxWidth
