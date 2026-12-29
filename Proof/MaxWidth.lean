import Proof.MaxWidth.Bounds
import Proof.MaxWidth.Price

namespace MaxWidth
open Filter Asymptotics

/-- For any subcubic first hidden width and any exponent, every exact
network eventually needs more second hidden neurons than that power. -/
theorem superpolynomial_second_width (a : ℕ → ℕ)
    (ha : (fun n => (a n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3)) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (b : ℕ) (net : Network n (a n) b),
      (∀ x, net.eval x = Maximum n x) → n^D < b := by
  exact strongSubcubic a ha D

end MaxWidth
