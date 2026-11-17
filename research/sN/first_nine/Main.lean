import research.sN.first_nine.Assembly
import research.sN.first_nine.Rectangle
import research.sN.first_nine.ct.Final
import research.sN.max5_optimal_20261103.construction.nine_eleven.Physical

/-!
# The minimal first hidden width for the maximum of five inputs is nine

Final combination of the three parts of the proof:

* `Assembly.lean`: `SixRowsClassification → CoverCardGeFive → BowtieRectangle →` every network
  computing the maximum of five inputs has first hidden width at least nine;
* `Rectangle.lean`: `bowtieRectangle : BowtieRectangle`;
* `ct/Final.lean`: `CT.sixRowsClassification : SixRowsClassification` and
  `CT.coverCardGeFive : CoverCardGeFive`.

The matching construction is the network of widths `(9, 11)` in
`research/sN/max5_optimal_20261103/construction/nine_eleven/Physical.lean`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Frontier.FirstNine

/-- **First width nine, bias-free form.** Every bias-free two-hidden-layer ReLU network that
computes the maximum of five inputs on every real input has first hidden width at least nine. -/
theorem ZNet.first_width_ge_nine_max5 {h₁ h₂ : ℕ} (net : ZNet 5 h₁ h₂)
    (h : ∀ x, net.eval x = Maximum 5 x) : 9 ≤ h₁ :=
  ZNet.first_width_ge_nine_of CT.sixRowsClassification CT.coverCardGeFive bowtieRectangle net h

/-- **First width nine.** Every ordinary two-hidden-layer ReLU network (arbitrary real weights
and biases, no skip connections) that computes the maximum of five inputs on every real input
has first hidden width at least nine. -/
theorem first_width_ge_nine_max5 {h₁ h₂ : ℕ} (net : Network 5 h₁ h₂)
    (h : ∀ x, net.eval x = Maximum 5 x) : 9 ≤ h₁ :=
  first_width_ge_nine_of CT.sixRowsClassification CT.coverCardGeFive bowtieRectangle net h

/-- **The minimal first hidden width for the maximum of five inputs is nine.** A network with
first hidden width nine computes the maximum of five inputs, and every network computing it has
first hidden width at least nine. -/
theorem max5_min_first_width :
    (∃ h₂ : ℕ, ∃ net : Network 5 9 h₂, ∀ x, net.eval x = Maximum 5 x) ∧
    (∀ (h₁ h₂ : ℕ) (net : Network 5 h₁ h₂), (∀ x, net.eval x = Maximum 5 x) → 9 ≤ h₁) :=
  ⟨⟨11, MaxCaterpillar.Max5Optimal.NineEleven.network,
      MaxCaterpillar.Max5Optimal.NineEleven.network_correct⟩,
    fun _ _ net h => first_width_ge_nine_max5 net h⟩

#check @ZNet.first_width_ge_nine_max5
#check @first_width_ge_nine_max5
#check @max5_min_first_width
#print axioms ZNet.first_width_ge_nine_max5
#print axioms first_width_ge_nine_max5
#print axioms max5_min_first_width

end MaxCaterpillar.Frontier.FirstNine
