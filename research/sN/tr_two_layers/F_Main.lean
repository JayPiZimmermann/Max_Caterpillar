import research.sN.tr_two_layers.F_Shallow
import research.sN.tr_two_layers.N_Assembly

/-! # Lane F: Theorem 2 of Tallavarjula–Rastegar

For every `N ≥ 1`, the maximum of `N` real inputs is computed exactly by a zero-bias ReLU network
with rational weights and two hidden layers: the first hidden layer has width
`firstWidth N = N.choose 2 + N + 1` and the second hidden layer has width
`trSecondWidth N = 2 + ∑_{r=1}^{N−1} (r−1)! (4^r − 3^r)`.  This is the conditional assembly
`tr_net_of_shallow` (N3) discharged by the shallow identity `shallow_identity`.
-/

namespace MaxCaterpillar.TR

/-- **Theorem 2 of Tallavarjula–Rastegar, width and rationality part.** An explicit two-hidden-layer
zero-bias network with rational weights, first hidden layer of width `N.choose 2 + N + 1` and
second hidden layer of width `2 + ∑_{r=1}^{N−1} (r−1)! (4^r − 3^r)`, computes `Maximum N`.  The
widths are exact, not upper bounds, and `N = 1` is included.  The paper's integrality claims
(first-layer weights in `{−1, 0, 1}`, integer second-layer weights, output weights `±1/r!`) are
not part of this statement. -/
theorem tr_net (N : ℕ) [NeZero N] :
    ∃ net : Network N (firstWidth N) (trSecondWidth N),
      (∀ x, net.eval x = Maximum N x) ∧ net.HasRationalWeights ∧ net.HasZeroBiases :=
  tr_net_of_shallow shallow_identity N

#print axioms tr_net

end MaxCaterpillar.TR
