# Max4 fiber at the minimal widths (6,3): exactly 2 components

**Result (Lean-verified).** `MaxCaterpillar.Fiber.HasComponentCount 4 6 3 2`: the exact
fiber of ordinary `Network 4 6 3` (arbitrary real weights and biases) modulo positive
hidden-neuron rescalings and hidden/input permutations has exactly two connected components.

All files below compile with `lake env lean` (run on the compute nodes), contain no
`sorry` / `admit` / `native_decide` / `axiom`, and every theorem listed prints exactly
`[propext, Classical.choice, Quot.sound]` under `#print axioms` (see `Check.lean`).

## 1. Headline statements (file `Main.lean`, namespace `MaxCaterpillar.Fiber`)

    theorem max4_6_3_has_two_components : HasComponentCount 4 6 3 2

    theorem max4_6_3_component_count_eq_two :
        Nat.card (ConnectedComponents (SymmetryQuotient 4 6 3)) = 2

    theorem max4_6_3_components_explicit :
        (∀ net : ExactFiber 4 6 3,
          ((quotientMk net : SymmetryQuotient 4 6 3) : ConnectedComponents (SymmetryQuotient 4 6 3)) =
              (quotientMk C63.signedRep : SymmetryQuotient 4 6 3) ∨
          ((quotientMk net : SymmetryQuotient 4 6 3) : ConnectedComponents (SymmetryQuotient 4 6 3)) =
              (quotientMk C63.splitRep : SymmetryQuotient 4 6 3)) ∧
        ((quotientMk C63.signedRep : SymmetryQuotient 4 6 3) :
            ConnectedComponents (SymmetryQuotient 4 6 3)) ≠
          (quotientMk C63.splitRep : SymmetryQuotient 4 6 3)

`Check.lean` restates the headline with the project definitions unfolded,
`Nonempty (ConnectedComponents (Quotient (symmetrySetoid 4 6 3)) ≃ Fin 2)`, and prints the axioms.
There are no hypotheses; nonvacuity is witnessed by the two representatives, which are actual
elements of `ExactFiber 4 6 3`.

## 2. The two components

Write `A = max(x0,x1)`, `B = max(x2,x3)`. Both representatives have zero biases, first hidden
layer `relu(x0-x1), relu(x2-x3), relu(x1), relu(-x1), relu(x3), relu(-x3)`, output weights
`(1,-1,1)` and third second-hidden-layer neuron `relu(A - B)`.

* **Signed component**, representative `C63.signedRep` (`= can true (diag 1 1)`):
  the two other second-hidden-layer neurons are `relu(B)` and `relu(-B)`
  (`B = relu(x2-x3) + relu(x3) - relu(-x3)`), so `max = relu(B) - relu(-B) + relu(A-B)`.
* **Split component**, representative `C63.splitRep` (`= can false (diag 1 1)`):
  the two other neurons are `relu(relu(x2-x3) + relu(x3))` and `relu(relu(-x3))`,
  both always active, so `max = (relu(x2-x3)+relu(x3)) - relu(-x3) + relu(A-B)`.

**Separating invariant** (`Label.lean`). With the test point `x0 = (0,0,1,-1)`,

    Phi net = Σ_{π ∈ S4} Σ_k |w₃ k| · relu(Σ_j W₂ k j · relu(Σ_i W₁ j i · x0 (π i)))

(the "absolute" zero-bias evaluation, summed over coordinate permutations). `Phi` is continuous
on parameter space, ignores biases, and is invariant under all four symmetry generators.
`cS := Σ_π (|max(x2,x3)| + relu(max(x0,x1) - max(x2,x3)))(x0 ∘ π)`.

    theorem Phi_dichotomy (x : ExactFiber 4 6 3) : Phi x.val = cS ∨ cS + 2 ≤ Phi x.val
    theorem conn_signedRep_iff (x) : Conn x signedRep ↔ Phi x.val = cS
    theorem conn_splitRep_iff  (x) : Conn x splitRep  ↔ cS + 2 ≤ Phi x.val

(`Conn x y` := same connected component of the symmetry quotient.) In words: in the signed
component the two base neurons have disjoint activity (`relu(z1)+relu(z2) = |B|`), in the split
component the positive base neuron dominates `relu(x2-x3)` pointwise. This is the gap
`δ = -1` versus `δ ≥ 0` of the earlier notes (coefficient of `relu(x2-x3)` in the negative base
neuron), now proved for the whole fiber: `SignedBase` has `γ2 = -1`, `SplitBase` has `γ2 ≥ 0`.

The hidden and input permutations identify the candidates listed in the task hints as expected:
the count is 2 (not more, not fewer). The form `max = A + relu(B-A)` is the image of
`B + relu(A-B)` under the input permutation exchanging the two pairs; the two orientations
of the anchor code (det > 0 / det < 0) are identified by hidden permutations.

## 3. Proof structure and the Lean statements (namespace `MaxCaterpillar.Fiber.C63`)

| file | content |
|---|---|
| `Base.lean` | `base_classification`: pure real analysis. If `relu(N1 e + α1 q + γ1 r) - relu(N2 e + α2 q + γ2 r) = r + X e` for all `q r ≥ 0` and all `e` (`N1 N2` positively homogeneous, `X` linear nonzero) then `SignedBase` (`γ2=-1, γ1=1, α1=α2=0, N1=X, N2=-X` where `X<0`, `N2≤0` where `X≥0`) or `SplitBase` (`γ2≥0, γ1=1+γ2, α1=α2≥0, N1≥0, N1 = X + relu N2`, and `N2≥0` or `γ2=α2=0`). |
| `Forms.lean` | `BaseForm U n` (first matrix `Paired.pairedRows U`, zero biases, `w₃=(1,-1,1)`, neuron 2 = `A-B`), forms `SForm`, `P1Form`, `P2Form`; `SForm.exact`, `P1Form.exact`, `P2Form.exact`; `BaseForm.classify : BaseForm U n → (∀ x, n.eval x = Maximum 4 x) → SForm U n ∨ P1Form U n ∨ P2Form U n`. |
| `Compare.lean` | `exists_comparison`: every exact zero-bias net with `W₁ = pairedRows U` has a second-hidden-layer neuron `k0` with `W₂ k0 0 ≠ 0`, `W₂ k0 0 + W₂ k0 1 = 0`, `w₃ k0 * |W₂ k0 0| = 1`, intercept `= W₂ k0 0 * (a-b)` (uses the library atom balance `atomBalance_of_two_increment_max`). |
| `Normalize.lean` | `normalize (x : ExactFiber 4 6 3) (hz : x.val.HasZeroBiases) : ∃ U, cdet U ≠ 0 ∧ ∃ y, EqvGen SymmetryStep x y ∧ BaseForm U y.val` (symmetries only; uses `Padding.max4_6_3_paired` of the sibling team). |
| `Label.lean` | `Phi`, `cS`, `Phi_sym`, `continuous_Phi`, `SForm.Phi_eq`, `P1Form.Phi_ge`, `P2Form.Phi_ge`, `Phi_dichotomy`. |
| `Paths.lean` | `Conn`, `ConnN`; forms S and P1 over a fixed code are convex in `W₂` (`SForm.connN`, `P1Form.connN`); hybrid to split (`P2Form.connN_hyb`); canonical nets `canonS`, `canonP` (`canonS_form`, `canonP_form`); `BaseForm.connN_canon`. |
| `MovesSym.lean` (generated by `gen_moves_sym.py`, kernel-checked) | the hidden permutations `p23`, `p45`, `pSw` map canonical nets to canonical nets over the code with a negated row / swapped rows. |
| `Moves.lean` | `move` (path of canonical nets along a segment of invertible codes), `move_row0/1`, `move_neg0/1`, `move_swp`, `can_connN (sg) (U) (h : cdet U ≠ 0) : ConnN (can sg U) (can sg (diag 1 1))`. |
| `Main.lean` | `conn_cases`, `lab`, `continuous_lab`, `not_conn_reps`, `componentsEquivBool`, headline theorems. |
| `Check.lean` | unfolded restatement, axioms, and the raw-fiber corollary below. |

## 4. Raw fiber (before the quotient) -- only a partial statement

    theorem max4_6_3_raw_representatives_separated :
        ((C63.signedRep : ExactFiber 4 6 3) : ConnectedComponents (ExactFiber 4 6 3)) ≠
          (C63.splitRep : ExactFiber 4 6 3)
    theorem max4_6_3_raw_fiber_not_preconnected : ¬ PreconnectedSpace (ExactFiber 4 6 3)

## 5. NOT proved (no Lean statement; do not cite)

* `Nat.card (ConnectedComponents (ExactFiber 4 6 3))`: the number of components of the fiber
  before the quotient is not determined (only: at least two components exist; it is not even
  proved here that the number is finite). Hidden and input permutations are expected to
  produce many raw components; no claim is made.
* Path-connectedness of each quotient component is not stated as a theorem (the proof joins
  every point to a representative by paths and symmetry identifications, but only the
  connected-component statement is recorded).
* Nothing about other architectures.

## 6. Dependencies outside this directory

Compiled library modules `MaxCaterpillar.Fiber.*` (`Symmetry`, `Bias`, `Components`,
`Count65.Paired.PhysicalAtoms`, `Count65.Paired.QuotientPaths`) and the sibling module
`research.sN.fiber_padding.Max4General` (`Padding.max4_6_3_paired`: every exact (6,3)
network has a paired first matrix). All are covered by the axiom check of the headline.
