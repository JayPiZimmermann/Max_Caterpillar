import research.sN.wip_counts.pp73.Main

/-! # pp73: check of the headline `pp73` -/

set_option autoImplicit false

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber

namespace MaxCaterpillar.Fiber.WipPP73

-- the shared interface, verbatim
example (net : Network 4 7 3) : CForm net ↔
    (net.HasZeroBiases ∧ ∃ (c : Fin 3) (j0 k0 : Fin 7) (ca cb μ : ℝ), 0 < ca ∧ 0 < cb ∧ 0 < μ ∧
      net.W₁ j0 = ![ca, -ca, 0, 0] ∧ net.W₁ k0 = ![0, 0, cb, -cb] ∧ net.w₃ c * μ = 1 ∧
      ∀ x : Fin 4 → ℝ, (∑ j, net.W₂ c j * relu (∑ i, net.W₁ j i * x i)) =
        μ * (max (x 0) (x 1) - max (x 2) (x 3))) := Iff.rfl

-- the reference network is the padded `maxFourNet`
example : (WipPlanar73.ref73 : ExactFiber 4 7 3).val = maxFourNet.padFirst 1 := rfl

-- nonvacuity: the reference network itself is in comparator form
example : CForm (WipPlanar73.ref73 : ExactFiber 4 7 3).val := by
  have hW1 : (maxFourNet.padFirst 1).W₁ = ![![1, -1, 0, 0], ![0, 0, 1, -1], ![0, 1, 0, 0],
      ![0, -1, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, -1], ![0, 0, 0, 0]] := by
    funext j i
    fin_cases j <;> fin_cases i <;> rfl
  have hb1 : (maxFourNet.padFirst 1).b₁ = 0 := by
    funext j
    fin_cases j <;> rfl
  refine ⟨⟨hb1, rfl, rfl⟩, 2, 0, 1, 1, 1, 1, one_pos, one_pos, one_pos, ?_, ?_, ?_, ?_⟩
  · show (maxFourNet.padFirst 1).W₁ 0 = _
    rw [hW1]; rfl
  · show (maxFourNet.padFirst 1).W₁ 1 = _
    rw [hW1]; rfl
  · show (maxFourNet.padFirst 1).w₃ 2 * 1 = 1
    simp [Network.padFirst, maxFourNet]
  · intro x
    have L : ∀ j, (∑ i, (maxFourNet.padFirst 1).W₁ j i * x i) =
        lin ((maxFourNet.padFirst 1).W₁ j) x := fun j => rfl
    show ∑ j, (maxFourNet.padFirst 1).W₂ 2 j * relu (∑ i, (maxFourNet.padFirst 1).W₁ j i * x i) =
      1 * (max (x 0) (x 1) - max (x 2) (x 3))
    simp only [L]
    rw [Fin.sum_univ_seven]
    have r0 : (maxFourNet.padFirst 1).W₁ 0 = ![1, -1, 0, 0] := rfl
    have r1 : (maxFourNet.padFirst 1).W₁ 1 = ![0, 0, 1, -1] := rfl
    have r2 : (maxFourNet.padFirst 1).W₁ 2 = ![0, 1, 0, 0] := rfl
    have r3 : (maxFourNet.padFirst 1).W₁ 3 = ![0, -1, 0, 0] := rfl
    have r4 : (maxFourNet.padFirst 1).W₁ 4 = ![0, 0, 0, 1] := rfl
    have r5 : (maxFourNet.padFirst 1).W₁ 5 = ![0, 0, 0, -1] := rfl
    have w0 : (maxFourNet.padFirst 1).W₂ 2 0 = 1 := rfl
    have w1 : (maxFourNet.padFirst 1).W₂ 2 1 = -1 := rfl
    have w2 : (maxFourNet.padFirst 1).W₂ 2 2 = 1 := rfl
    have w3 : (maxFourNet.padFirst 1).W₂ 2 3 = -1 := rfl
    have w4 : (maxFourNet.padFirst 1).W₂ 2 4 = -1 := rfl
    have w5 : (maxFourNet.padFirst 1).W₂ 2 5 = 1 := rfl
    have w6 : (maxFourNet.padFirst 1).W₂ 2 6 = 0 := rfl
    rw [r0, r1, r2, r3, r4, r5, w0, w1, w2, w3, w4, w5, w6, lin4, lin4, lin4, lin4, lin4, lin4]
    have h1 := relu_sub_relu_neg (x 1)
    have h3 := relu_sub_relu_neg (x 3)
    have m1 := max_rel (x 0) (x 1)
    have m2 := max_rel (x 2) (x 3)
    have e0 : relu (1 * x 0 + -1 * x 1 + 0 * x 2 + 0 * x 3) = relu (x 0 - x 1) := by
      congr 1; ring
    have e1 : relu (0 * x 0 + 0 * x 1 + 1 * x 2 + -1 * x 3) = relu (x 2 - x 3) := by
      congr 1; ring
    have e2 : relu (0 * x 0 + 1 * x 1 + 0 * x 2 + 0 * x 3) = relu (x 1) := by
      congr 1; ring
    have e3 : relu (0 * x 0 + -1 * x 1 + 0 * x 2 + 0 * x 3) = relu (-x 1) := by
      congr 1; ring
    have e4 : relu (0 * x 0 + 0 * x 1 + 0 * x 2 + 1 * x 3) = relu (x 3) := by
      congr 1; ring
    have e5 : relu (0 * x 0 + 0 * x 1 + 0 * x 2 + -1 * x 3) = relu (-x 3) := by
      congr 1; ring
    rw [e0, e1, e2, e3, e4, e5]
    linear_combination h1 - h3 - m1 + m2

-- the headline
example (net : ExactFiber 4 7 3) (h : CForm net.val) :
    (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk WipPlanar73.ref73) :=
  pp73 net h

#print axioms pp73

end MaxCaterpillar.Fiber.WipPP73
