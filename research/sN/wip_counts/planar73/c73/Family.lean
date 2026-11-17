import research.sN.wip_counts.planar73.c73.Pad
import MaxCaterpillar.Fiber.Minimal63

/-! # Seven first-hidden-layer rows: the paired code plus one free row

`paired7 r g h a b` has the six rows of the ordinary paired code and a seventh row `r`.
Its three second-hidden-layer neurons are the two base neurons `g`, `h` (with seventh
coefficients `a`, `b`) and the comparison neuron of `Fiber.pairedNet`. For `r = 0`,
`a = b = 0` it is the padding of `Fiber.pairedNet g h`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73.C73

open BigOperators Frontier MaxCaterpillar.Fiber.Padding

/-- The paired code with a seventh first-hidden-layer row `r`. -/
noncomputable def paired7 (r : Point 4) (g h : Fin 6 → ℝ) (a b : ℝ) : Network 4 (6 + 1) 3 where
  W₁ := Fin.append maxFourNet.W₁ (fun _ : Fin 1 => r)
  b₁ := 0
  W₂ := fun k => Fin.append ((![g, h, pairedOuterCoefficients] : Fin 3 → Fin 6 → ℝ) k)
    (fun _ : Fin 1 => (![a, b, 0] : Fin 3 → ℝ) k)
  b₂ := 0
  w₃ := ![1, -1, 1]
  b₃ := 0

theorem paired7_zero (g h : Fin 6 → ℝ) :
    paired7 0 g h 0 0 = (pairedNet g h).padFirst 1 := by
  unfold paired7 Network.padFirst pairedNet
  congr 1
  all_goals first | rfl | (funext k; fin_cases k <;> rfl)

theorem paired6_activation (x : Point 4) (j : Fin 6) :
    relu (∑ i, maxFourNet.W₁ j i * x i) = pairedFeatures x j := by
  fin_cases j <;>
    simp [maxFourNet, pairedFeatures, Fin.sum_univ_succ, sub_eq_add_neg] <;> rfl

theorem pair_max_identity' (a b : ℝ) :
    relu (a - b) + relu b - relu (-b) = max a b := by
  have h := relu_sub_add b a
  rw [max_comm] at h
  linarith [relu_sub_relu_neg b]

theorem paired6_outer_sum (x : Point 4) :
    (∑ j, pairedOuterCoefficients j * pairedFeatures x j) =
      max (x 0) (x 1) - max (x 2) (x 3) := by
  norm_num [Fin.sum_univ_succ, pairedOuterCoefficients, pairedFeatures]
  linarith [pair_max_identity' (x 0) (x 1), pair_max_identity' (x 2) (x 3)]

theorem paired7_eval (r : Point 4) (g h : Fin 6 → ℝ) (a b : ℝ) (x : Point 4) :
    (paired7 r g h a b).eval x =
      relu ((∑ j, g j * pairedFeatures x j) + a * relu (lin r x)) -
      relu ((∑ j, h j * pairedFeatures x j) + b * relu (lin r x)) +
      relu (max (x 0) (x 1) - max (x 2) (x 3)) := by
  simp only [Network.eval, paired7, Pi.zero_apply, add_zero]
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, paired6_activation]
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, one_mul, neg_one_mul,
    Finset.univ_unique, Finset.sum_singleton, zero_mul, add_zero]
  rw [paired6_outer_sum]
  unfold lin
  ring

/-- The base identity: the two base neurons reconstruct `max (x 2) (x 3)`. -/
def BaseExact (r : Point 4) (g h : Fin 6 → ℝ) (a b : ℝ) : Prop :=
  ∀ x : Point 4, relu ((∑ j, g j * pairedFeatures x j) + a * relu (lin r x)) -
      relu ((∑ j, h j * pairedFeatures x j) + b * relu (lin r x)) = max (x 2) (x 3)

theorem paired7_exact {r : Point 4} {g h : Fin 6 → ℝ} {a b : ℝ} (hb : BaseExact r g h a b) :
    ∀ x, (paired7 r g h a b).eval x = Maximum 4 x := by
  intro x
  rw [paired7_eval, hb x, Maximum_four]
  have e := relu_sub_add (max (x 2) (x 3)) (max (x 0) (x 1))
  rw [max_comm (max (x 2) (x 3)) (max (x 0) (x 1))] at e
  linarith

theorem baseExact_of_paired7_exact {r : Point 4} {g h : Fin 6 → ℝ} {a b : ℝ}
    (he : ∀ x, (paired7 r g h a b).eval x = Maximum 4 x) : BaseExact r g h a b := by
  intro x
  have hx := he x
  rw [paired7_eval, Maximum_four] at hx
  have e := relu_sub_add (max (x 2) (x 3)) (max (x 0) (x 1))
  rw [max_comm (max (x 2) (x 3)) (max (x 0) (x 1))] at e
  linarith

/-- The exact network `paired7 r g h a b`. -/
noncomputable def paired7Fiber (r : Point 4) (g h : Fin 6 → ℝ) (a b : ℝ)
    (hb : BaseExact r g h a b) : ExactFiber 4 (6 + 1) 3 :=
  ⟨paired7 r g h a b, paired7_exact hb⟩

theorem continuous_paired7 {X : Type*} [TopologicalSpace X] {r : X → Point 4}
    {g h : X → Fin 6 → ℝ} {a b : X → ℝ} (hr : Continuous r) (hg : Continuous g)
    (hh : Continuous h) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => paired7 (r t) (g t) (h t) (a t) (b t)) := by
  apply (continuous_network_iff _).2
  refine ⟨?_, continuous_const, ?_, continuous_const, continuous_const, continuous_const⟩
  · apply continuous_pi
    intro j
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · simp only [paired7, Fin.append_left]
      exact continuous_const
    · simp only [paired7, Fin.append_right]
      exact hr
  · apply continuous_pi
    intro k
    apply continuous_pi
    intro j
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · simp only [paired7, Fin.append_left]
      fin_cases k
      · exact (continuous_apply j').comp hg
      · exact (continuous_apply j').comp hh
      · exact continuous_const
    · simp only [paired7, Fin.append_right]
      fin_cases k
      · exact ha
      · exact hb
      · exact continuous_const

/-- A continuous curve of parameters satisfying the base identity on `[0,1]` joins its
endpoints inside the exact fiber. -/
theorem joined_paired7 (r : ℝ → Point 4) (g h : ℝ → Fin 6 → ℝ) (a b : ℝ → ℝ)
    (hr : Continuous r) (hg : Continuous g) (hh : Continuous h) (ha : Continuous a)
    (hb : Continuous b)
    (hex : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → BaseExact (r t) (g t) (h t) (a t) (b t)) :
    Joined (paired7Fiber (r 0) (g 0) (h 0) (a 0) (b 0) (hex 0 le_rfl zero_le_one))
      (paired7Fiber (r 1) (g 1) (h 1) (a 1) (b 1) (hex 1 zero_le_one le_rfl)) := by
  refine ⟨{ toFun := fun t => paired7Fiber (r t) (g t) (h t) (a t) (b t) (hex t t.2.1 t.2.2)
            continuous_toFun := ?_
            source' := rfl
            target' := rfl }⟩
  exact ((continuous_paired7 hr hg hh ha hb).comp continuous_subtype_val).subtype_mk _

end MaxCaterpillar.Fiber.WipPlanar73.C73
