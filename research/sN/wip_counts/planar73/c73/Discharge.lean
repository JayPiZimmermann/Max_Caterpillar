import research.sN.wip_counts.planar73.c73.Reducible
import research.sN.fiber_counts.c63.Main

/-! # Discharging the (6,3) hypotheses of `Reducible.lean`

The sibling module `research.sN.fiber_counts.c63.Main` proves that the (6,3) symmetry
quotient has exactly two components, read off from the invariant `C63.Phi`. Here
`maxFourNet` is shown to be in signed form and `splitNet 0` in split form, hence
`[sgn63] ≠ [spl63]` and every (6,3) component is one of the two. Consequences
(unconditional):

* `padFC_const_7_3` : the padding map `π₀ Q(6,3) → π₀ Q(7,3)` is constant;
* `max4_7_3_reducible_unique` : exactly one reducible component at (7,3);
* `max4_7_3_count_one_iff` : `HasComponentCount 4 7 3 1 ↔` every component is reducible.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73.C73

open BigOperators Frontier MaxCaterpillar.Fiber.Padding MaxCaterpillar.Fiber.WipPlanar73.C74
open MaxCaterpillar.Fiber.Count65.Paired

theorem maxFourNet_W₁ : maxFourNet.W₁ = pairedRows (C63.diag 1 1) := by
  funext j i
  fin_cases j <;> fin_cases i <;> simp [maxFourNet, pairedRows, C63.diag]

theorem maxFourNet_zeroBiases : maxFourNet.HasZeroBiases := ⟨rfl, rfl, rfl⟩

theorem splitNet_zero_W₂ :
    (splitNet 0).W₂ = ![![0, 1, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1], pairedOuterCoefficients] := by
  show ![fun j => (![0, 1, 0, 0, 1, 0] : Fin 6 → ℝ) j + (0 : Fin 6 → ℝ) j,
      fun j => (![0, 0, 0, 0, 0, 1] : Fin 6 → ℝ) j + (0 : Fin 6 → ℝ) j,
      pairedOuterCoefficients] = _
  simp only [Pi.zero_apply, add_zero]


theorem codeIntercept_diag {m : ℕ} (W : Fin m → Fin 6 → ℝ) (a b : ℝ) (k : Fin m) :
    codeIntercept W (C63.diag 1 1) a b k =
      W k 2 * relu a + W k 3 * relu (-a) + W k 4 * relu b + W k 5 * relu (-b) := by
  have e1 : (C63.diag 1 1) 0 0 * a + (C63.diag 1 1) 0 1 * b = a := by
    show (1 : ℝ) * a + 0 * b = a
    ring
  have e2 : (C63.diag 1 1) 1 0 * a + (C63.diag 1 1) 1 1 * b = b := by
    show (0 : ℝ) * a + 1 * b = b
    ring
  unfold codeIntercept
  rw [e1, e2]

theorem maxFourNet_baseForm : C63.BaseForm (C63.diag 1 1) maxFourNet where
  hW := maxFourNet_W₁
  hb := maxFourNet_zeroBiases
  hw := rfl
  c0 := rfl
  c1 := rfl
  cI := by
    intro a b
    rw [codeIntercept_diag]
    show (1 : ℝ) * relu a + (-1) * relu (-a) + (-1) * relu b + 1 * relu (-b) = a - b
    linarith [relu_sub_relu_neg a, relu_sub_relu_neg b]

theorem maxFourNet_SForm : C63.SForm (C63.diag 1 1) maxFourNet where
  toBaseForm := maxFourNet_baseForm
  a0 := rfl
  a1 := rfl
  b0 := rfl
  b1 := rfl
  n1 := by
    intro a b
    rw [codeIntercept_diag]
    show (0 : ℝ) * relu a + 0 * relu (-a) + 1 * relu b + (-1) * relu (-b) = b
    linarith [relu_sub_relu_neg b]
  n2neg := by
    intro a b _
    rw [codeIntercept_diag]
    show (0 : ℝ) * relu a + 0 * relu (-a) + (-1) * relu b + 1 * relu (-b) = -b
    linarith [relu_sub_relu_neg b]
  n2pos := by
    intro a b hb
    rw [codeIntercept_diag]
    show (0 : ℝ) * relu a + 0 * relu (-a) + (-1) * relu b + 1 * relu (-b) ≤ 0
    linarith [relu_sub_relu_neg b]

theorem splitNet_zero_baseForm : C63.BaseForm (C63.diag 1 1) (splitNet 0) where
  hW := maxFourNet_W₁
  hb := ⟨rfl, rfl, rfl⟩
  hw := rfl
  c0 := by rw [splitNet_zero_W₂]; rfl
  c1 := by rw [splitNet_zero_W₂]; rfl
  cI := by
    intro a b
    rw [codeIntercept_diag, splitNet_zero_W₂]
    show (1 : ℝ) * relu a + (-1) * relu (-a) + (-1) * relu b + 1 * relu (-b) = a - b
    linarith [relu_sub_relu_neg a, relu_sub_relu_neg b]

theorem splitNet_zero_P1Form : C63.P1Form (C63.diag 1 1) (splitNet 0) where
  toBaseForm := splitNet_zero_baseForm
  b1nn := by rw [splitNet_zero_W₂]; exact le_refl (0 : ℝ)
  a1 := by
    rw [splitNet_zero_W₂]
    show (1 : ℝ) = 1 + 0
    norm_num
  a0 := by rw [splitNet_zero_W₂]; rfl
  b0nn := by rw [splitNet_zero_W₂]; exact le_refl (0 : ℝ)
  n1nn := by
    intro a b
    rw [codeIntercept_diag, splitNet_zero_W₂]
    show 0 ≤ (0 : ℝ) * relu a + 0 * relu (-a) + 1 * relu b + 0 * relu (-b)
    linarith [relu_nonneg b]
  n2nn := by
    intro a b
    rw [codeIntercept_diag, splitNet_zero_W₂]
    show 0 ≤ (0 : ℝ) * relu a + 0 * relu (-a) + 0 * relu b + 1 * relu (-b)
    linarith [relu_nonneg (-b)]
  diff := by
    intro a b
    rw [codeIntercept_diag, codeIntercept_diag, splitNet_zero_W₂]
    show (0 : ℝ) * relu a + 0 * relu (-a) + 1 * relu b + 0 * relu (-b) -
      ((0 : ℝ) * relu a + 0 * relu (-a) + 0 * relu b + 1 * relu (-b)) = b
    linarith [relu_sub_relu_neg b]

/-- `maxFourNet` lies in the signed component of the (6,3) quotient. -/
theorem conn_sgn63 : C63.Conn sgn63 C63.signedRep :=
  (C63.conn_signedRep_iff sgn63).2 maxFourNet_SForm.Phi_eq

/-- `splitNet 0` lies in the split component of the (6,3) quotient. -/
theorem conn_spl63 : C63.Conn spl63 C63.splitRep :=
  (C63.conn_splitRep_iff spl63).2 splitNet_zero_P1Form.Phi_ge

/-- **The signed network `maxFourNet` and the split network `splitNet 0` lie in different
components of the (6,3) symmetry quotient.** -/
theorem sgn63_ne_spl63 :
    (ConnectedComponents.mk (quotientMk sgn63) :
        ConnectedComponents (SymmetryQuotient 4 6 3)) ≠ ConnectedComponents.mk (quotientMk spl63) := by
  intro h
  apply C63.not_conn_reps
  have h1 : C63.Conn C63.signedRep sgn63 := conn_sgn63.symm
  have h2 : C63.Conn sgn63 spl63 := h
  exact (h1.trans h2).trans conn_spl63

/-- **Every component of the (6,3) quotient is the component of `maxFourNet` or of
`splitNet 0`.** -/
theorem two_classes_6_3 (G : ConnectedComponents (SymmetryQuotient 4 6 3)) :
    G = ConnectedComponents.mk (quotientMk sgn63) ∨
      G = ConnectedComponents.mk (quotientMk spl63) := by
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe G
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  rcases C63.conn_cases x with h | h
  · left
    exact (show C63.Conn x sgn63 from h.trans conn_sgn63.symm)
  · right
    exact (show C63.Conn x spl63 from h.trans conn_spl63.symm)

/-- **The padding map `π₀ Q(6,3) → π₀ Q(7,3)` is constant.** -/
theorem padFC_const_7_3 (G : ConnectedComponents (SymmetryQuotient 4 6 3)) :
    (padFC G : ConnectedComponents (SymmetryQuotient 4 7 3)) =
      padFC (ConnectedComponents.mk (quotientMk sgn63)) := by
  rcases two_classes_6_3 G with rfl | rfl
  · rfl
  · exact padFC_sgn63_eq_spl63.symm

/-- The padding map on components from (6,3) to (7,3) is not injective. -/
theorem padFC_not_injective_7_3 : ¬ Function.Injective (padFC (N := 4) (h₁ := 6) (h₂ := 3)) :=
  padFC_not_injective_of_ne sgn63_ne_spl63

/-- **(7,3): there is exactly one reducible component** (one component containing an exact
network with a removable hidden neuron). -/
theorem max4_7_3_reducible_unique :
    ∃! C : ConnectedComponents (SymmetryQuotient 4 7 3), IsReducibleComponent C :=
  max4_7_3_reducible_unique_of_two two_classes_6_3

/-- The reducible component of the (7,3) quotient is the component of the padded
`maxFourNet`. -/
theorem max4_7_3_reducible_iff_eq (C : ConnectedComponents (SymmetryQuotient 4 7 3)) :
    IsReducibleComponent C ↔ C = padFC (ConnectedComponents.mk (quotientMk sgn63)) := by
  constructor
  · intro hC
    obtain ⟨G, rfl⟩ := (max4_7_3_reducible_iff C).1 hC
    exact padFC_const_7_3 G
  · rintro rfl
    exact reducible_padFC_sgn63

/-- **(7,3): the quotient is connected iff every component is reducible.** -/
theorem max4_7_3_count_one_iff :
    HasComponentCount 4 7 3 1 ↔
      ∀ C : ConnectedComponents (SymmetryQuotient 4 7 3), IsReducibleComponent C :=
  max4_7_3_count_one_iff_of_two two_classes_6_3

/-- (8,3): the reducible components are the padding images of the (7,3) components; the
image of the reducible (7,3) component is a single component. -/
theorem max4_8_3_reducible_of_reducible_7_3
    (E : ConnectedComponents (SymmetryQuotient 4 7 3)) (hE : IsReducibleComponent E) :
    (padFC E : ConnectedComponents (SymmetryQuotient 4 8 3)) =
      padFC (padFC (ConnectedComponents.mk (quotientMk sgn63))) := by
  rw [(max4_7_3_reducible_iff_eq E).1 hE]

/-- (8,3), conditional only on the open (7,3) statement. -/
theorem max4_8_3_reducible_unique_of_7_3
    (h73 : ∀ E : ConnectedComponents (SymmetryQuotient 4 7 3), IsReducibleComponent E) :
    ∃! C : ConnectedComponents (SymmetryQuotient 4 8 3), IsReducibleComponent C :=
  max4_8_3_reducible_unique_of_two two_classes_6_3 h73

end MaxCaterpillar.Fiber.WipPlanar73.C73
