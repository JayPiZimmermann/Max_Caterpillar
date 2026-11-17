import research.sN.wip_counts.sep66.MixedClosed
import MaxCaterpillar.Fiber.Mixed65.Construction
import MaxCaterpillar.Fiber.Star65.Construction
import MaxCaterpillar.Frontier.Constructions

/-! # Lower bounds on the number of components at first width six

Three pairwise distinct components at every second width `5 + m`: padded star (branch I,
`r = 1`), padded paired (the `(6,3)` network), padded mixed (chart A, `t = k = 1`).

* star versus the rest: the star-type sector is clopen (`component_ne_of_inX`);
* mixed versus paired: the mixed sector is clopen (`component_ne_of_mixed`), because the
  coefficient divergence bound holds for every number of gates (`any_gate_coefficient_bound`).

Headlines: `max4_6_6_components_ge`, `max4_6_7_components_ge` (`k = 3`), instances of
`max4_6_components_ge_three`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipSep66

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Count65

/-- An injective map from `Fin 3` given three pairwise distinct values. -/
theorem injective_fin3 {α : Type*} (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (![a, b, c] : Fin 3 → α) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact absurd hij hab
    | exact absurd hij hac
    | exact absurd hij hbc
    | exact absurd hij.symm hab
    | exact absurd hij.symm hac
    | exact absurd hij.symm hbc

/-- The star representative: branch I at `r = 1`, padded by `m` zero second-layer neurons. -/
noncomputable def starPad (m : ℕ) : Network 4 6 (5 + m) :=
  (Star65.branchINet 1 0).padSecond m

theorem starPad_exact (m : ℕ) : ∀ x, (starPad m).eval x = Maximum 4 x := by
  intro x
  rw [starPad, Network.padSecond_eval]
  exact Star65.branchINet_eval one_pos le_rfl le_rfl x

theorem starPad_inX (m : ℕ) : InX (starPad m) := by
  left
  refine ⟨1, one_pos, le_rfl, fun _ => 1, fun _ => one_pos, Equiv.refl _, Equiv.refl _, ?_⟩
  intro j i
  rw [one_mul]
  rfl

/-- The mixed representative: chart A at `t = k = 1`, padded by `m` zero second-layer neurons. -/
noncomputable def mixedPad (m : ℕ) : Network 4 6 (5 + m) :=
  (Mixed65.branchANet 1 1).padSecond m

theorem mixedPad_exact (m : ℕ) : ∀ x, (mixedPad m).eval x = Maximum 4 x := by
  intro x
  rw [mixedPad, Network.padSecond_eval]
  exact Mixed65.branchANet_eval 1 1 one_pos (by norm_num) x

theorem mixedPad_form (m : ℕ) : MixedForm (mixedPad m) := by
  refine ⟨1, one_pos, fun _ => 1, fun _ => one_pos, Equiv.refl _, Equiv.refl _, ?_⟩
  intro j i
  rw [one_mul]
  rfl

theorem mixedPad_not_inX (m : ℕ) : ¬ InX (mixedPad m) :=
  fun h => inX_inPM_disjoint _ ⟨h, Or.inr (mixedPad_form m)⟩

/-- The paired representative at second width `5 + m`. -/
noncomputable def pairedPad5 (m : ℕ) : Network 4 6 (5 + m) :=
  (maxFourNet.padSecond 2).padSecond m

theorem pairedPad5_exact (m : ℕ) : ∀ x, (pairedPad5 m).eval x = Maximum 4 x := by
  intro x
  rw [pairedPad5, Network.padSecond_eval, Network.padSecond_eval]
  exact maxFourNet_eval x

theorem pairedPad5_form (m : ℕ) : PairedForm (pairedPad5 m) := by
  refine ⟨1, 0, 0, 1, by norm_num, fun _ => 1, fun _ => one_pos, Equiv.refl _, Equiv.refl _, ?_⟩
  intro j i
  rw [one_mul]
  change maxFourNet.W₁ j i = pairedRows 1 0 0 1 j i
  fin_cases j <;> fin_cases i <;> simp [maxFourNet, pairedRows]

theorem pairedPad5_not_inX (m : ℕ) : ¬ InX (pairedPad5 m) :=
  fun h => inX_inPM_disjoint _ ⟨h, Or.inl (pairedPad5_form m)⟩

theorem pairedPad5_not_mixed (m : ℕ) : ¬ MixedForm (pairedPad5 m) :=
  fun h => h.not_np2 (pairedPad5_form m).np2

/-- **At least three components at every second width `5 + m`.** -/
theorem max4_6_components_ge_three (m : ℕ) :
    ∃ f : Fin 3 → ConnectedComponents (SymmetryQuotient 4 6 (5 + m)), Function.Injective f := by
  let S : ExactFiber 4 6 (5 + m) := ⟨starPad m, starPad_exact m⟩
  let P : ExactFiber 4 6 (5 + m) := ⟨pairedPad5 m, pairedPad5_exact m⟩
  let M : ExactFiber 4 6 (5 + m) := ⟨mixedPad m, mixedPad_exact m⟩
  exact ⟨_, injective_fin3 _ _ _
    (component_ne_of_inX S P (starPad_inX m) (pairedPad5_not_inX m))
    (component_ne_of_inX S M (starPad_inX m) (mixedPad_not_inX m))
    (component_ne_of_mixed M P (mixedPad_form m) (pairedPad5_not_mixed m)).symm⟩

/-- **At least three components at widths (6,6).** -/
theorem max4_6_6_components_ge :
    ∃ f : Fin 3 → ConnectedComponents (SymmetryQuotient 4 6 6), Function.Injective f :=
  max4_6_components_ge_three 1

/-- **At least three components at widths (6,7).** -/
theorem max4_6_7_components_ge :
    ∃ f : Fin 3 → ConnectedComponents (SymmetryQuotient 4 6 7), Function.Injective f :=
  max4_6_components_ge_three 2

#print axioms max4_6_components_ge_three
#print axioms max4_6_6_components_ge
#print axioms max4_6_7_components_ge

end MaxCaterpillar.Fiber.WipSep66
