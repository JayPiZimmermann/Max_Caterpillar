import research.sN.wip_counts.star66.ForkClopen
import research.sN.wip_counts.branch66.Count

/-! # At least five components at widths (6,6)

Representatives:

* padded star branch I (`WipSep66.starPad 1`), padded paired network (`WipSep66.pairedPad5 1`),
  padded mixed chart A (`WipSep66.mixedPad 1`), padded mixed chart B
  (`WipBranch66.mixedPadB`): pairwise separated in `WipBranch66.max4_6_6_components_ge_four`;
* the fork network `forkNet` (`κ = 3/4 < 1`, all six second-hidden-layer neurons used):
  separated from the paired and mixed representatives by the clopen star-type sector of sep66
  (`component_ne_of_inX`), and from padded star branch I by the clopen low-fork set
  (`component_ne_of_lowFork`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipStar66

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber MaxCaterpillar.Fiber.WipSep66
  MaxCaterpillar.Fiber.WipBranch66

/-- The fork network as a point of the exact fiber. -/
noncomputable def forkFiber : ExactFiber 4 6 6 := ⟨forkNet, forkNet_exact⟩

theorem forkNet_inX : InX forkNet := Or.inr (Or.inr forkNet_lowForkForm.forkForm)

theorem starPad_not_lowFork : ¬ LowForkForm (starPad 1) := by
  apply not_lowFork_of_starForm
  refine ⟨1, one_pos, le_rfl, fun _ => 1, fun _ => one_pos, Equiv.refl _, Equiv.refl _, ?_⟩
  intro j i
  rw [one_mul]
  rfl

theorem injective_fin5 {α : Type*} (a b c d e : α) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) : Function.Injective (![a, b, c, d, e] : Fin 5 → α) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact absurd hij hab
    | exact absurd hij hac
    | exact absurd hij had
    | exact absurd hij hae
    | exact absurd hij hbc
    | exact absurd hij hbd
    | exact absurd hij hbe
    | exact absurd hij hcd
    | exact absurd hij hce
    | exact absurd hij hde
    | exact absurd hij.symm hab
    | exact absurd hij.symm hac
    | exact absurd hij.symm had
    | exact absurd hij.symm hae
    | exact absurd hij.symm hbc
    | exact absurd hij.symm hbd
    | exact absurd hij.symm hbe
    | exact absurd hij.symm hcd
    | exact absurd hij.symm hce
    | exact absurd hij.symm hde

/-- **At least five connected components of the MAX4 symmetry quotient at widths (6,6)**:
padded star branch I, padded paired, padded mixed chart A, padded mixed chart B, and the
inward-fork network `forkNet` with `κ = 3/4`. -/
theorem max4_6_6_components_ge_five :
    ∃ f : Fin 5 → ConnectedComponents (SymmetryQuotient 4 6 6), Function.Injective f := by
  let S : ExactFiber 4 6 6 := ⟨starPad 1, starPad_exact 1⟩
  let P : ExactFiber 4 6 6 := ⟨pairedPad5 1, pairedPad5_exact 1⟩
  let A : ExactFiber 4 6 6 := ⟨mixedPad 1, mixedPad_exact 1⟩
  let B : ExactFiber 4 6 6 := ⟨mixedPadB, mixedPadB_exact⟩
  let F : ExactFiber 4 6 6 := forkFiber
  exact ⟨_, injective_fin5 _ _ _ _ _
    (component_ne_of_inX S P (starPad_inX 1) (pairedPad5_not_inX 1))
    (component_ne_of_inX S A (starPad_inX 1) (mixedPad_not_inX 1))
    (component_ne_of_inX S B (starPad_inX 1) mixedPadB_not_inX)
    (component_ne_of_lowFork F S forkNet_lowForkForm starPad_not_lowFork).symm
    (component_ne_of_mixed A P (mixedPad_form 1) (pairedPad5_not_mixed 1)).symm
    (component_ne_of_mixed B P mixedPadB_form (pairedPad5_not_mixed 1)).symm
    (component_ne_of_inX F P forkNet_inX (pairedPad5_not_inX 1)).symm
    (component_ne_of_A A B mixedPad_A mixedPadB_not_A)
    (component_ne_of_inX F A forkNet_inX (mixedPad_not_inX 1)).symm
    (component_ne_of_inX F B forkNet_inX mixedPadB_not_inX).symm⟩

end MaxCaterpillar.Fiber.WipStar66
