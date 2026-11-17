import research.sN.wip_counts.branch66.Label

/-! # At least four components at widths (6,6)

Representatives, each padded by one zero second-hidden-layer neuron:

* star branch I at `r = 1` (`WipSep66.starPad 1`);
* the paired `(6,3)` network (`WipSep66.pairedPad5 1`);
* mixed chart A at `t = k = 1` (`WipSep66.mixedPad 1`);
* mixed chart B at `t = 1`, `r = 2` (`mixedPadB`).

Star versus the rest and paired versus mixed are separated by the clopen sectors of sep66;
chart A versus chart B by the clopen chart label (`component_ne_of_A`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipBranch66

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipSep66

@[simp] theorem v4_0 {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
@[simp] theorem v4_1 {α : Type*} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
@[simp] theorem v4_2 {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
@[simp] theorem v4_3 {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl
@[simp] theorem v5_2 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 2 = c := rfl
@[simp] theorem v5_3 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 3 = d := rfl
@[simp] theorem v5_4 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 4 = e := rfl
@[simp] theorem v6_0 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 0 = a := rfl
@[simp] theorem v6_1 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 1 = b := rfl
@[simp] theorem v6_2 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 2 = c := rfl
@[simp] theorem v6_3 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 3 = d := rfl

theorem pad_W₂ (net : Network 4 6 5) (k : Fin 5) (r : Fin 6) :
    (net.padSecond 1).W₂ (Fin.castAdd 1 k) r = net.W₂ k r := by
  simp only [Network.padSecond, Fin.append_left]

theorem pad_w₃ (net : Network 4 6 5) (k : Fin 5) :
    (net.padSecond 1).w₃ (Fin.castAdd 1 k) = net.w₃ k := by
  simp only [Network.padSecond, Fin.append_left]

/-! ## Chart A -/

theorem mixedPad_A : MixedA (mixedPad 1) := by
  refine ⟨1, one_pos, fun _ => 1, fun _ => one_pos, Equiv.refl _, Equiv.refl _, ?_, ?_⟩
  · intro j i
    rw [one_mul]
    rfl
  · refine ⟨Fin.castAdd 1 2, Fin.castAdd 1 4, Fin.castAdd 1 3, ?_⟩
    simp only [normW, Equiv.refl_symm, Equiv.refl_apply, mul_one, mixedPad, pad_W₂, pad_w₃,
      Mixed65.branchANet, Mixed65.signedLift, v4_0, v4_1, v4_2, v4_3, v5_2, v5_3, v5_4,
      v6_0, v6_1, v6_2, v6_3]
    norm_num

/-! ## Chart B -/

/-- Mixed chart B at `t = 1`, `r = 2`, padded by one zero second-hidden-layer neuron. -/
noncomputable def mixedPadB : Network 4 6 (5 + 1) :=
  (Mixed65.branchBNet 1 2).padSecond 1

theorem mixedPadB_exact : ∀ x, mixedPadB.eval x = Maximum 4 x := by
  intro x
  rw [mixedPadB, Network.padSecond_eval]
  exact Mixed65.branchBNet_eval 1 2 one_pos (by norm_num) x

theorem mixedPadB_form : MixedForm mixedPadB := by
  refine ⟨1, one_pos, fun _ => 1, fun _ => one_pos, Equiv.refl _, Equiv.refl _, ?_⟩
  intro j i
  rw [one_mul]
  rfl

theorem mixedPadB_B : MixedB mixedPadB := by
  refine ⟨1, one_pos, fun _ => 1, fun _ => one_pos, Equiv.refl _, Equiv.refl _, ?_, ?_⟩
  · intro j i
    rw [one_mul]
    rfl
  · refine ⟨Fin.castAdd 1 2, Fin.castAdd 1 4, Fin.castAdd 1 3, ?_⟩
    simp only [normW, Equiv.refl_symm, Equiv.refl_apply, mul_one, mixedPadB, pad_W₂, pad_w₃,
      Mixed65.branchBNet, Mixed65.signedLift, v4_0, v4_1, v4_2, v4_3, v5_2, v5_3, v5_4,
      v6_0, v6_1, v6_2, v6_3]
    norm_num

theorem mixedPadB_not_A : ¬ MixedA mixedPadB := by
  intro hA
  have h := (mixed_dichotomy ⟨mixedPadB, mixedPadB_exact⟩ mixedPadB_form).2
  exact h ⟨hA, mixedPadB_B⟩

theorem mixedPadB_not_inX : ¬ InX mixedPadB :=
  fun h => inX_inPM_disjoint _ ⟨h, Or.inr mixedPadB_form⟩

/-! ## Four components -/

theorem injective_fin4 {α : Type*} (a b c d : α) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective (![a, b, c, d] : Fin 4 → α) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact absurd hij hab
    | exact absurd hij hac
    | exact absurd hij had
    | exact absurd hij hbc
    | exact absurd hij hbd
    | exact absurd hij hcd
    | exact absurd hij.symm hab
    | exact absurd hij.symm hac
    | exact absurd hij.symm had
    | exact absurd hij.symm hbc
    | exact absurd hij.symm hbd
    | exact absurd hij.symm hcd

/-- **At least four connected components of the MAX4 symmetry quotient at widths (6,6)**:
padded star, padded paired, padded mixed chart A, padded mixed chart B. -/
theorem max4_6_6_components_ge_four :
    ∃ f : Fin 4 → ConnectedComponents (SymmetryQuotient 4 6 6), Function.Injective f := by
  let S : ExactFiber 4 6 6 := ⟨starPad 1, starPad_exact 1⟩
  let P : ExactFiber 4 6 6 := ⟨pairedPad5 1, pairedPad5_exact 1⟩
  let A : ExactFiber 4 6 6 := ⟨mixedPad 1, mixedPad_exact 1⟩
  let B : ExactFiber 4 6 6 := ⟨mixedPadB, mixedPadB_exact⟩
  exact ⟨_, injective_fin4 _ _ _ _
    (component_ne_of_inX S P (starPad_inX 1) (pairedPad5_not_inX 1))
    (component_ne_of_inX S A (starPad_inX 1) (mixedPad_not_inX 1))
    (component_ne_of_inX S B (starPad_inX 1) mixedPadB_not_inX)
    (component_ne_of_mixed A P (mixedPad_form 1) (pairedPad5_not_mixed 1)).symm
    (component_ne_of_mixed B P mixedPadB_form (pairedPad5_not_mixed 1)).symm
    (component_ne_of_A A B mixedPad_A mixedPadB_not_A)⟩

#print axioms max4_6_6_components_ge_four

end MaxCaterpillar.Fiber.WipBranch66
