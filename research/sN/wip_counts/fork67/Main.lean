import research.sN.wip_counts.forkirr66.Main
import research.sN.wip_counts.sep66.Count

/-! # The fork component persists at every second width at least six

Four pairwise distinct components of the MAX4 symmetry quotient at widths `(6, 6 + m)` for
every `m`:

* padded star branch I (`starPad6 m`), padded paired network (`pairedPad6 m`), padded mixed
  chart A (`mixedPad6 m`): the representatives of sep66, padded to second width `6 + m`;
* the fork network of star66 padded by `m` zero second-hidden-layer neurons (`forkPad m`):
  its first matrix is still the inward fork with `κ = 3/4 < 1`.

Separations: the star-type sector is clopen (sep66 `component_ne_of_inX`: star and fork versus
paired and mixed), the mixed sector is clopen (sep66 `component_ne_of_mixed`: mixed versus
paired), and the `κ < 1` fork set is clopen and symmetry invariant at every second width
(star66 `component_ne_of_lowFork`: fork versus star).

Headlines: `max4_6_components_ge_four`, `max4_6_7_components_ge_four`, and
`fork_component_reducible_iff`: the fork component at `(6, 6 + m)` is reducible exactly when
`m ≠ 0` (for `m = 0` this is forkirr66's irreducibility).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipFork67

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
  MaxCaterpillar.Fiber.Count65 MaxCaterpillar.Fiber.WipSep66 MaxCaterpillar.Fiber.WipStar66
  MaxCaterpillar.Fiber.Padding

/-- An injective map from `Fin 4` given four pairwise distinct values. -/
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

/-! ## The fork representative -/

/-- star66's fork network padded by `m` zero second-hidden-layer neurons. -/
noncomputable def forkPad (m : ℕ) : Network 4 6 (6 + m) := forkNet.padSecond m

theorem forkPad_exact (m : ℕ) : ∀ x, (forkPad m).eval x = Maximum 4 x := by
  intro x
  rw [forkPad, Network.padSecond_eval]
  exact forkNet_exact x

/-- The padded fork network as a point of the exact fiber. -/
noncomputable def forkPadFiber (m : ℕ) : ExactFiber 4 6 (6 + m) := ⟨forkPad m, forkPad_exact m⟩

theorem forkPad_lowFork (m : ℕ) : LowForkForm (forkPad m) :=
  WipForkIrr66.lowFork_of_W₁_eq rfl forkNet_lowForkForm

theorem forkPad_inX (m : ℕ) : InX (forkPad m) := Or.inr (Or.inr (forkPad_lowFork m).forkForm)

/-! ## The star, paired and mixed representatives at second width `6 + m` -/

/-- Star branch I at `r = 1`, padded to second width `6 + m`. -/
noncomputable def starPad6 (m : ℕ) : Network 4 6 (6 + m) :=
  ((Star65.branchINet 1 0).padSecond 1).padSecond m

theorem starPad6_exact (m : ℕ) : ∀ x, (starPad6 m).eval x = Maximum 4 x := by
  intro x
  rw [starPad6, Network.padSecond_eval, Network.padSecond_eval]
  exact Star65.branchINet_eval one_pos le_rfl le_rfl x

theorem starPad6_starForm (m : ℕ) : StarForm (starPad6 m) := by
  refine ⟨1, one_pos, le_rfl, fun _ => 1, fun _ => one_pos, Equiv.refl _, Equiv.refl _, ?_⟩
  intro j i
  rw [one_mul]
  rfl

theorem starPad6_inX (m : ℕ) : InX (starPad6 m) := Or.inl (starPad6_starForm m)

theorem starPad6_not_lowFork (m : ℕ) : ¬ LowForkForm (starPad6 m) :=
  not_lowFork_of_starForm _ (starPad6_starForm m)

/-- Mixed chart A at `t = k = 1`, padded to second width `6 + m`. -/
noncomputable def mixedPad6 (m : ℕ) : Network 4 6 (6 + m) :=
  ((Mixed65.branchANet 1 1).padSecond 1).padSecond m

theorem mixedPad6_exact (m : ℕ) : ∀ x, (mixedPad6 m).eval x = Maximum 4 x := by
  intro x
  rw [mixedPad6, Network.padSecond_eval, Network.padSecond_eval]
  exact Mixed65.branchANet_eval 1 1 one_pos (by norm_num) x

theorem mixedPad6_form (m : ℕ) : MixedForm (mixedPad6 m) := by
  refine ⟨1, one_pos, fun _ => 1, fun _ => one_pos, Equiv.refl _, Equiv.refl _, ?_⟩
  intro j i
  rw [one_mul]
  rfl

theorem mixedPad6_not_inX (m : ℕ) : ¬ InX (mixedPad6 m) :=
  fun h => inX_inPM_disjoint _ ⟨h, Or.inr (mixedPad6_form m)⟩

/-- The paired `(6,3)` network, padded to second width `6 + m`. -/
noncomputable def pairedPad6 (m : ℕ) : Network 4 6 (6 + m) :=
  (((maxFourNet.padSecond 2).padSecond 1).padSecond m)

theorem pairedPad6_exact (m : ℕ) : ∀ x, (pairedPad6 m).eval x = Maximum 4 x := by
  intro x
  rw [pairedPad6, Network.padSecond_eval, Network.padSecond_eval, Network.padSecond_eval]
  exact maxFourNet_eval x

theorem pairedPad6_form (m : ℕ) : PairedForm (pairedPad6 m) := by
  refine ⟨1, 0, 0, 1, by norm_num, fun _ => 1, fun _ => one_pos, Equiv.refl _, Equiv.refl _, ?_⟩
  intro j i
  rw [one_mul]
  change maxFourNet.W₁ j i = pairedRows 1 0 0 1 j i
  fin_cases j <;> fin_cases i <;> simp [maxFourNet, pairedRows]

theorem pairedPad6_not_inX (m : ℕ) : ¬ InX (pairedPad6 m) :=
  fun h => inX_inPM_disjoint _ ⟨h, Or.inl (pairedPad6_form m)⟩

theorem pairedPad6_not_mixed (m : ℕ) : ¬ MixedForm (pairedPad6 m) :=
  fun h => h.not_np2 (pairedPad6_form m).np2

/-! ## Headlines -/

/-- **At least four components at every second width `6 + m`**: padded star branch I, padded
paired, padded mixed chart A, and the padded `κ = 3/4` fork network. -/
theorem max4_6_components_ge_four (m : ℕ) :
    ∃ f : Fin 4 → ConnectedComponents (SymmetryQuotient 4 6 (6 + m)), Function.Injective f := by
  let S : ExactFiber 4 6 (6 + m) := ⟨starPad6 m, starPad6_exact m⟩
  let P : ExactFiber 4 6 (6 + m) := ⟨pairedPad6 m, pairedPad6_exact m⟩
  let M : ExactFiber 4 6 (6 + m) := ⟨mixedPad6 m, mixedPad6_exact m⟩
  let F : ExactFiber 4 6 (6 + m) := forkPadFiber m
  exact ⟨_, injective_fin4 _ _ _ _
    (component_ne_of_inX S P (starPad6_inX m) (pairedPad6_not_inX m))
    (component_ne_of_inX S M (starPad6_inX m) (mixedPad6_not_inX m))
    (component_ne_of_lowFork F S (forkPad_lowFork m) (starPad6_not_lowFork m)).symm
    (component_ne_of_mixed M P (mixedPad6_form m) (pairedPad6_not_mixed m)).symm
    (component_ne_of_inX F P (forkPad_inX m) (pairedPad6_not_inX m)).symm
    (component_ne_of_inX F M (forkPad_inX m) (mixedPad6_not_inX m)).symm⟩

/-- **At least four components at widths (6,7).** -/
theorem max4_6_7_components_ge_four :
    ∃ f : Fin 4 → ConnectedComponents (SymmetryQuotient 4 6 7), Function.Injective f :=
  max4_6_components_ge_four 1

/-! ## The fork component is reducible exactly above second width six -/

/-- For `m ≥ 1` the padded fork network has a second-hidden-layer neuron with zero outgoing
weight. -/
theorem forkPad_succ_hasRemovableNeuron (m : ℕ) : HasRemovableNeuron (forkPad (m + 1)) := by
  refine Or.inr ⟨Fin.natAdd 6 0, Or.inl ?_⟩
  change Fin.append forkNet.w₃ (fun _ : Fin (m + 1) => (0 : ℝ)) (Fin.natAdd 6 0) = 0
  rw [Fin.append_right]

/-- **The fork component at `(6, 6 + m)` is reducible exactly when `m ≠ 0`**: for `m ≥ 1` it
contains the padded (6,6) fork network, which has a zero second-hidden-layer neuron; for
`m = 0` it is the (6,6) fork component, irreducible by forkirr66. -/
theorem fork_component_reducible_iff (m : ℕ) :
    IsReducibleComponent
      (ConnectedComponents.mk (quotientMk (forkPadFiber m)) :
        ConnectedComponents (SymmetryQuotient 4 6 (6 + m))) ↔ m ≠ 0 := by
  constructor
  · rintro hred rfl
    exact WipForkIrr66.not_isReducibleComponent_of_lowFork (forkPadFiber 0)
      (forkPad_lowFork 0) hred
  · intro hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    exact ⟨forkPadFiber (k + 1), forkPad_succ_hasRemovableNeuron k, rfl⟩

#print axioms max4_6_components_ge_four
#print axioms max4_6_7_components_ge_four
#print axioms fork_component_reducible_iff

end MaxCaterpillar.Fiber.WipFork67
