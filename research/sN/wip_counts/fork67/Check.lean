import research.sN.wip_counts.fork67.Main

/-! # fork67: receipt

Headlines (namespace `MaxCaterpillar.Fiber.WipFork67`):

* `max4_6_components_ge_four` : at least 4 components of the MAX4 symmetry quotient at widths
  `(6, 6 + m)` for every `m`;
* `max4_6_7_components_ge_four` : at least 4 components at widths (6,7), so the count at (6,7)
  is not 3;
* `fork_component_reducible_iff` : the component of the padded fork network at `(6, 6 + m)` is
  reducible exactly when `m ≠ 0`; with forkirr66 (`m = 0`) and
  `WipForkIrr66.not_lowFork_of_exact_six_five` (no `κ < 1` fork at (6,5)) the fork mechanism is
  born exactly at (6,6).

Representatives: padded star branch I, padded paired `(6,3)` network, padded mixed chart A,
and star66's `forkNet` padded by `m` zero second-hidden-layer neurons.
-/

set_option autoImplicit false

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber

/-! ## Headlines, fully qualified -/

example (m : ℕ) :
    ∃ f : Fin 4 → ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 (6 + m)),
      Function.Injective f :=
  MaxCaterpillar.Fiber.WipFork67.max4_6_components_ge_four m

example : ∃ f : Fin 4 → ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 7),
    Function.Injective f :=
  MaxCaterpillar.Fiber.WipFork67.max4_6_7_components_ge_four

/-- Meaning for the exact count: any component count at `(6, 6 + m)` is at least 4. -/
example (m n : ℕ) (h : MaxCaterpillar.Fiber.HasComponentCount 4 6 (6 + m) n) : 4 ≤ n := by
  obtain ⟨e⟩ : Nonempty
      (ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 (6 + m)) ≃ Fin n) := h
  obtain ⟨f, hf⟩ := MaxCaterpillar.Fiber.WipFork67.max4_6_components_ge_four m
  have hcard := Fintype.card_le_of_injective (e ∘ f) (e.injective.comp hf)
  simpa using hcard

/-- The conjectured count 3 at (6,7) is false. -/
example : ¬ MaxCaterpillar.Fiber.HasComponentCount 4 6 7 3 := by
  rintro ⟨e⟩
  obtain ⟨f, hf⟩ := MaxCaterpillar.Fiber.WipFork67.max4_6_7_components_ge_four
  have hcard := Fintype.card_le_of_injective (e ∘ f) (e.injective.comp hf)
  simp only [Fintype.card_fin] at hcard
  norm_num at hcard

example (m : ℕ) :
    MaxCaterpillar.Fiber.Padding.IsReducibleComponent
      (ConnectedComponents.mk
        (MaxCaterpillar.Fiber.quotientMk (MaxCaterpillar.Fiber.WipFork67.forkPadFiber m)) :
        ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 (6 + m))) ↔ m ≠ 0 :=
  MaxCaterpillar.Fiber.WipFork67.fork_component_reducible_iff m

/-! ## The fork representative is star66's fork network padded by zero neurons -/

example (m : ℕ) : (MaxCaterpillar.Fiber.WipFork67.forkPadFiber m).val =
    MaxCaterpillar.Fiber.WipStar66.forkNet.padSecond m := rfl

example (m : ℕ) : (MaxCaterpillar.Fiber.WipFork67.forkPadFiber m).val.W₁ =
    ![![1, 0, -1, 0], ![0, 1, -1, 0], ![-1, -1, 0, 2], ![-2, -2, 1, 3], ![0, 0, 1, 0],
      ![0, 0, -1, 0]] := rfl

example (m : ℕ) : MaxCaterpillar.Fiber.WipStar66.LowForkForm
    (MaxCaterpillar.Fiber.WipFork67.forkPadFiber m).val :=
  MaxCaterpillar.Fiber.WipFork67.forkPad_lowFork m

/-! ## Supporting results used in the separations -/

example (h₂ : ℕ) (a b : ExactFiber 4 6 h₂) (ha : MaxCaterpillar.Fiber.WipStar66.LowForkForm a.val)
    (hb : ¬ MaxCaterpillar.Fiber.WipStar66.LowForkForm b.val) :
    (ConnectedComponents.mk (quotientMk a) : ConnectedComponents (SymmetryQuotient 4 6 h₂)) ≠
      ConnectedComponents.mk (quotientMk b) :=
  MaxCaterpillar.Fiber.WipStar66.component_ne_of_lowFork a b ha hb

example (h₂ : ℕ) (a b : ExactFiber 4 6 h₂) (ha : MaxCaterpillar.Fiber.WipSep66.InX a.val)
    (hb : ¬ MaxCaterpillar.Fiber.WipSep66.InX b.val) :
    (ConnectedComponents.mk (quotientMk a) : ConnectedComponents (SymmetryQuotient 4 6 h₂)) ≠
      ConnectedComponents.mk (quotientMk b) :=
  MaxCaterpillar.Fiber.WipSep66.component_ne_of_inX a b ha hb

example (h₂ : ℕ) (a b : ExactFiber 4 6 h₂) (ha : MaxCaterpillar.Fiber.WipSep66.MixedForm a.val)
    (hb : ¬ MaxCaterpillar.Fiber.WipSep66.MixedForm b.val) :
    (ConnectedComponents.mk (quotientMk a) : ConnectedComponents (SymmetryQuotient 4 6 h₂)) ≠
      ConnectedComponents.mk (quotientMk b) :=
  MaxCaterpillar.Fiber.WipSep66.component_ne_of_mixed a b ha hb

#check @MaxCaterpillar.Fiber.WipFork67.max4_6_components_ge_four
#check @MaxCaterpillar.Fiber.WipFork67.max4_6_7_components_ge_four
#check @MaxCaterpillar.Fiber.WipFork67.fork_component_reducible_iff
#print axioms MaxCaterpillar.Fiber.WipFork67.max4_6_components_ge_four
#print axioms MaxCaterpillar.Fiber.WipFork67.max4_6_7_components_ge_four
#print axioms MaxCaterpillar.Fiber.WipFork67.fork_component_reducible_iff
#print axioms MaxCaterpillar.Fiber.WipFork67.forkPad_lowFork
