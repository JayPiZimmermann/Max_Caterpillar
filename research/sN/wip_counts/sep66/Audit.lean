import research.sN.wip_counts.sep66.Count

/-! # sep66: independent audit receipt

Restates the package headlines without package definitions and without opening any
namespace. The first block uses the library names in the target form. The second block
writes the exact fiber as the subtype of `MaxCaterpillar.Network` cut out by
`∀ x, net.eval x = MaxCaterpillar.Maximum 4 x`, the symmetry quotient as the quotient by
`EqvGen MaxCaterpillar.Fiber.SymmetryStep`, and gives every topology explicitly: the product
parameter topology induced along `networkEquivParameters`, then the subspace topology, then
the quotient topology. The library definitions are printed from the compiled environment for
comparison with their sources.
-/

set_option autoImplicit false

/-! ## Library definitions the statement rests on -/

#print MaxCaterpillar.Point
#print MaxCaterpillar.relu
#print MaxCaterpillar.Network
#print MaxCaterpillar.Network.eval
#print MaxCaterpillar.Maximum
#print MaxCaterpillar.Fiber.ParameterSpace
#print MaxCaterpillar.Fiber.networkEquivParameters
#print MaxCaterpillar.Fiber.networkTopologicalSpace
#print MaxCaterpillar.Fiber.ExactSet
#print MaxCaterpillar.Fiber.ExactFiber
#print MaxCaterpillar.Fiber.scaleFirst
#print MaxCaterpillar.Fiber.scaleSecond
#print MaxCaterpillar.Fiber.permuteHidden
#print MaxCaterpillar.Fiber.permuteInputs
#print MaxCaterpillar.Fiber.SymmetryStep
#print MaxCaterpillar.Fiber.symmetrySetoid
#print MaxCaterpillar.Fiber.SymmetryQuotient
#print MaxCaterpillar.Fiber.HasComponentCount

/-! ## The headlines in the target form, fully qualified -/

set_option pp.funBinderTypes true in
#check @MaxCaterpillar.Fiber.WipSep66.max4_6_6_components_ge
set_option pp.funBinderTypes true in
#check @MaxCaterpillar.Fiber.WipSep66.max4_6_7_components_ge
set_option pp.funBinderTypes true in
#check @MaxCaterpillar.Fiber.WipSep66.max4_6_components_ge_three
set_option pp.explicit true in
#check @MaxCaterpillar.Fiber.WipSep66.max4_6_6_components_ge

example : ∃ f : Fin 3 → ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6),
    Function.Injective f :=
  MaxCaterpillar.Fiber.WipSep66.max4_6_6_components_ge

example : ∃ f : Fin 3 → ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 7),
    Function.Injective f :=
  MaxCaterpillar.Fiber.WipSep66.max4_6_7_components_ge

example (m : ℕ) :
    ∃ f : Fin 3 → ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 (5 + m)),
      Function.Injective f :=
  MaxCaterpillar.Fiber.WipSep66.max4_6_components_ge_three m

/-! ## Unfolded form with explicit topologies -/

example : (MaxCaterpillar.Fiber.symmetrySetoid 4 6 6).r =
    EqvGen (@MaxCaterpillar.Fiber.SymmetryStep 4 6 6 _) := rfl

example :
    ∃ f : Fin 3 →
      @ConnectedComponents
        (@Quotient {net : MaxCaterpillar.Network 4 6 6 //
            ∀ x : Fin 4 → ℝ, net.eval x = MaxCaterpillar.Maximum 4 x}
          (Setoid.mk (EqvGen (@MaxCaterpillar.Fiber.SymmetryStep 4 6 6 _))
            (EqvGen.is_equivalence _)))
        (TopologicalSpace.coinduced
          (Quotient.mk (Setoid.mk (EqvGen (@MaxCaterpillar.Fiber.SymmetryStep 4 6 6 _))
            (EqvGen.is_equivalence _)))
          (TopologicalSpace.induced Subtype.val
            (TopologicalSpace.induced (MaxCaterpillar.Fiber.networkEquivParameters 4 6 6)
              (inferInstance : TopologicalSpace (MaxCaterpillar.Fiber.ParameterSpace 4 6 6))))),
      Function.Injective f :=
  MaxCaterpillar.Fiber.WipSep66.max4_6_6_components_ge

example :
    ∃ f : Fin 3 →
      @ConnectedComponents
        (@Quotient {net : MaxCaterpillar.Network 4 6 7 //
            ∀ x : Fin 4 → ℝ, net.eval x = MaxCaterpillar.Maximum 4 x}
          (Setoid.mk (EqvGen (@MaxCaterpillar.Fiber.SymmetryStep 4 6 7 _))
            (EqvGen.is_equivalence _)))
        (TopologicalSpace.coinduced
          (Quotient.mk (Setoid.mk (EqvGen (@MaxCaterpillar.Fiber.SymmetryStep 4 6 7 _))
            (EqvGen.is_equivalence _)))
          (TopologicalSpace.induced Subtype.val
            (TopologicalSpace.induced (MaxCaterpillar.Fiber.networkEquivParameters 4 6 7)
              (inferInstance : TopologicalSpace (MaxCaterpillar.Fiber.ParameterSpace 4 6 7))))),
      Function.Injective f :=
  MaxCaterpillar.Fiber.WipSep66.max4_6_7_components_ge

/-! ## Meaning for the exact count: any component count at (6,6) or (6,7) is at least 3 -/

example (n : ℕ) (h : MaxCaterpillar.Fiber.HasComponentCount 4 6 6 n) : 3 ≤ n := by
  obtain ⟨e⟩ : Nonempty
      (ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6) ≃ Fin n) := h
  obtain ⟨f, hf⟩ := MaxCaterpillar.Fiber.WipSep66.max4_6_6_components_ge
  have hcard := Fintype.card_le_of_injective (e ∘ f) (e.injective.comp hf)
  simpa using hcard

example (n : ℕ) (h : MaxCaterpillar.Fiber.HasComponentCount 4 6 7 n) : 3 ≤ n := by
  obtain ⟨e⟩ : Nonempty
      (ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 7) ≃ Fin n) := h
  obtain ⟨f, hf⟩ := MaxCaterpillar.Fiber.WipSep66.max4_6_7_components_ge
  have hcard := Fintype.card_le_of_injective (e ∘ f) (e.injective.comp hf)
  simpa using hcard

/-! ## Axioms -/

#print axioms MaxCaterpillar.Fiber.WipSep66.max4_6_6_components_ge
#print axioms MaxCaterpillar.Fiber.WipSep66.max4_6_7_components_ge
#print axioms MaxCaterpillar.Fiber.WipSep66.max4_6_components_ge_three
