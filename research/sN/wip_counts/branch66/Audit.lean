import research.sN.wip_counts.branch66.Count

/-! # branch66: independent audit receipt

Restates the package headline without package definitions and without opening any
namespace.

* Target form: `∃ f : Fin 4 → ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6),
  Function.Injective f`, with library names only.
* Unfolded form (`branch66_audit_unfolded`): the exact fiber is the subtype of
  `MaxCaterpillar.Network 4 6 6` (the record of the six real parameter arrays) on which the
  explicit network formula
  `∑ k, w₃ k * max 0 ((∑ j, W₂ k j * max 0 ((∑ i, W₁ j i * x i) + b₁ j)) + b₂ k) + b₃`
  equals `Finset.univ.sup' _ x` for every real input `x`. The equivalence relation is `EqvGen`
  of the four generator families written field by field (positive rescaling of first and of
  second hidden neurons, permutations of both hidden layers, permutations of the inputs;
  `branch66_audit_step_iff` identifies them with `MaxCaterpillar.Fiber.SymmetryStep`). Every
  topology is explicit: the product topology of the six arrays, then the subspace topology,
  then the quotient topology.

The library definitions are printed from the compiled environment for comparison with their
sources.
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
#print ConnectedComponents
#print instTopologicalSpaceQuotient
#print instTopologicalSpaceSubtype

/-! ## The headline in the target form, fully qualified -/

set_option pp.funBinderTypes true in
#check @MaxCaterpillar.Fiber.WipBranch66.max4_6_6_components_ge_four
set_option pp.explicit true in
#check @MaxCaterpillar.Fiber.WipBranch66.max4_6_6_components_ge_four

example : ∃ f : Fin 4 → ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6),
    Function.Injective f :=
  MaxCaterpillar.Fiber.WipBranch66.max4_6_6_components_ge_four

/-! ## The generating relation, field by field -/

theorem branch66_audit_step_iff (a b : MaxCaterpillar.Fiber.ExactFiber 4 6 6) :
    MaxCaterpillar.Fiber.SymmetryStep a b ↔
      ((∃ s : Fin 6 → ℝ, (∀ j, 0 < s j) ∧
          b.val = { W₁ := fun j i => s j * a.val.W₁ j i, b₁ := fun j => s j * a.val.b₁ j,
                    W₂ := fun k j => a.val.W₂ k j / s j, b₂ := a.val.b₂, w₃ := a.val.w₃,
                    b₃ := a.val.b₃ }) ∨
        (∃ s : Fin 6 → ℝ, (∀ k, 0 < s k) ∧
          b.val = { W₁ := a.val.W₁, b₁ := a.val.b₁, W₂ := fun k j => s k * a.val.W₂ k j,
                    b₂ := fun k => s k * a.val.b₂ k, w₃ := fun k => a.val.w₃ k / s k,
                    b₃ := a.val.b₃ }) ∨
        (∃ p q : Equiv.Perm (Fin 6),
          b.val = { W₁ := fun j i => a.val.W₁ (p j) i, b₁ := fun j => a.val.b₁ (p j),
                    W₂ := fun k j => a.val.W₂ (q k) (p j), b₂ := fun k => a.val.b₂ (q k),
                    w₃ := fun k => a.val.w₃ (q k), b₃ := a.val.b₃ }) ∨
        (∃ p : Equiv.Perm (Fin 4),
          b.val = { W₁ := fun j i => a.val.W₁ j (p i), b₁ := a.val.b₁, W₂ := a.val.W₂,
                    b₂ := a.val.b₂, w₃ := a.val.w₃, b₃ := a.val.b₃ })) := by
  constructor
  · intro h
    cases h with
    | first s hs => exact Or.inl ⟨s, hs, rfl⟩
    | second s hs => exact Or.inr (Or.inl ⟨s, hs, rfl⟩)
    | hidden p q => exact Or.inr (Or.inr (Or.inl ⟨p, q, rfl⟩))
    | input p => exact Or.inr (Or.inr (Or.inr ⟨p, rfl⟩))
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩ | ⟨p, q, h⟩ | ⟨p, h⟩)
    · obtain rfl : b = MaxCaterpillar.Fiber.scaleFirstFiber s hs a := Subtype.ext h
      exact MaxCaterpillar.Fiber.SymmetryStep.first a s hs
    · obtain rfl : b = MaxCaterpillar.Fiber.scaleSecondFiber s hs a := Subtype.ext h
      exact MaxCaterpillar.Fiber.SymmetryStep.second a s hs
    · obtain rfl : b = MaxCaterpillar.Fiber.permuteHiddenFiber p q a := Subtype.ext h
      exact MaxCaterpillar.Fiber.SymmetryStep.hidden a p q
    · obtain rfl : b = MaxCaterpillar.Fiber.permuteInputsFiber p a := Subtype.ext h
      exact MaxCaterpillar.Fiber.SymmetryStep.input a p

/-- Replacing a generating relation by an equivalent one does not change the statement. -/
theorem branch66_audit_transport {X : Type} (τ : TopologicalSpace X) (R S : X → X → Prop)
    (hRS : ∀ a b, R a b ↔ S a b) (n : ℕ)
    (h : ∃ f : Fin n →
      @ConnectedComponents (Quotient (Setoid.mk (EqvGen S) (EqvGen.is_equivalence S)))
        (TopologicalSpace.coinduced
          (Quotient.mk (Setoid.mk (EqvGen S) (EqvGen.is_equivalence S))) τ),
      Function.Injective f) :
    ∃ f : Fin n →
      @ConnectedComponents (Quotient (Setoid.mk (EqvGen R) (EqvGen.is_equivalence R)))
        (TopologicalSpace.coinduced
          (Quotient.mk (Setoid.mk (EqvGen R) (EqvGen.is_equivalence R))) τ),
      Function.Injective f := by
  obtain rfl : R = S := funext fun a => funext fun b => propext (hRS a b)
  exact h

/-! ## The headline, unfolded to library notions -/

/-- At least four connected components of the exact (4; 6, 6) fiber modulo the generated
symmetries, with every definition written out. -/
theorem branch66_audit_unfolded :
    let X := {net : MaxCaterpillar.Network 4 6 6 // ∀ x : Fin 4 → ℝ,
      (Finset.univ.sum fun k : Fin 6 => net.w₃ k * max 0
        ((Finset.univ.sum fun j : Fin 6 => net.W₂ k j * max 0
          ((Finset.univ.sum fun i : Fin 4 => net.W₁ j i * x i) + net.b₁ j)) + net.b₂ k)) +
        net.b₃ = Finset.univ.sup' Finset.univ_nonempty x}
    let R : X → X → Prop := fun a b =>
      (∃ s : Fin 6 → ℝ, (∀ j, 0 < s j) ∧
          b.val = { W₁ := fun j i => s j * a.val.W₁ j i, b₁ := fun j => s j * a.val.b₁ j,
                    W₂ := fun k j => a.val.W₂ k j / s j, b₂ := a.val.b₂, w₃ := a.val.w₃,
                    b₃ := a.val.b₃ }) ∨
        (∃ s : Fin 6 → ℝ, (∀ k, 0 < s k) ∧
          b.val = { W₁ := a.val.W₁, b₁ := a.val.b₁, W₂ := fun k j => s k * a.val.W₂ k j,
                    b₂ := fun k => s k * a.val.b₂ k, w₃ := fun k => a.val.w₃ k / s k,
                    b₃ := a.val.b₃ }) ∨
        (∃ p q : Equiv.Perm (Fin 6),
          b.val = { W₁ := fun j i => a.val.W₁ (p j) i, b₁ := fun j => a.val.b₁ (p j),
                    W₂ := fun k j => a.val.W₂ (q k) (p j), b₂ := fun k => a.val.b₂ (q k),
                    w₃ := fun k => a.val.w₃ (q k), b₃ := a.val.b₃ }) ∨
        (∃ p : Equiv.Perm (Fin 4),
          b.val = { W₁ := fun j i => a.val.W₁ j (p i), b₁ := a.val.b₁, W₂ := a.val.W₂,
                    b₂ := a.val.b₂, w₃ := a.val.w₃, b₃ := a.val.b₃ })
    let τ : TopologicalSpace X := TopologicalSpace.induced Subtype.val
      (TopologicalSpace.induced
        (fun net : MaxCaterpillar.Network 4 6 6 =>
          (net.W₁, net.b₁, net.W₂, net.b₂, net.w₃, net.b₃))
        inferInstance)
    ∃ f : Fin 4 →
      @ConnectedComponents (Quotient (Setoid.mk (EqvGen R) (EqvGen.is_equivalence R)))
        (TopologicalSpace.coinduced
          (Quotient.mk (Setoid.mk (EqvGen R) (EqvGen.is_equivalence R))) τ),
      Function.Injective f := by
  intro X R τ
  exact branch66_audit_transport τ R MaxCaterpillar.Fiber.SymmetryStep
    (fun a b => (branch66_audit_step_iff a b).symm) 4
    MaxCaterpillar.Fiber.WipBranch66.max4_6_6_components_ge_four

/-! ## Meaning for the exact count: any component count at (6,6) is at least 4 -/

theorem branch66_audit_count (n : ℕ) (h : MaxCaterpillar.Fiber.HasComponentCount 4 6 6 n) :
    4 ≤ n := by
  obtain ⟨e⟩ : Nonempty
      (ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6) ≃ Fin n) := h
  obtain ⟨f, hf⟩ := MaxCaterpillar.Fiber.WipBranch66.max4_6_6_components_ge_four
  have hcard := Fintype.card_le_of_injective (e ∘ f) (e.injective.comp hf)
  simpa using hcard

/-! ## Axioms -/

#print axioms MaxCaterpillar.Fiber.WipBranch66.max4_6_6_components_ge_four
#print axioms branch66_audit_step_iff
#print axioms branch66_audit_transport
#print axioms branch66_audit_unfolded
#print axioms branch66_audit_count
