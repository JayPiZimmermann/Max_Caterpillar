import research.sN.wip_counts.star66.Count

/-! # star66: independent audit receipt

Restates the package headline without package definitions and without opening any
namespace.

* Target form: `∃ f : Fin 5 → ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6),
  Function.Injective f`, with library names only.
* Unfolded form (`star66_audit_unfolded`): the exact fiber is the subtype of
  `MaxCaterpillar.Network 4 6 6` (the record of the six real parameter arrays) on which the
  explicit network formula
  `∑ k, w₃ k * max 0 ((∑ j, W₂ k j * max 0 ((∑ i, W₁ j i * x i) + b₁ j)) + b₂ k) + b₃`
  equals `Finset.univ.sup' _ x` for every real input `x`. The equivalence relation is `EqvGen`
  of the four generator families written field by field (positive rescaling of first and of
  second hidden neurons, permutations of both hidden layers, permutations of the inputs;
  `star66_audit_step_iff` identifies them with `MaxCaterpillar.Fiber.SymmetryStep`). Every
  topology is explicit: the product topology of the six arrays, then the subspace topology,
  then the quotient topology.
* The fifth representative (`star66_audit_fork_exact`): the explicit zero-bias network with the
  printed weight arrays computes the maximum of four reals on all of `ℝ⁴`, stated with the
  network formula written out.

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
#check @MaxCaterpillar.Fiber.WipStar66.max4_6_6_components_ge_five
set_option pp.explicit true in
#check @MaxCaterpillar.Fiber.WipStar66.max4_6_6_components_ge_five

example : ∃ f : Fin 5 → ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6),
    Function.Injective f :=
  MaxCaterpillar.Fiber.WipStar66.max4_6_6_components_ge_five

/-- The quotient topology of the subspace topology of the parameter topology, with the
project instance named explicitly. -/
example :
    ∃ f : Fin 5 →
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
  MaxCaterpillar.Fiber.WipStar66.max4_6_6_components_ge_five

/-! ## The generating relation, field by field -/

theorem star66_audit_step_iff (a b : MaxCaterpillar.Fiber.ExactFiber 4 6 6) :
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
theorem star66_audit_transport {X : Type} (τ : TopologicalSpace X) (R S : X → X → Prop)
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

/-- At least five connected components of the exact (4; 6, 6) fiber modulo the generated
symmetries, with every definition written out. -/
theorem star66_audit_unfolded :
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
    ∃ f : Fin 5 →
      @ConnectedComponents (Quotient (Setoid.mk (EqvGen R) (EqvGen.is_equivalence R)))
        (TopologicalSpace.coinduced
          (Quotient.mk (Setoid.mk (EqvGen R) (EqvGen.is_equivalence R))) τ),
      Function.Injective f := by
  intro X R τ
  exact star66_audit_transport τ R MaxCaterpillar.Fiber.SymmetryStep
    (fun a b => (star66_audit_step_iff a b).symm) 5
    MaxCaterpillar.Fiber.WipStar66.max4_6_6_components_ge_five

/-! ## The fifth representative, written out -/

/-- The fork network (zero biases, the printed weight arrays) computes the maximum of four
reals on every real input, with the network formula written out. -/
theorem star66_audit_fork_exact : ∀ x : Fin 4 → ℝ,
    (Finset.univ.sum fun k : Fin 6 => (![1, -1, 1/2, 1/2, 1, -1/2] : Fin 6 → ℝ) k * max 0
      ((Finset.univ.sum fun j : Fin 6 =>
          (![![-1/2, -1/2, 3/2, -1, 1, -1], ![1/2, 1/2, -3/2, 1, -1, 1],
            ![-1, 1, 1, 0, 0, 0], ![1, -1, 1, 0, 0, 0], ![1, 1, -2, 1, 0, 0],
            ![-1, -1, 1, 0, 0, 0]] : Fin 6 → Fin 6 → ℝ) k j * max 0
          ((Finset.univ.sum fun i : Fin 4 =>
              (![![1, 0, -1, 0], ![0, 1, -1, 0], ![-1, -1, 0, 2], ![-2, -2, 1, 3],
                ![0, 0, 1, 0], ![0, 0, -1, 0]] : Fin 6 → Fin 4 → ℝ) j i * x i) +
            (0 : Fin 6 → ℝ) j)) + (0 : Fin 6 → ℝ) k)) + (0 : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty x :=
  MaxCaterpillar.Fiber.WipStar66.forkNet_exact

example : MaxCaterpillar.Fiber.WipStar66.forkNet =
    ({ W₁ := ![![1, 0, -1, 0], ![0, 1, -1, 0], ![-1, -1, 0, 2], ![-2, -2, 1, 3],
               ![0, 0, 1, 0], ![0, 0, -1, 0]],
       b₁ := 0,
       W₂ := ![![-1/2, -1/2, 3/2, -1, 1, -1], ![1/2, 1/2, -3/2, 1, -1, 1],
               ![-1, 1, 1, 0, 0, 0], ![1, -1, 1, 0, 0, 0], ![1, 1, -2, 1, 0, 0],
               ![-1, -1, 1, 0, 0, 0]],
       b₂ := 0,
       w₃ := ![1, -1, 1/2, 1/2, 1, -1/2],
       b₃ := 0 } : MaxCaterpillar.Network 4 6 6) := rfl

/-! ## Meaning for the exact count: any component count at (6,6) is at least 5 -/

theorem star66_audit_count (n : ℕ) (h : MaxCaterpillar.Fiber.HasComponentCount 4 6 6 n) :
    5 ≤ n := by
  obtain ⟨e⟩ : Nonempty
      (ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6) ≃ Fin n) := h
  obtain ⟨f, hf⟩ := MaxCaterpillar.Fiber.WipStar66.max4_6_6_components_ge_five
  have hcard := Fintype.card_le_of_injective (e ∘ f) (e.injective.comp hf)
  simpa using hcard

/-! ## Axioms -/

#print axioms MaxCaterpillar.Fiber.WipStar66.max4_6_6_components_ge_five
#print axioms star66_audit_step_iff
#print axioms star66_audit_transport
#print axioms star66_audit_unfolded
#print axioms star66_audit_fork_exact
#print axioms star66_audit_count
#print axioms MaxCaterpillar.Fiber.WipStar66.forkNet_exact
#print axioms MaxCaterpillar.Fiber.WipStar66.isClopen_setLF
#print axioms MaxCaterpillar.Fiber.WipStar66.setLF_symmetryInvariant
#print axioms MaxCaterpillar.Fiber.WipStar66.component_ne_of_lowFork
#print axioms MaxCaterpillar.Fiber.WipStar66.not_lowFork_of_starForm
