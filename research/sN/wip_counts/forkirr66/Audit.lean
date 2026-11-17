import research.sN.wip_counts.forkirr66.Main
import research.sN.fiber_padding.Max4General

/-! # forkirr66: independent audit receipt

Restates the package headlines without package definitions and without opening any
namespace.

* Target forms, fully qualified: `max4_6_6_fork_irreducible` (with `forkPoint` replaced by
  `⟨WipStar66.forkNet, WipStar66.forkNet_exact⟩`), `max4_6_6_exists_irreducible_component`,
  and the two strong versions.
* `forkPoint` is star66's `forkNet` with its exactness proof, and `forkNet` is the printed
  zero-bias record (both `rfl`); the declaring modules are printed from the environment.
* `IsReducibleComponent` and `HasRemovableNeuron` unfold definitionally (`Iff.rfl`) to the
  raw-weight conditions.
* `forkirr66_audit_unfolded`: the exact fiber is the subtype of `MaxCaterpillar.Network 4 6 6`
  cut out by the explicit network formula `= Finset.univ.sup' _ x`; the relation is `EqvGen` of
  the four generator families written field by field; the topologies (product, subspace,
  quotient) are written out; the component is Mathlib's `connectedComponent` of the class of
  the explicit fork record. Conclusion: no network in it has a hidden neuron with zero outgoing
  weights, or with zero incoming weights and zero bias.
* `forkirr66_audit_strong_unfolded`: the strong version with `IsExpandedSolution` and
  `IsExpansionOf` written out.
-/

set_option autoImplicit false

/-! ## Library definitions the statements rest on -/

#print MaxCaterpillar.relu
#print MaxCaterpillar.Network
#print MaxCaterpillar.Network.eval
#print MaxCaterpillar.Maximum
#print MaxCaterpillar.Fiber.networkEquivParameters
#print MaxCaterpillar.Fiber.networkTopologicalSpace
#print MaxCaterpillar.Fiber.ExactSet
#print MaxCaterpillar.Fiber.ExactFiber
#print MaxCaterpillar.Fiber.SymmetryStep
#print MaxCaterpillar.Fiber.symmetrySetoid
#print MaxCaterpillar.Fiber.SymmetryQuotient
#print MaxCaterpillar.Fiber.quotientMk
#print MaxCaterpillar.Fiber.Padding.IsReducibleComponent
#print MaxCaterpillar.Fiber.Padding.HasRemovableNeuron
#print MaxCaterpillar.Fiber.Padding.FirstRemovable
#print MaxCaterpillar.Fiber.Padding.SecondRemovable
#print MaxCaterpillar.Fiber.Padding.FirstOutDead
#print MaxCaterpillar.Fiber.Padding.FirstInDead
#print MaxCaterpillar.Fiber.Padding.SecondOutDead
#print MaxCaterpillar.Fiber.Padding.SecondInDead
#print MaxCaterpillar.Fiber.Padding.Strong.IsExpandedSolution
#print MaxCaterpillar.Fiber.Padding.Strong.IsExpansionOf
#print MaxCaterpillar.Fiber.WipStar66.forkNet
#print MaxCaterpillar.Fiber.WipForkIrr66.forkPoint
#print ConnectedComponents
#print ConnectedComponents.mk
#print connectedComponent

/-! ## Declarations of the package module and declaring modules of the statement's notions -/

open Lean in
#eval show Lean.Meta.MetaM Unit from do
  let env ← getEnv
  match env.getModuleIdx? `research.sN.wip_counts.forkirr66.Main with
  | none => throwError "module research.sN.wip_counts.forkirr66.Main not imported"
  | some idx =>
    match env.header.moduleData.get? idx.toNat with
    | none => throwError "no module data"
    | some data =>
      IO.println s!"research.sN.wip_counts.forkirr66.Main declares {data.constants.size} constants:"
      for ci in data.constants do
        let kind := match ci with
          | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
          | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
          | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"
        let inst ← Lean.Meta.isInstance ci.name
        IO.println s!"  {kind} {ci.name}{if inst then " [instance]" else ""}"
  for n in [`MaxCaterpillar.Fiber.WipStar66.forkNet, `MaxCaterpillar.Fiber.WipStar66.forkNet_exact,
      `MaxCaterpillar.Fiber.Padding.IsReducibleComponent,
      `MaxCaterpillar.Fiber.Padding.HasRemovableNeuron,
      `MaxCaterpillar.Fiber.Padding.Strong.IsExpandedSolution,
      `MaxCaterpillar.Fiber.Padding.Strong.HasMergeableOrRedundantNeuron,
      `MaxCaterpillar.Fiber.SymmetryQuotient, `MaxCaterpillar.Fiber.ExactFiber,
      `MaxCaterpillar.Network.eval, `MaxCaterpillar.Maximum] do
    match env.getModuleIdxFor? n with
    | none => IO.println s!"{n}: not found in an imported module"
    | some i => IO.println s!"{n} is declared in {env.header.moduleNames.get! i.toNat}"

/-! ## Headlines in target form, fully qualified -/

set_option pp.funBinderTypes true in
#check @MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_irreducible
#check @MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_exists_irreducible_component
#check @MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_component_not_expandedSolution
#check @MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_component_not_mergeableOrRedundant

example : ¬ MaxCaterpillar.Fiber.Padding.IsReducibleComponent
    (ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk
        (⟨MaxCaterpillar.Fiber.WipStar66.forkNet, MaxCaterpillar.Fiber.WipStar66.forkNet_exact⟩ :
          MaxCaterpillar.Fiber.ExactFiber 4 6 6)) :
      ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6)) :=
  MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_irreducible

example : ∃ C : ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6),
    ¬ MaxCaterpillar.Fiber.Padding.IsReducibleComponent C :=
  MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_exists_irreducible_component

example (net : MaxCaterpillar.Fiber.ExactFiber 4 6 6)
    (hC : (ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk net) :
        ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6)) =
      ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk
        (⟨MaxCaterpillar.Fiber.WipStar66.forkNet, MaxCaterpillar.Fiber.WipStar66.forkNet_exact⟩ :
          MaxCaterpillar.Fiber.ExactFiber 4 6 6))) :
    ¬ MaxCaterpillar.Fiber.Padding.Strong.IsExpandedSolution net.val ∧
      ¬ MaxCaterpillar.Fiber.Padding.Strong.HasMergeableOrRedundantNeuron net.val :=
  ⟨MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_component_not_expandedSolution net hC,
    MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_component_not_mergeableOrRedundant net hC⟩

/-! ## `forkPoint` is star66's fork network -/

example : MaxCaterpillar.Fiber.WipForkIrr66.forkPoint =
    ⟨MaxCaterpillar.Fiber.WipStar66.forkNet, MaxCaterpillar.Fiber.WipStar66.forkNet_exact⟩ :=
  rfl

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

/-! ## `IsReducibleComponent` and `HasRemovableNeuron` unfold to raw weights -/

theorem forkirr66_audit_removable_iff (net : MaxCaterpillar.Network 4 6 6) :
    MaxCaterpillar.Fiber.Padding.HasRemovableNeuron net ↔
      ((∃ j : Fin 6, (∀ k : Fin 6, net.W₂ k j = 0) ∨
          ((∀ i : Fin 4, net.W₁ j i = 0) ∧ net.b₁ j = 0)) ∨
        ∃ k : Fin 6, net.w₃ k = 0 ∨ ((∀ j : Fin 6, net.W₂ k j = 0) ∧ net.b₂ k = 0)) :=
  Iff.rfl

theorem forkirr66_audit_reducible_iff
    (C : ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6)) :
    MaxCaterpillar.Fiber.Padding.IsReducibleComponent C ↔
      ∃ net : MaxCaterpillar.Fiber.ExactFiber 4 6 6,
        ((∃ j : Fin 6, (∀ k : Fin 6, net.val.W₂ k j = 0) ∨
            ((∀ i : Fin 4, net.val.W₁ j i = 0) ∧ net.val.b₁ j = 0)) ∨
          ∃ k : Fin 6, net.val.w₃ k = 0 ∨
            ((∀ j : Fin 6, net.val.W₂ k j = 0) ∧ net.val.b₂ k = 0)) ∧
        ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk net) = C :=
  Iff.rfl

/-! ## The generating relation, field by field -/

theorem forkirr66_audit_step_iff (a b : MaxCaterpillar.Fiber.ExactFiber 4 6 6) :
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
theorem forkirr66_audit_transport {X : Type} (τ : TopologicalSpace X) (R S : X → X → Prop)
    (hRS : ∀ a b, R a b ↔ S a b) (P : X → Prop) (a : X)
    (h : ∀ net : X,
      Quotient.mk (Setoid.mk (EqvGen S) (EqvGen.is_equivalence S)) net ∈
        @connectedComponent _ (TopologicalSpace.coinduced
            (Quotient.mk (Setoid.mk (EqvGen S) (EqvGen.is_equivalence S))) τ)
          (Quotient.mk (Setoid.mk (EqvGen S) (EqvGen.is_equivalence S)) a) → ¬ P net) :
    ∀ net : X,
      Quotient.mk (Setoid.mk (EqvGen R) (EqvGen.is_equivalence R)) net ∈
        @connectedComponent _ (TopologicalSpace.coinduced
            (Quotient.mk (Setoid.mk (EqvGen R) (EqvGen.is_equivalence R))) τ)
          (Quotient.mk (Setoid.mk (EqvGen R) (EqvGen.is_equivalence R)) a) → ¬ P net := by
  obtain rfl : R = S := funext fun a => funext fun b => propext (hRS a b)
  exact h

/-! ## The headline, unfolded to library notions -/

/-- The explicit zero-bias fork network computes the maximum of four reals on every real
input, and no exact network whose class lies in the connected component of its class (quotient
topology of the subspace topology of the parameter topology, relation generated by positive
hidden rescalings and hidden and input permutations) has a hidden neuron with zero outgoing
weights, or with zero incoming weights and zero bias. -/
theorem forkirr66_audit_unfolded :
    let fork : MaxCaterpillar.Network 4 6 6 :=
      { W₁ := ![![1, 0, -1, 0], ![0, 1, -1, 0], ![-1, -1, 0, 2], ![-2, -2, 1, 3],
                ![0, 0, 1, 0], ![0, 0, -1, 0]],
        b₁ := 0,
        W₂ := ![![-1/2, -1/2, 3/2, -1, 1, -1], ![1/2, 1/2, -3/2, 1, -1, 1],
                ![-1, 1, 1, 0, 0, 0], ![1, -1, 1, 0, 0, 0], ![1, 1, -2, 1, 0, 0],
                ![-1, -1, 1, 0, 0, 0]],
        b₂ := 0,
        w₃ := ![1, -1, 1/2, 1/2, 1, -1/2],
        b₃ := 0 }
    let Exact : MaxCaterpillar.Network 4 6 6 → Prop := fun net => ∀ x : Fin 4 → ℝ,
      (Finset.univ.sum fun k : Fin 6 => net.w₃ k * max 0
        ((Finset.univ.sum fun j : Fin 6 => net.W₂ k j * max 0
          ((Finset.univ.sum fun i : Fin 4 => net.W₁ j i * x i) + net.b₁ j)) + net.b₂ k)) +
        net.b₃ = Finset.univ.sup' Finset.univ_nonempty x
    let X := {net : MaxCaterpillar.Network 4 6 6 // Exact net}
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
    let S : Setoid X := Setoid.mk (EqvGen R) (EqvGen.is_equivalence R)
    ∃ hfork : Exact fork, ∀ net : X,
      Quotient.mk S net ∈ @connectedComponent (Quotient S)
          (TopologicalSpace.coinduced (Quotient.mk S) τ) (Quotient.mk S ⟨fork, hfork⟩) →
        ¬ ((∃ j : Fin 6, (∀ k : Fin 6, net.val.W₂ k j = 0) ∨
              ((∀ i : Fin 4, net.val.W₁ j i = 0) ∧ net.val.b₁ j = 0)) ∨
            ∃ k : Fin 6, net.val.w₃ k = 0 ∨
              ((∀ j : Fin 6, net.val.W₂ k j = 0) ∧ net.val.b₂ k = 0)) := by
  intro fork Exact X R τ S
  refine ⟨MaxCaterpillar.Fiber.WipStar66.forkNet_exact, ?_⟩
  refine forkirr66_audit_transport τ R (@MaxCaterpillar.Fiber.SymmetryStep 4 6 6 _)
    (fun a b => (forkirr66_audit_step_iff a b).symm) _ _ ?_
  intro net hnet hrem
  exact MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_irreducible
    ⟨net, hrem, ConnectedComponents.coe_eq_coe'.mpr hnet⟩

/-! ## The strong version with `IsExpansionOf` written out -/

theorem forkirr66_audit_expansion_iff {H₁ H₂ h₁ h₂ : ℕ} (big : MaxCaterpillar.Network 4 H₁ H₂)
    (small : MaxCaterpillar.Network 4 h₁ h₂) (φ₁ : Fin H₁ → Option (Fin h₁))
    (φ₂ : Fin H₂ → Option (Fin h₂)) :
    MaxCaterpillar.Fiber.Padding.Strong.IsExpansionOf big small φ₁ φ₂ ↔
      (∀ (J : Fin H₁) (j : Fin h₁), φ₁ J = some j → ∀ i : Fin 4, big.W₁ J i = small.W₁ j i) ∧
      (∀ (J : Fin H₁) (j : Fin h₁), φ₁ J = some j → big.b₁ J = small.b₁ j) ∧
      (∀ (K : Fin H₂) (k : Fin h₂), φ₂ K = some k → ∀ j : Fin h₁,
        (Finset.univ.sum fun J : Fin H₁ => if φ₁ J = some j then big.W₂ K J else 0) =
          small.W₂ k j) ∧
      (∀ (K : Fin H₂) (k : Fin h₂), φ₂ K = some k → big.b₂ K = small.b₂ k) ∧
      (∀ k : Fin h₂,
        (Finset.univ.sum fun K : Fin H₂ => if φ₂ K = some k then big.w₃ K else 0) =
          small.w₃ k) ∧
      big.b₃ = small.b₃ ∧
      (∀ J : Fin H₁, φ₁ J = none →
        (∀ k : Fin H₂, big.W₂ k J = 0) ∨ ((∀ i : Fin 4, big.W₁ J i = 0) ∧ big.b₁ J = 0)) ∧
      (∀ K : Fin H₂, φ₂ K = none →
        big.w₃ K = 0 ∨ ((∀ j : Fin H₁, big.W₂ K j = 0) ∧ big.b₂ K = 0)) :=
  ⟨fun h => ⟨h.W₁, h.b₁, h.W₂, h.b₂, h.w₃, h.b₃, h.extra₁, h.extra₂⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- No exact network in the component of the fork network is an expansion (copies with equal
incoming rows and biases, split outgoing weights, additional removable neurons) of an exact
network of a strictly smaller architecture. -/
theorem forkirr66_audit_strong_unfolded (net : MaxCaterpillar.Fiber.ExactFiber 4 6 6)
    (hC : MaxCaterpillar.Fiber.quotientMk net ∈
      connectedComponent (MaxCaterpillar.Fiber.quotientMk
        (⟨MaxCaterpillar.Fiber.WipStar66.forkNet, MaxCaterpillar.Fiber.WipStar66.forkNet_exact⟩ :
          MaxCaterpillar.Fiber.ExactFiber 4 6 6))) :
    ¬ ∃ (h₁ h₂ : ℕ) (small : MaxCaterpillar.Network 4 h₁ h₂)
        (φ₁ : Fin 6 → Option (Fin h₁)) (φ₂ : Fin 6 → Option (Fin h₂)),
      h₁ ≤ 6 ∧ h₂ ≤ 6 ∧ (h₁ < 6 ∨ h₂ < 6) ∧
      (∀ x : Fin 4 → ℝ, small.eval x = MaxCaterpillar.Maximum 4 x) ∧
      (∀ (J : Fin 6) (j : Fin h₁), φ₁ J = some j → ∀ i : Fin 4, net.val.W₁ J i = small.W₁ j i) ∧
      (∀ (J : Fin 6) (j : Fin h₁), φ₁ J = some j → net.val.b₁ J = small.b₁ j) ∧
      (∀ (K : Fin 6) (k : Fin h₂), φ₂ K = some k → ∀ j : Fin h₁,
        (Finset.univ.sum fun J : Fin 6 => if φ₁ J = some j then net.val.W₂ K J else 0) =
          small.W₂ k j) ∧
      (∀ (K : Fin 6) (k : Fin h₂), φ₂ K = some k → net.val.b₂ K = small.b₂ k) ∧
      (∀ k : Fin h₂,
        (Finset.univ.sum fun K : Fin 6 => if φ₂ K = some k then net.val.w₃ K else 0) =
          small.w₃ k) ∧
      net.val.b₃ = small.b₃ ∧
      (∀ J : Fin 6, φ₁ J = none →
        (∀ k : Fin 6, net.val.W₂ k J = 0) ∨
          ((∀ i : Fin 4, net.val.W₁ J i = 0) ∧ net.val.b₁ J = 0)) ∧
      (∀ K : Fin 6, φ₂ K = none →
        net.val.w₃ K = 0 ∨ ((∀ j : Fin 6, net.val.W₂ K j = 0) ∧ net.val.b₂ K = 0)) := by
  rintro ⟨h₁, h₂, small, φ₁, φ₂, hle₁, hle₂, hlt, hsmall, hexp⟩
  exact MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_component_not_expandedSolution net
    (ConnectedComponents.coe_eq_coe'.mpr hC)
    ⟨h₁, h₂, small, φ₁, φ₂, hle₁, hle₂, hlt, hsmall,
      (forkirr66_audit_expansion_iff net.val small φ₁ φ₂).mpr hexp⟩

/-! ## Nonvacuity -/

/-- (6,6) also has a reducible component, so irreducibility is a property of the fork
component and not of every component; the strong hypothesis holds for the fork point itself. -/
example : (∃ C : ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6),
      MaxCaterpillar.Fiber.Padding.IsReducibleComponent C) ∧
    MaxCaterpillar.Fiber.quotientMk MaxCaterpillar.Fiber.WipForkIrr66.forkPoint ∈
      connectedComponent (MaxCaterpillar.Fiber.quotientMk
        (⟨MaxCaterpillar.Fiber.WipStar66.forkNet, MaxCaterpillar.Fiber.WipStar66.forkNet_exact⟩ :
          MaxCaterpillar.Fiber.ExactFiber 4 6 6)) :=
  ⟨MaxCaterpillar.Fiber.Padding.max4_exists_reducible_component_succ_second (h₁ := 6) (h₂ := 5)
    le_rfl (by norm_num), mem_connectedComponent⟩

/-! ## Axioms -/

#print axioms MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_irreducible
#print axioms MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_exists_irreducible_component
#print axioms MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_component_not_expandedSolution
#print axioms MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_component_not_mergeableOrRedundant
#print axioms MaxCaterpillar.Fiber.WipForkIrr66.not_lowFork_of_exact_six_five
#print axioms MaxCaterpillar.Fiber.WipForkIrr66.not_hasRemovableNeuron_of_lowFork
#print axioms MaxCaterpillar.Fiber.WipForkIrr66.not_isReducibleComponent_of_lowFork
#print axioms MaxCaterpillar.Fiber.WipForkIrr66.not_expandedSolution_of_lowFork
#print axioms forkirr66_audit_removable_iff
#print axioms forkirr66_audit_reducible_iff
#print axioms forkirr66_audit_step_iff
#print axioms forkirr66_audit_transport
#print axioms forkirr66_audit_unfolded
#print axioms forkirr66_audit_expansion_iff
#print axioms forkirr66_audit_strong_unfolded
