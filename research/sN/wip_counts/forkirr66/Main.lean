import research.sN.wip_counts.star66.ForkClopen
import research.sN.fiber_padding.Max465
import research.sN.fiber_padding.strong.Expansion

/-! # The (6,6) fork component is irreducible

`forkPoint`: the exact zero-bias network `WipStar66.forkNet` of widths (6,6), whose first
hidden layer is the inward fork with `α = β = 1/2`, `κ = 3/4 < 1`.

* `not_lowFork_of_exact_six_five`: no exact `Network 4 6 5` (arbitrary biases) has a
  `κ < 1` inward-fork first matrix (library trichotomy paired / mixed / star at (6,5), and
  sep66's invariants `inX_inPM_disjoint`, star66's `not_lowFork_of_starForm`);
* `not_hasRemovableNeuron_of_lowFork`: an exact `Network 4 6 6` with a `κ < 1` fork first
  matrix has no removable hidden neuron (deleting a first-hidden-layer neuron would give
  first width five, `Padding.not_firstRemovable_of_exact`; deleting a second-hidden-layer
  neuron keeps the first matrix and gives an exact `Network 4 6 5`);
* `lowFork_of_component_eq`: every network in the component of a `κ < 1` fork network is a
  `κ < 1` fork network (star66: `setLF` clopen and symmetry invariant);
* headlines `max4_6_6_fork_irreducible`, `max4_6_6_exists_irreducible_component`, and the
  strong versions `max4_6_6_fork_component_not_expandedSolution`,
  `max4_6_6_fork_component_not_mergeableOrRedundant`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipForkIrr66

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
  MaxCaterpillar.Fiber.WipStar66 MaxCaterpillar.Fiber.WipSep66 MaxCaterpillar.Fiber.Padding

/-- The fork network of star66 (`κ = 3/4`) with its exactness proof. -/
noncomputable def forkPoint : ExactFiber 4 6 6 := ⟨WipStar66.forkNet, WipStar66.forkNet_exact⟩

/-- `LowForkForm` depends only on the first weight matrix. -/
theorem lowFork_of_W₁_eq {h₂ h₂' : ℕ} {a : Network 4 6 h₂} {b : Network 4 6 h₂'}
    (hW : a.W₁ = b.W₁) (h : LowForkForm b) : LowForkForm a := by
  obtain ⟨α, β, κ, hα, hβ, hαβ, hκ, hκ1, s, hs, p, q, hb⟩ := h
  exact ⟨α, β, κ, hα, hβ, hαβ, hκ, hκ1, s, hs, p, q, fun j i => by rw [hW]; exact hb j i⟩

/-- **No exact (6,5) network has an inward-fork first matrix with `κ < 1`** (arbitrary
real weights and biases). -/
theorem not_lowFork_of_exact_six_five (net : Network 4 6 5)
    (hnet : ∀ x, net.eval x = Maximum 4 x) : ¬ LowForkForm net := by
  intro hL
  have hX : InX net := Or.inr (Or.inr hL.forkForm)
  rcases Count65.max4_first_matrix_trichotomy net hnet with hp | hm | hs
  · exact inX_inPM_disjoint net ⟨hX, Or.inl ((pairedForm_iff net).mpr hp)⟩
  · exact inX_inPM_disjoint net ⟨hX, Or.inr ((mixedForm_iff net).mpr hm)⟩
  · exact not_lowFork_of_starForm net ((starForm_iff net).mpr hs) hL

/-- **An exact (6,6) network with a `κ < 1` inward-fork first matrix has no removable
hidden neuron** (zero outgoing weights, or zero incoming weights and zero bias). -/
theorem not_hasRemovableNeuron_of_lowFork (net : Network 4 6 6)
    (hnet : ∀ x, net.eval x = Maximum 4 x) (hL : LowForkForm net) :
    ¬ HasRemovableNeuron net := by
  rintro (⟨j, hj⟩ | ⟨k, hk⟩)
  · exact not_firstRemovable_of_exact net hnet j hj
  · have hex : ∀ x, (removeSecond (h₂ := 5) net k).eval x = Maximum 4 x :=
      fun x => (removeSecond_eval (h₂ := 5) net k hk x).trans (hnet x)
    exact not_lowFork_of_exact_six_five _ hex (lowFork_of_W₁_eq rfl hL)

/-- Every network in the component of a `κ < 1` fork network is a `κ < 1` fork network. -/
theorem lowFork_of_component_eq {a b : ExactFiber 4 6 6} (ha : LowForkForm a.val)
    (hab : (ConnectedComponents.mk (quotientMk b) :
        ConnectedComponents (SymmetryQuotient 4 6 6)) = ConnectedComponents.mk (quotientMk a)) :
    LowForkForm b.val := by
  by_contra hb
  exact component_ne_of_lowFork a b ha hb hab.symm

/-- The component of every exact `κ < 1` fork network at widths (6,6) is irreducible. -/
theorem not_isReducibleComponent_of_lowFork (a : ExactFiber 4 6 6) (ha : LowForkForm a.val) :
    ¬ IsReducibleComponent
      (ConnectedComponents.mk (quotientMk a) : ConnectedComponents (SymmetryQuotient 4 6 6)) := by
  rintro ⟨b, hrem, hb⟩
  exact not_hasRemovableNeuron_of_lowFork b.val b.property (lowFork_of_component_eq ha hb) hrem

/-- **The (6,6) fork component is irreducible**: no network in the component of the
symmetry quotient containing the fork network has a removable hidden neuron. -/
theorem max4_6_6_fork_irreducible :
    ¬ MaxCaterpillar.Fiber.Padding.IsReducibleComponent
      (ConnectedComponents.mk (quotientMk forkPoint) :
        ConnectedComponents (SymmetryQuotient 4 6 6)) :=
  not_isReducibleComponent_of_lowFork forkPoint forkNet_lowForkForm

/-- **Some component of the MAX4 symmetry quotient at widths (6,6) is irreducible.** -/
theorem max4_6_6_exists_irreducible_component :
    ∃ C : ConnectedComponents (SymmetryQuotient 4 6 6),
      ¬ MaxCaterpillar.Fiber.Padding.IsReducibleComponent C :=
  ⟨_, max4_6_6_fork_irreducible⟩

/-! ## Strong versions -/

/-- **Strong version.** No network in the fork component is an expansion (zero padding,
duplication of hidden neurons with split outgoing weights, and their compositions) of an
exact network of a strictly smaller architecture. -/
theorem max4_6_6_fork_component_not_expandedSolution (net : ExactFiber 4 6 6)
    (hC : (ConnectedComponents.mk (quotientMk net) :
        ConnectedComponents (SymmetryQuotient 4 6 6)) =
      ConnectedComponents.mk (quotientMk forkPoint)) :
    ¬ Strong.IsExpandedSolution net.val := fun h =>
  max4_6_6_fork_irreducible ((Strong.isReducibleComponent_iff_expanded _).mpr ⟨net, h, hC⟩)

/-- No network in the fork component has a mergeable or redundant hidden neuron
(`Strong.HasMergeableOrRedundantNeuron`: a removable neuron, a hidden neuron whose output is
an affine combination of the other outputs of its layer, or an absorbable always-active
second-hidden-layer neuron). -/
theorem max4_6_6_fork_component_not_mergeableOrRedundant (net : ExactFiber 4 6 6)
    (hC : (ConnectedComponents.mk (quotientMk net) :
        ConnectedComponents (SymmetryQuotient 4 6 6)) =
      ConnectedComponents.mk (quotientMk forkPoint)) :
    ¬ Strong.HasMergeableOrRedundantNeuron net.val := fun h =>
  max4_6_6_fork_irreducible
    ((Strong.isReducibleComponent_iff_mergeableOrRedundant _).mpr ⟨net, h, hC⟩)

/-- Pointwise strong version: no exact (6,6) network with a `κ < 1` inward-fork first
matrix is an expansion of an exact network of a strictly smaller architecture. -/
theorem not_expandedSolution_of_lowFork (net : Network 4 6 6)
    (hnet : ∀ x, net.eval x = Maximum 4 x) (hL : LowForkForm net) :
    ¬ Strong.IsExpandedSolution net := fun h =>
  not_isReducibleComponent_of_lowFork ⟨net, hnet⟩ hL
    ((Strong.isReducibleComponent_iff_expanded _).mpr ⟨⟨net, hnet⟩, h, rfl⟩)

end MaxCaterpillar.Fiber.WipForkIrr66
