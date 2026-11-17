import research.sN.fiber_counts.c64.Bridge

/-! # The Max4 fiber at widths (6,4) has exactly one connected component modulo symmetries

`HasComponentCount 4 6 4 1`: the exact fiber of two-hidden-layer ReLU networks of widths
(6,4) computing the maximum of four inputs, modulo positive neuron rescalings and the
hidden/input permutations (`SymmetryStep`), has exactly one connected component. The
component is the path component of the signed endpoint over the identity code,
`EposQ identityCode identityCode_ne`.
-/
set_option autoImplicit false
noncomputable section
namespace MaxCaterpillar.Fiber.C64
open MaxCaterpillar.Fiber.Count65.Paired

/-- The zero-bias symmetry quotient of the (6,4) fiber is path connected. -/
theorem zeroBiasQuotient_pathConnected :
    PathConnectedSpace (ZeroBiasSymmetryQuotient 4 6 4) :=
  ⟨⟨EposQ identityCode identityCode_ne⟩,
    fun x y => (quotient_joined_base x).trans (quotient_joined_base y).symm⟩

/-- The zero-bias symmetry quotient of the (6,4) fiber has exactly one component. -/
theorem zeroBias_component_count :
    Nonempty (ConnectedComponents (ZeroBiasSymmetryQuotient 4 6 4) ≃ Fin 1) := by
  haveI := zeroBiasQuotient_pathConnected
  have hsub : ∀ a b : ConnectedComponents (ZeroBiasSymmetryQuotient 4 6 4), a = b := by
    intro a b
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    rw [ConnectedComponents.coe_eq_coe, PreconnectedSpace.connectedComponent_eq_univ x,
      PreconnectedSpace.connectedComponent_eq_univ y]
  exact ⟨{ toFun := fun _ => 0
           invFun := fun _ => ((EposQ identityCode identityCode_ne :
             ZeroBiasSymmetryQuotient 4 6 4) : ConnectedComponents _)
           left_inv := fun a => hsub _ _
           right_inv := fun i => Subsingleton.elim _ _ }⟩

/-- **Main theorem.** The Max4 fiber at widths (6,4), modulo the stated symmetries, has
exactly one connected component. -/
theorem max4_6_4_component_count : HasComponentCount 4 6 4 1 :=
  (hasComponentCount_iff_zeroBias 1).mpr zeroBias_component_count

/-- The same statement with the definition of `HasComponentCount` unfolded. -/
theorem max4_6_4_component_count_unfolded :
    Nonempty (ConnectedComponents (SymmetryQuotient 4 6 4) ≃ Fin 1) :=
  max4_6_4_component_count

/-- Nonvacuity: the quotient is inhabited (so the single component is a genuine one). -/
theorem max4_6_4_quotient_nonempty : Nonempty (SymmetryQuotient 4 6 4) :=
  ⟨quotientMk (cfgPt identityCode identityCode_ne _ _ (epos_exact identityCode)).val⟩

-- Independent statement checks.
example : HasComponentCount 4 6 4 1 := max4_6_4_component_count
example : Nonempty (ConnectedComponents (Quotient (symmetrySetoid 4 6 4)) ≃ Fin 1) :=
  max4_6_4_component_count
example : ∀ (U : Fin 2 → Fin 2 → ℝ), codeDet U ≠ 0 → ∀ (W : Fin 4 → Feat) (w : Fin 4 → ℝ),
    ExactK U W w → Conn U (W, w) (Epos U) := conn_Epos

#print axioms max4_6_4_component_count
#print axioms max4_6_4_component_count_unfolded
#print axioms max4_6_4_quotient_nonempty
#print axioms zeroBiasQuotient_pathConnected
#print axioms conn_Epos
end MaxCaterpillar.Fiber.C64
