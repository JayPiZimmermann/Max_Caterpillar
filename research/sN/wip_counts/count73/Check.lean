import research.sN.wip_counts.count73.Main

/-! # count73 / Check: receipt for `max4_7_3_component_count`

No namespace is opened; every name is fully qualified. The target is restated as
`HasComponentCount 4 7 3 1` and with the definitions of `HasComponentCount` and
`SymmetryQuotient` unfolded, the definitions are printed, the three copies of `CForm` and the two
`OneGateEnd` predicates are compared by `Iff.rfl`, and the axioms are printed.
-/

set_option autoImplicit false

#print MaxCaterpillar.Fiber.HasComponentCount
#print MaxCaterpillar.Fiber.SymmetryQuotient
#print MaxCaterpillar.Fiber.symmetrySetoid
#print MaxCaterpillar.Fiber.SymmetryStep
#print MaxCaterpillar.Fiber.ExactFiber
#print MaxCaterpillar.Fiber.ExactSet

example : MaxCaterpillar.Fiber.HasComponentCount 4 7 3 1 :=
  MaxCaterpillar.Fiber.WipCount73.max4_7_3_component_count

example : Nonempty (ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 7 3) ≃ Fin 1) :=
  MaxCaterpillar.Fiber.WipCount73.max4_7_3_component_count

example : Nonempty (ConnectedComponents
    (Quotient (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3)) ≃ Fin 1) :=
  MaxCaterpillar.Fiber.WipCount73.max4_7_3_component_count

/-- Nonvacuity: the quotient is inhabited. -/
example : Nonempty (MaxCaterpillar.Fiber.SymmetryQuotient 4 7 3) :=
  MaxCaterpillar.Fiber.WipCount73.max4_7_3_quotient_nonempty

/-- The single component is that of the padded minimal network `ref73`. -/
example (net : MaxCaterpillar.Fiber.ExactFiber 4 7 3) :
    (ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk net) :
        ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk
        (MaxCaterpillar.Fiber.quotientMk MaxCaterpillar.Fiber.WipPlanar73.ref73) :=
  MaxCaterpillar.Fiber.WipCount73.component_eq_ref73 net

example (net : MaxCaterpillar.Network 4 7 3) :
    MaxCaterpillar.Fiber.WipRelay73.CForm net ↔ MaxCaterpillar.Fiber.WipPP73.CForm net := Iff.rfl
example (net : MaxCaterpillar.Network 4 7 3) :
    MaxCaterpillar.Fiber.WipTwoGate73.CForm net ↔ MaxCaterpillar.Fiber.WipPP73.CForm net :=
  Iff.rfl
example (net : MaxCaterpillar.Fiber.ExactFiber 4 7 3) :
    MaxCaterpillar.Fiber.WipTwoGate73.OneGateEnd net ↔
      MaxCaterpillar.Fiber.WipRelay73.OneGateEnd net := Iff.rfl

#check @MaxCaterpillar.Fiber.WipCount73.max4_7_3_component_count
#check @MaxCaterpillar.Fiber.WipCount73.max4_7_3_component_count_unfolded
#check @MaxCaterpillar.Fiber.WipCount73.component_eq_ref73
#print MaxCaterpillar.Fiber.WipPlanar73.ref73

#print axioms MaxCaterpillar.Fiber.WipCount73.max4_7_3_component_count
#print axioms MaxCaterpillar.Fiber.WipCount73.max4_7_3_component_count_unfolded
#print axioms MaxCaterpillar.Fiber.WipCount73.component_eq_ref73
#print axioms MaxCaterpillar.Fiber.WipCount73.max4_7_3_quotient_nonempty
