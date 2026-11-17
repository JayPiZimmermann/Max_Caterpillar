import research.sN.wip_counts.coord.R2
import research.sN.wip_counts.z5.Main
import research.sN.wip_counts.relay73.Main
import research.sN.wip_counts.twogate73.Final
import research.sN.wip_counts.pp73.Main
import research.sN.wip_counts.normal73z2.arch.Strata

/-! # count73: the Max4 fiber at widths (7,3) has exactly one component

`max4_7_3_component_count : HasComponentCount 4 7 3 1`: the exact fiber of two-hidden-layer
ReLU networks of widths `(7,3)` computing the maximum of four inputs (biases allowed), modulo
positive rescalings of hidden neurons and permutations of hidden neurons and inputs, has
exactly one connected component.

Route. Let `z` be the number of first-hidden-layer rows with coordinate sum zero.
* `C74.max4_seven_rows_strata`: `z ∈ {2, 3, 4, 5}`.
* `z = 2`: `WipCoord.z2_component`; `z = 5`: `WipZ5.z5_component`.
* `z ∈ {3, 4}`: `WipRelay73.cform34_oneGate` (one-gate `+∞` end `OneGateEnd`) or
  `WipTwoGate73.cform34_twoGate` (`¬ OneGateEnd`); each gives the component of `ref73` or the
  component of a network in comparator form `CForm`, and `WipPP73.pp73` puts every `CForm`
  network in the component of `ref73`.
So every point of the quotient lies in the component of `WipPlanar73.ref73`
(`component_eq_ref73`); the quotient is inhabited by `ref73`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipCount73

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber

/-- The three copies of the comparator form agree. -/
theorem cForm_relay_iff_pp (net : Network 4 7 3) :
    WipRelay73.CForm net ↔ WipPP73.CForm net := Iff.rfl

theorem cForm_twoGate_iff_pp (net : Network 4 7 3) :
    WipTwoGate73.CForm net ↔ WipPP73.CForm net := Iff.rfl

/-- The two `OneGateEnd` predicates agree. -/
theorem oneGateEnd_twoGate_iff_relay (net : ExactFiber 4 7 3) :
    WipTwoGate73.OneGateEnd net ↔ WipRelay73.OneGateEnd net := Iff.rfl

/-- **Three or four zero-sum first rows.** -/
theorem z34_component (net : ExactFiber 4 7 3)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3 ∨
      (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 4) :
    (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk WipPlanar73.ref73) := by
  by_cases h1 : WipRelay73.OneGateEnd net
  · rcases WipRelay73.cform34_oneGate net hz h1 with h | ⟨net', hC, he⟩
    · exact h
    · exact he.trans (WipPP73.pp73 net' hC)
  · rcases WipTwoGate73.cform34_twoGate net hz h1 with h | ⟨net', hC, he⟩
    · exact h
    · exact he.trans (WipPP73.pp73 net' hC)

/-- **Every exact `(7,3)` network lies in the component of `ref73`.** -/
theorem component_eq_ref73 (net : ExactFiber 4 7 3) :
    (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk WipPlanar73.ref73) := by
  obtain ⟨P, Z, M, -, hZ, -, hcases⟩ :=
    WipNormal73z2.C74.max4_seven_rows_strata net.val net.property
  have hz2 : Z = 2 → (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 2 :=
    fun h => hZ.symm.trans h
  have hz3 : Z = 3 → (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3 :=
    fun h => hZ.symm.trans h
  have hz4 : Z = 4 → (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 4 :=
    fun h => hZ.symm.trans h
  have hz5 : Z = 5 → (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 5 :=
    fun h => hZ.symm.trans h
  rcases hcases with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
  · exact WipCoord.z2_component net (hz2 h)
  · exact WipCoord.z2_component net (hz2 h)
  · exact z34_component net (Or.inl (hz3 h))
  · exact z34_component net (Or.inr (hz4 h))
  · exact z34_component net (Or.inr (hz4 h))
  · exact WipZ5.z5_component net (hz5 h)

/-- Every point of the quotient lies in the component of `ref73`. -/
theorem quotient_component_eq_ref73 (a : SymmetryQuotient 4 7 3) :
    (ConnectedComponents.mk a : ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk WipPlanar73.ref73) := by
  obtain ⟨net, rfl⟩ := quotientMk_surjective a
  exact component_eq_ref73 net

/-- The quotient is inhabited, so the single component is a genuine one. -/
theorem max4_7_3_quotient_nonempty : Nonempty (SymmetryQuotient 4 7 3) :=
  ⟨quotientMk WipPlanar73.ref73⟩

/-- **Main theorem.** The Max4 fiber at widths `(7,3)`, modulo the stated symmetries, has
exactly one connected component. -/
theorem max4_7_3_component_count : HasComponentCount 4 7 3 1 := by
  have hsub : ∀ a b : ConnectedComponents (SymmetryQuotient 4 7 3), a = b := by
    intro a b
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    exact (quotient_component_eq_ref73 x).trans (quotient_component_eq_ref73 y).symm
  exact ⟨{ toFun := fun _ => 0
           invFun := fun _ => ConnectedComponents.mk (quotientMk WipPlanar73.ref73)
           left_inv := fun a => hsub _ _
           right_inv := fun i => Subsingleton.elim _ _ }⟩

/-- The same statement with `HasComponentCount` unfolded. -/
theorem max4_7_3_component_count_unfolded :
    Nonempty (ConnectedComponents (SymmetryQuotient 4 7 3) ≃ Fin 1) :=
  max4_7_3_component_count

end MaxCaterpillar.Fiber.WipCount73

#print axioms MaxCaterpillar.Fiber.WipCount73.component_eq_ref73
#print axioms MaxCaterpillar.Fiber.WipCount73.max4_7_3_component_count
#print axioms MaxCaterpillar.Fiber.WipCount73.max4_7_3_component_count_unfolded
