import research.sN.wip_counts.relay73.Static
import research.sN.wip_counts.relay73.Z3Root
import research.sN.wip_counts.relay73.StarInv241
import research.sN.wip_counts.planar73.Main
import research.sN.wip_counts.planar73.c73.Main
import research.sN.fiber_padding.strong.Strong
import MaxCaterpillar.Fiber.Bias

/-! # relay73 / Main: the lane final theorem (step `a7b_final`)

`cform34_oneGate` : an exact `(7,3)` network for `max₄` with three or four first rows of
coordinate sum zero and an effective one-gate `+∞` end (`OneGateEnd`) lies in the component of
`WipPlanar73.ref73` or in the component of a network in comparator form `CForm`.

Route (as in `WipZ5.z5_component`):
1. bias path `biasPath net` into `net0 = zeroBiasFiber net`; `net0.val.toZ = net.val.toZ`, so
   `OneGateEnd` and the zero-sum row count carry over definitionally;
2. two nonnegatively proportional first rows (`Strong.FirstProportional`) give a listed
   degeneracy, a removable neuron (`Strong.exists_joined_hasRemovableNeuron`) and the component
   of `ref73` (`WipPlanar73.C73.max4_7_3_removable_component`); otherwise `NoProp`;
3. `roles73_exists` gives a role tuple `Roles73 net0 n m c p q r s`;
4. `CorrZero73 net0 c`: for `z = 3` by `z3_corr`; for `z = 4` by `z4_nonstar`, whose non-star
   hypothesis is `star4_false`;
5. `cform_of_corr` gives the `CForm` network in the component of `net0`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipRelay73

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.Padding

/-- **Lane final theorem.** Three or four zero-sum first rows and a one-gate `+∞` end: the
component of `ref73` or the component of a network in comparator form. -/
theorem cform34_oneGate (net : ExactFiber 4 7 3) (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3 ∨ (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 4) (h1 : OneGateEnd net) : (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) = ConnectedComponents.mk (quotientMk WipPlanar73.ref73) ∨ ∃ net' : ExactFiber 4 7 3, CForm net'.val ∧ (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) = ConnectedComponents.mk (quotientMk net') := by
  -- the bias path
  set net0 := zeroBiasFiber net
  have e0 : (ConnectedComponents.mk (quotientMk net) :
      ConnectedComponents (SymmetryQuotient 4 7 3)) = ConnectedComponents.mk (quotientMk net0) :=
    quotient_component_eq_of_joined ⟨biasPath net⟩
  rw [e0]
  have hz0 : (Finset.univ.filter fun j => (∑ i, net0.val.W₁ j i) = 0).card = 3 ∨
      (Finset.univ.filter fun j => (∑ i, net0.val.W₁ j i) = 0).card = 4 := hz
  have h10 : OneGateEnd net0 := h1
  have hzb : net0.val.HasZeroBiases := net.val.zeroBias_hasZeroBiases
  -- degenerate case: two nonnegatively proportional first-layer rows
  by_cases hdeg : ∃ j j' : Fin 7, Strong.FirstProportional net0.val j j'
  · left
    obtain ⟨j, j', hp⟩ := hdeg
    have hl : Strong.HasListedDegeneracy net0.val := Or.inr (Or.inl ⟨j, j', hp⟩)
    obtain ⟨net1, hj1, hrem⟩ := Strong.exists_joined_hasRemovableNeuron net0
      hl.hasMergeableOrRedundantNeuron
    have href : WipPlanar73.ref73 = WipPlanar73.C73.padFiber 1 WipPlanar73.C73.sgn63 := rfl
    rw [quotient_component_eq_of_joined hj1, href]
    exact WipPlanar73.C73.max4_7_3_removable_component net1 hrem
  right
  have hnp : WipNormal73z2.NoProp net0.val.toZ := by
    intro j j' hjj t ht hA
    apply hdeg
    refine ⟨j, j', hjj, t, ht, hA, ?_⟩
    rw [hzb.1]
    simp
  -- the roles and `corr_c ≡ 0`
  obtain ⟨n, m, c, p, q, r, s, hR⟩ := roles73_exists net0 h10
  have hcz : CorrZero73 net0 c := by
    rcases hz0 with h3 | h4
    · exact z3_corr net0 hR hnp h3
    · exact z4_nonstar net0 hR hnp h4 (star4_false net0 hR h4)
  exact cform_of_corr net0 hzb hR hcz

end MaxCaterpillar.Fiber.WipRelay73

#print axioms MaxCaterpillar.Fiber.WipRelay73.cform34_oneGate
