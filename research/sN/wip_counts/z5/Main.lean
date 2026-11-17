import research.sN.wip_counts.z5.N0Main
import research.sN.wip_counts.normal73z2.arch.Strata
import research.sN.wip_counts.normal73z2.arch.Roles
import MaxCaterpillar.Fiber.Bias

/-! # z5: exact `(7,3)` networks with five zero-sum first rows

`z5_component` : every exact `(7,3)` network for `max₄` whose first weight matrix has exactly
five rows with zero coordinate sum lies in the component of `ref73`.

Route: bias path to the zero-bias network; two nonnegatively proportional rows → listed
degeneracy → removable neuron; otherwise the stratum `(1,5,1)` with negatively proportional
single carriers (`Z5Data`), the roles, the comparator (`z5_comparator`) and its three row lines
(`comparator_rows3`), the collapse (`collapse_component`) and `n0_component`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators Classical MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 MaxCaterpillar.Fiber.WipNormal73z2
open MaxCaterpillar.Fiber.Padding

/-- **Five zero-sum first rows.** -/
theorem z5_component (net : ExactFiber 4 7 3)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 5) :
    (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk WipPlanar73.ref73) := by
  -- the bias path
  set net0 := zeroBiasFiber net with h0
  have e0 : (ConnectedComponents.mk (quotientMk net) :
      ConnectedComponents (SymmetryQuotient 4 7 3)) = ConnectedComponents.mk (quotientMk net0) :=
    quotient_component_eq_of_joined ⟨biasPath net⟩
  rw [e0]
  have hz0 : (Finset.univ.filter fun j => (∑ i, net0.val.W₁ j i) = 0).card = 5 := hz
  have hzb : net0.val.HasZeroBiases := net.val.zeroBias_hasZeroBiases
  have hex : ∀ x, net0.val.eval x = Maximum 4 x := net0.property
  have href : WipPlanar73.ref73 = WipPlanar73.C73.padFiber 1 WipPlanar73.C73.sgn63 := rfl
  -- degenerate case: two proportional first-layer rows
  by_cases hdeg : ∃ j j' : Fin 7, Strong.FirstProportional net0.val j j'
  · obtain ⟨j, j', hp⟩ := hdeg
    have hl : Strong.HasListedDegeneracy net0.val := Or.inr (Or.inl ⟨j, j', hp⟩)
    obtain ⟨net1, hj1, hrem⟩ := Strong.exists_joined_hasRemovableNeuron net0
      hl.hasMergeableOrRedundantNeuron
    rw [quotient_component_eq_of_joined hj1, href]
    exact WipPlanar73.C73.max4_7_3_removable_component net1 hrem
  set nt := net0.val.toZ with hnt
  have hnp : NoProp nt := by
    intro j j' hjj t ht hA
    apply hdeg
    refine ⟨j, j', hjj, t, ht, hA, ?_⟩
    rw [hzb.1]
    simp
  have hz' : ∀ x, nt.eval x = Maximum 4 x := net0.val.toZ_eval_of_max hex
  -- the stratum `(1,5,1)`
  obtain ⟨P, Z, M, hP, hZ, hM, hcases⟩ := C74.max4_seven_rows_strata net0.val hex
  have hZ5 : Z = 5 := by rw [hZ]; exact hz0
  have hPM : P = 1 ∧ M = 1 := by
    rcases hcases with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨h1, -, h3⟩
    · rw [h2] at hZ5; norm_num at hZ5
    · rw [h2] at hZ5; norm_num at hZ5
    · rw [h2] at hZ5; norm_num at hZ5
    · rw [h2] at hZ5; norm_num at hZ5
    · rw [h2] at hZ5; norm_num at hZ5
    · exact ⟨h1, h3⟩
  have hP1 : (Finset.univ.filter fun j : Fin 7 => 0 < ∑ i, net0.val.W₁ j i).card = 1 := by
    rw [← hP]; exact hPM.1
  have hM1 : (Finset.univ.filter fun j : Fin 7 => (∑ i, net0.val.W₁ j i) < 0).card = 1 := by
    rw [← hM]; exact hPM.2
  obtain ⟨a, b, κ, hab, hκ, hsa, -, hAb, hother⟩ :=
    C74.max4_seven_single_carriers net0.val hex hP1 hM1
  have D : Z5Data nt :=
    { a := a
      b := b
      κ := κ
      hab := hab
      hκ := hκ
      hsa := hsa
      hAb := hAb
      hz := hother }
  -- the roles and the comparison neuron
  obtain ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, hor⟩ :=
    C73.max4_7_3_roles net0.val hex
  obtain ⟨hWa, hWb, p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, hΦ⟩ :=
    z5_comparator D hz' hnm hnc hmc hTn hdn hTm hdm hTc hdc hor
  have C : CompData nt D c p q r s := ⟨hpq, hpr, hps, hqr, hqs, hrs, hdc, hWa, hWb, hΦ⟩
  obtain ⟨ν3, hν, hα, hrows3⟩ := comparator_rows3 D C hnp
  have hrows : ∀ j, nt.W c j ≠ 0 →
      (∃ l1 l2 : ℝ, nt.A j = l1 • (unitVec p - unitVec q) + l2 • ν3) ∨
      (∃ κ : ℝ, nt.A j = κ • (unitVec r - unitVec s)) := by
    intro j hj
    rcases hrows3 j hj with ⟨κ, hκ⟩ | ⟨κ, hκ⟩ | hr
    · exact Or.inl ⟨κ, 0, by rw [hκ, zero_smul, add_zero]⟩
    · exact Or.inl ⟨0, κ, by rw [hκ, zero_smul, zero_add]⟩
    · exact Or.inr hr
  have e1 := collapse_component D hz' hnm hnc hmc C hν hα hrows
  have e2 := n0_component hz' D hnm hnc hmc hdn hdm C hν hα hrows3
    (colN_exact D hz' hnm hnc hmc C hν hα hrows 0 le_rfl)
  rw [← zfib_eq net0 hzb hz', e1, e2]

end MaxCaterpillar.Fiber.WipZ5
