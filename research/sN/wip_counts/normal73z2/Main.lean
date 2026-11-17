import research.sN.wip_counts.normal73z2.Assembly
import research.sN.wip_counts.planar73.c73.Main
import research.sN.fiber_padding.strong.Strong
import MaxCaterpillar.Fiber.Bias

/-! # Normal form of exact `(7,3)` networks with two zero-sum rows

`normalFormP7_z2` : every exact `(7,3)` network whose first weight matrix has exactly two rows
with zero coordinate sum lies in the component of `ref73` (when two first-layer rows are
positively proportional) or in the component of a `P7Form` network.

Route: bias path to the zero-bias network; listed degeneracy → removable neuron → `ref73`;
otherwise frame (`C74.max4_seven_two_invariant_frame`), roles (`C73.max4_7_3_roles`), comparison
far field (`comparator_plus`), the normal form `znet_normal` (the comparison neuron vanishes on
the cross tie cones of positive maximum, `gate_zero_cross`; finite cancellation
`comb_empty`), and the symmetry normalization `assemble`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipNormal73z2

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber BigOperators
open MaxCaterpillar.Fiber.Padding MaxCaterpillar.Fiber.Padding.Strong
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73

/-- Frame data from the frame lemma, in the form used by `znet_normal`. -/
lemma frameData_of (net : Network 4 7 3) (p q r s : Fin 4) (j k : Fin 7) (ca cb : ℝ)
    (hjk : j ≠ k)
    (hset : (Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) = 0) = {j, k})
    (hpq : p ≠ q) (hrs : r ≠ s) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
    (hca : 0 < ca) (hcb : 0 < cb)
    (hAj : ∀ i, net.W₁ j i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0))
    (hAk : ∀ i, net.W₁ k i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0)) :
    FrameData net.toZ p q r s j k ca cb where
  hpq := hpq
  hpr := hpr
  hps := hps
  hqr := hqr
  hqs := hqs
  hrs := hrs
  hjk := hjk
  hca := hca
  hcb := hcb
  hzero := by
    intro j'
    have e : net.toZ.s j' = ∑ i, net.W₁ j' i := rfl
    rw [e]
    constructor
    · intro hs
      have hm : j' ∈ Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) = 0 := by simp [hs]
      rw [hset] at hm
      simpa using hm
    · intro hj
      have hm : j' ∈ ({j, k} : Finset (Fin 7)) := by
        rcases hj with rfl | rfl <;> simp
      rw [← hset] at hm
      simpa using hm
  hA0 := fun x => lin_root ca p q _ hAj x
  hB0 := fun x => lin_root cb r s _ hAk x

/-- **Normal form in the strata with two zero-sum rows.** -/
theorem normalFormP7_z2 (net : ExactFiber 4 7 3)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 2) :
    (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
        ConnectedComponents.mk (quotientMk ref73) ∨
      ∃ net' : ExactFiber 4 7 3, P7Form net'.val ∧
        (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
          ConnectedComponents.mk (quotientMk net') := by
  classical
  -- the bias path
  set net0 := zeroBiasFiber net with h0
  have e0 : (ConnectedComponents.mk (quotientMk net) :
      ConnectedComponents (SymmetryQuotient 4 7 3)) = ConnectedComponents.mk (quotientMk net0) :=
    quotient_component_eq_of_joined ⟨biasPath net⟩
  rw [e0]
  have hz0 : (Finset.univ.filter fun j => (∑ i, net0.val.W₁ j i) = 0).card = 2 := hz
  have hzb : net0.val.HasZeroBiases := net.val.zeroBias_hasZeroBiases
  have hex : ∀ x, net0.val.eval x = Maximum 4 x := net0.property
  -- degenerate case: two proportional first-layer rows
  by_cases hdeg : ∃ j j' : Fin 7, FirstProportional net0.val j j'
  · left
    obtain ⟨j, j', hp⟩ := hdeg
    have hl : HasListedDegeneracy net0.val := Or.inr (Or.inl ⟨j, j', hp⟩)
    obtain ⟨net1, hj1, hrem⟩ := exists_joined_hasRemovableNeuron net0
      hl.hasMergeableOrRedundantNeuron
    have e1 : (ConnectedComponents.mk (quotientMk net0) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) = ConnectedComponents.mk (quotientMk net1) :=
      quotient_component_eq_of_joined hj1
    have href : ref73 = WipPlanar73.C73.padFiber 1 WipPlanar73.C73.sgn63 := rfl
    rw [e1, href]
    exact WipPlanar73.C73.max4_7_3_removable_component net1 hrem
  right
  set nt := net0.val.toZ with hnt
  have hnp : NoProp nt := by
    intro j j' hjj t ht hA
    apply hdeg
    refine ⟨j, j', hjj, t, ht, hA, ?_⟩
    rw [hzb.1]
    simp
  have hz' : ∀ x, nt.eval x = Maximum 4 x := net0.val.toZ_eval_of_max hex
  obtain ⟨j, k, p, q, r, s, ca, cb, hjk, hset, hpq, hrs, hpr, hps, hqr, hqs, hca, hcb, hAj, hAk,
    a, b, hab, hdet, hsupp, hside⟩ := C74.max4_seven_two_invariant_frame net0.val hex hz0
  obtain ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, -⟩ :=
    C73.max4_7_3_roles net0.val hex
  have F := frameData_of net0.val p q r s j k ca cb hjk hset hpq hrs hpr hps hqr hqs hca hcb
    hAj hAk
  have hk0 : ∀ k', k' ≠ c → nt.Tp k' = 0 → nt.d k' ≤ 0 := by
    intro k' hk hT
    rcases C73.fin3_cases n m c k' hnm hnc hmc with e | e | e
    · rw [e] at hT
      linarith
    · rw [e]
      exact hdm.le
    · exact absurd e hk
  obtain ⟨μ, hμ, hGp⟩ :=
    comparator_plus nt hz' p q r s hpq hpr hps hqr hqs hrs F.twoFrame c hTc hk0
  have hia : nt.A a p = 0 ∧ nt.A a r = 0 :=
    ⟨(hsupp p hpq hps).1, (hsupp r hqr.symm hrs).1⟩
  have hib : nt.A b p = 0 ∧ nt.A b r = 0 :=
    ⟨(hsupp p hpq hps).2, (hsupp r hqr.symm hrs).2⟩
  have hside' : (∀ j', 0 < nt.s j' ↔ j' = a ∨ j' = b) ∨ (∀ j', nt.s j' < 0 ↔ j' = a ∨ j' = b) := by
    rcases hside with h1 | h1
    · left
      intro j'
      have := Finset.ext_iff.1 h1 j'
      simpa using this
    · right
      intro j'
      have := Finset.ext_iff.1 h1 j'
      simpa using this
  rcases lt_or_gt_of_ne hμ with hμn | hμp
  · -- negative `μ`: exchange the two pairs
    have F' := frameData_of net0.val r s p q k j cb ca hjk.symm
      (by rw [hset, Finset.pair_comm]) hrs hpq hpr.symm hqr.symm hps.symm hqs.symm hcb hca hAk hAj
    have hGp' : ∀ x, nt.Gp c x = -μ * (max (x r) (x s) - max (x p) (x q)) := by
      intro x
      rw [hGp]
      ring
    have hdet' : nt.A a s * nt.A b q - nt.A a q * nt.A b s ≠ 0 := by
      intro h'
      apply hdet
      change net0.val.W₁ a s * net0.val.W₁ b q - net0.val.W₁ a q * net0.val.W₁ b s = 0 at h'
      linarith
    obtain ⟨a', b', j7, c1, c2, hc1, hc2, hA', hB', hinj, wj0, wk0, wa, wb, w7, si1, si2, hd⟩ :=
      znet_normal nt hz' hnm hnc hmc hTn hdn hTm hdm hTc F' (neg_ne_zero.2 hμ) hGp' a b hab
        ⟨hia.2, hia.1⟩ ⟨hib.2, hib.1⟩ hdet' hside' hnp
    rw [abs_of_pos (neg_pos.2 hμn)] at hd
    exact assemble net0 hzb hnm hnc hmc hdn hdm hdc hrs hpr.symm hqr.symm hps.symm hqs.symm hpq
      hinj hcb hca hc1 hc2 (neg_pos.2 hμn) hAk hAj ⟨hia.2, hia.1⟩ ⟨hib.2, hib.1⟩ hA' hB'
      hdet' wj0 wk0 wa wb w7 si1 si2 hd
  · obtain ⟨a', b', j7, c1, c2, hc1, hc2, hA', hB', hinj, wj0, wk0, wa, wb, w7, si1, si2, hd⟩ :=
      znet_normal nt hz' hnm hnc hmc hTn hdn hTm hdm hTc F hμ hGp a b hab hia hib hdet hside' hnp
    rw [abs_of_pos hμp] at hd
    exact assemble net0 hzb hnm hnc hmc hdn hdm hdc hpq hpr hps hqr hqs hrs hinj hca hcb hc1 hc2
      hμp hAj hAk hia hib hA' hB' hdet wj0 wk0 wa wb w7 si1 si2 hd

end MaxCaterpillar.Fiber.WipNormal73z2
