import research.sN.wip_counts.twogate73.Classify2
import research.sN.wip_counts.twogate73.SplitMinus
import research.sN.wip_counts.twogate73.MainA
import research.sN.wip_counts.twogate73.E1
import research.sN.wip_counts.twogate73.E2a
import research.sN.wip_counts.twogate73.E2b
import research.sN.wip_counts.twogate73.E3
import research.sN.wip_counts.twogate73.Z3Pairs
import research.sN.wip_counts.twogate73.CFormOf
import research.sN.wip_counts.z5.Cases
import research.sN.fiber_padding.strong.Strong
import research.sN.wip_counts.planar73.c73.Main
import MaxCaterpillar.Fiber.Bias

/-! # twogate73 / Final: the lane theorem `cform34_twoGate`

Step `b2z_assembly` of lane B. An exact `(7,3)` network with `z ∈ {3,4}` zero-sum first rows and
a genuine two-gate `+∞` end (`¬ OneGateEnd`) lies in the component of `ref73`, or in the
component of a network in comparator form `CForm`.

Route (as `WipZ5.z5_component`):
1. bias path to the zero-bias network `net0 = zeroBiasFiber net`; `hz`, `¬ OneGateEnd` transfer
   (both only read `W₁`, `W₂`, `w₃`);
2. two nonnegatively proportional first rows: listed degeneracy, removable neuron,
   `max4_7_3_removable_component` (left disjunct); otherwise `NoProp`;
3. `twoGate_classify_full net0`; `0 < β_m` and `β_c = 0 ∨ β_n = 0` from `C73.max4_7_3_roles`
   and `neg_neuron_unique`;
4. `MainCase`: `1 < |κ|` is impossible (`split_false`); `|κ| = 1` gives the comparator
   (`mainA_gamma`); `E1Case`, `E2aCase`, `E2bCase`, `E3Case` give it vacuously
   (`e1_comparator`, `e2a_comparator`, `e2b_comparator`, `e3_comparator`);
5. comparator ⇒ `TRoles` (`troles_of_comparator`, either orientation) ⇒ `CorrZero73`
   (`tcorr`) ⇒ `CForm` network in the same component (`cform_of_troles`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)
open MaxCaterpillar.Fiber.Padding

/-- From the main-case comparator of the zero-bias network to a `CForm` network in its
component. -/
theorem cform_of_comparator (net : ExactFiber 4 7 3) (hzb : net.val.HasZeroBiases)
    (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => net.val.toZ.s j = 0).card = 3 ∨
      (Finset.univ.filter fun j => net.val.toZ.s j = 0).card = 4)
    {n m c : Fin 3} {p q r s : Fin 4} (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c)
    (hTn : 0 < net.val.toZ.Tp n) (hdn : 0 < net.val.w₃ n) (hdm : net.val.w₃ m < 0)
    (hdc : 0 < net.val.w₃ c) (hTm : net.val.toZ.Tp m = 0) (hTc : net.val.toZ.Tp c = 0)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hid : ∀ x : Point 4, Maximum 4 x = net.val.w₃ n * net.val.toZ.Gp n x +
      net.val.w₃ m * relu (net.val.toZ.Gp m x) + net.val.w₃ c * relu (net.val.toZ.Gp c x))
    (hcomp : ∃ κ : ℝ, |κ| = 1 ∧ ∀ x : Point 4,
      net.val.w₃ c * net.val.toZ.Gp c x = κ * (max (x p) (x q) - max (x r) (x s))) :
    ∃ net' : ExactFiber 4 7 3, CForm net'.val ∧
      (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
        ConnectedComponents.mk (quotientMk net') := by
  obtain ⟨κ, hκ, hC⟩ := hcomp
  rcases troles_of_comparator net hnm hnc hmc hTn hdn hdm hdc hTm hTc hpq hpr hps hqr hqs hrs
      hid hκ hC with hR | hR
  · exact cform_of_troles net hzb hR (tcorr net hR hnp hz)
  · exact cform_of_troles net hzb hR (tcorr net hR hnp hz)

/-- **Lane B final theorem**: `z ∈ {3,4}` and a genuine two-gate `+∞` end give the component
of `ref73` or the component of a network in comparator form. -/
theorem cform34_twoGate (net : ExactFiber 4 7 3) (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3 ∨ (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 4) (h2 : ¬ OneGateEnd net) : (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) = ConnectedComponents.mk (quotientMk WipPlanar73.ref73) ∨ ∃ net' : ExactFiber 4 7 3, CForm net'.val ∧ (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) = ConnectedComponents.mk (quotientMk net') := by
  -- the bias path
  set net0 := zeroBiasFiber net
  have e0 : (ConnectedComponents.mk (quotientMk net) :
      ConnectedComponents (SymmetryQuotient 4 7 3)) = ConnectedComponents.mk (quotientMk net0) :=
    quotient_component_eq_of_joined ⟨biasPath net⟩
  rw [e0]
  have hz0 : (Finset.univ.filter fun j => (∑ i, net0.val.W₁ j i) = 0).card = 3 ∨
      (Finset.univ.filter fun j => (∑ i, net0.val.W₁ j i) = 0).card = 4 := hz
  have h20 : ¬ OneGateEnd net0 := h2
  have hzb : net0.val.HasZeroBiases := net.val.zeroBias_hasZeroBiases
  have hex : ∀ x, net0.val.eval x = Maximum 4 x := net0.property
  have href : WipPlanar73.ref73 = WipPlanar73.C73.padFiber 1 WipPlanar73.C73.sgn63 := rfl
  -- degenerate case: two nonnegatively proportional first-layer rows
  by_cases hdeg : ∃ j j' : Fin 7, Strong.FirstProportional net0.val j j'
  · left
    obtain ⟨j, j', hp⟩ := hdeg
    have hl : Strong.HasListedDegeneracy net0.val := Or.inr (Or.inl ⟨j, j', hp⟩)
    obtain ⟨net1, hj1, hrem⟩ := Strong.exists_joined_hasRemovableNeuron net0
      hl.hasMergeableOrRedundantNeuron
    rw [quotient_component_eq_of_joined hj1, href]
    exact WipPlanar73.C73.max4_7_3_removable_component net1 hrem
  right
  have hnp : WipNormal73z2.NoProp net0.val.toZ := by
    intro j j' hjj t ht hA
    apply hdeg
    refine ⟨j, j', hjj, t, ht, hA, ?_⟩
    rw [hzb.1]
    simp
  have hz' : ∀ x, net0.val.toZ.eval x = Maximum 4 x := net0.val.toZ_eval_of_max hex
  have hzs : (Finset.univ.filter fun j => net0.val.toZ.s j = 0).card = 3 ∨
      (Finset.univ.filter fun j => net0.val.toZ.s j = 0).card = 4 := hz0
  have hz4 : (Finset.univ.filter fun j => net0.val.toZ.s j = 0).card ≤ 4 := by
    rcases hzs with h | h
    · exact h.le.trans (by norm_num)
    · exact h.le
  -- the classification
  obtain ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hdm, hdc, hTm, hTc, hneg, hpos, hid,
    p, q, r, s, j0, k0, ca, cb, hpq, hpr, hps, hqr, hqs, hrs, hjk, hca, hcb, hj0, hk0, hcase⟩ :=
    twoGate_classify_full net0 hz0 h20
  have hR : Roles net0.val.toZ n m c := ⟨hnm, hnc, hmc, hTn, hTm, hTc, hdm, hdc⟩
  -- the `-∞` slopes from the roles lemma
  obtain ⟨n1, m1, k1, -, -, -, hTn1, hdn1, hβ1, hdm1, hTk1, hdk1, hβor⟩ :=
    WipNormal73z2.C73.max4_7_3_roles net0.val hex
  have em : m1 = m := neg_neuron_unique net0 hdm1 hdm
  have en : n1 = n := by
    rcases WipNormal73z2.C73.fin3_cases n m c n1 hnm hnc hmc with e | e | e
    · exact e
    · rw [e] at hdn1; exact absurd hdn1 (not_lt.2 hdm.le)
    · rw [e] at hTn1; rw [hTc] at hTn1; exact absurd hTn1 (lt_irrefl 0)
  have ek : k1 = c := by
    rcases WipNormal73z2.C73.fin3_cases n m c k1 hnm hnc hmc with e | e | e
    · rw [e] at hTk1; rw [hTk1] at hTn; exact absurd hTn (lt_irrefl 0)
    · rw [e] at hdk1; exact absurd hdk1 (not_lt.2 hdm.le)
    · exact e
  have hβm : 0 < net0.val.toZ.negIn.Tp m := by rw [← em]; exact hβ1
  have hβ : net0.val.toZ.negIn.Tp c = 0 ∨ net0.val.toZ.negIn.Tp n = 0 := by
    rw [← ek, ← en]; exact hβor
  -- the comparator
  have hcomp : ∃ κ : ℝ, |κ| = 1 ∧ ∀ x : Point 4,
      net0.val.w₃ c * net0.val.toZ.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) := by
    rcases hcase with hM | hE | hE | hE | hE
    · obtain ⟨κ, -, hfree, hcf, hcv, -, -, halt⟩ := hM
      rcases halt with ⟨hκ, -⟩ | ⟨hκ, κ', hκ', hmf, hmv⟩
      · exact ⟨κ, hκ, mainA_gamma net0.val.toZ hz' hR hdn hβm hβ hnp hpq hpr hps hqr hqs hrs hjk
          hca hcb hj0 hk0 hz4 hid hneg hpos hκ hfree hcf hcv⟩
      · exact (split_false net0.val.toZ hz' hR hdn hβm hβ hpq hpr hps hqr hqs hrs hid hκ hκ'
          hfree hcf hcv hmf hmv).elim
    · exact e1_comparator net0.val.toZ hz' hR hdn hβm hβ hnp hpq hpr hps hqr hqs hrs hjk hca hcb
        hj0 hk0 hid hneg hpos hE
    · exact e2a_comparator net0.val.toZ hz' hR hdn hβm hβ hnp hpq hpr hps hqr hqs hrs hjk hca hcb
        hj0 hk0 hid hneg hpos hE
    · exact e2b_comparator net0.val.toZ hz' hR hdn hβm hβ hnp hpq hpr hps hqr hqs hrs hjk hca hcb
        hj0 hk0 hid hneg hpos hE
    · exact e3_comparator net0.val.toZ hz' hR hdn hβm hβ hnp hpq hpr hps hqr hqs hrs hjk hca hcb
        hj0 hk0 hid hneg hpos hE
  exact cform_of_comparator net0 hzb hnp hzs hnm hnc hmc hTn hdn hdm hdc hTm hTc
    hpq hpr hps hqr hqs hrs hid hcomp

end MaxCaterpillar.Fiber.WipTwoGate73

#print axioms MaxCaterpillar.Fiber.WipTwoGate73.cform_of_comparator
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.cform34_twoGate
