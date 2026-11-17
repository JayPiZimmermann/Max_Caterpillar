import research.sN.wip_counts.twogate73.TVisible
import research.sN.wip_counts.twogate73.TFacet
import research.sN.wip_counts.twogate73.Z3Port

/-! # twogate73 / Z3Unpaired: `z = 3` without two opposite pairs of equal classes is impossible

Step `b2l_z3_unpaired` of lane B.

`z3_unpaired_false`: a role package `TRoles net n m c p q r s` with `NoProp`, three zero-sum rows
and `¬ TwoPairs net` is inconsistent.

Route.
* `z3_corrT` (Z3Port.lean, lane A's `z = 3` chain ported to `TRoles`): `Ω_c` vanishes on the class
  of every nonzero-sum row (`CorrZero73 net c`).
* `not_pairZ_z3` and `troles_linear_part`: two positive-sum rows `j1 ≠ j2` with
  `W_{c j1} s_{j1} + W_{c j2} s_{j2} = 0` and `d_c W_{c j1} s_{j1} (δ_p + δ_q) = 1`,
  `δ = fhat j2 - fhat j1`. Hence `W_{c j1} ≠ 0 ≠ W_{c j2}` and `fhat j1 ≠ fhat j2`.
* At `z = 3` the positive-sum rows are exactly `j1, j2` (`z3_crossing`). So
  `Ω_c(fhat j1) = W_{c j1}|s_{j1}| + Σ_{s_k < 0, fhat k = fhat j1} W_{ck}|s_k|`, and
  `Ω_c(fhat j1) = 0` forces a negative-sum row `k1` of class `fhat j1` (`neg_partner`); likewise a
  negative-sum row `k2` of class `fhat j2`. Since `fhat j1 ≠ fhat j2`, `k1 ≠ k2`: `TwoPairs net`.

The step text's route through `t_nolink`, `t_facet_kill` and the `-∞` end is not needed beyond
what lane A's chain already contains (its root case uses the `-∞` test `gm_test`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber

/-- **A cancelling negative-sum partner.** If the positive-sum rows are `j1, j2` with distinct
classes, `W_{c j1} ≠ 0` and `Ω_c(fhat j1) = 0`, then some negative-sum row has the class of `j1`. -/
theorem neg_partner (net : ExactFiber 4 7 3) {c : Fin 3} {j1 j2 : Fin 7}
    (hpos : ∀ j, 0 < net.val.toZ.s j → j = j1 ∨ j = j2) (hs1 : 0 < net.val.toZ.s j1)
    (hne : WipNormal73z2.fhat net.val.toZ j2 ≠ WipNormal73z2.fhat net.val.toZ j1)
    (hw : net.val.toZ.W c j1 ≠ 0)
    (hΩ : WipRelay73.Omega net.val.toZ c (WipNormal73z2.fhat net.val.toZ j1) = 0) :
    ∃ k, net.val.toZ.s k < 0 ∧ WipNormal73z2.fhat net.val.toZ k = WipNormal73z2.fhat net.val.toZ j1 := by
  by_contra hno
  push_neg at hno
  apply hw
  unfold WipRelay73.Omega at hΩ
  rw [Finset.sum_eq_single j1] at hΩ
  · rw [if_pos ⟨hs1.ne', rfl⟩, abs_of_pos hs1] at hΩ
    exact (mul_eq_zero.1 hΩ).resolve_right hs1.ne'
  · intro j _ hj
    rw [if_neg, mul_zero]
    rintro ⟨hsj, he⟩
    rcases lt_or_gt_of_ne hsj with hn | hp
    · exact hno j hn he
    · rcases hpos j hp with e | e
      · exact hj e
      · rw [e] at he
        exact hne he
  · intro h
    exact absurd (Finset.mem_univ j1) h

/-- **Step `b2l_z3_unpaired`.** Three zero-sum rows without two opposite pairs of equal classes:
impossible. -/
theorem z3_unpaired_false (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ) (hz : (Finset.univ.filter fun j => net.val.toZ.s j = 0).card = 3) (h2 : ¬ TwoPairs net) : False := by
  have hcz : WipRelay73.CorrZero73 net c := z3_corrT net hR hnp hz
  obtain ⟨j1, j2, hj12, hs1, hs2, hsum, hone⟩ :=
    troles_linear_part net hR hnp (Or.inl hz) (not_pairZ_z3 hR hz)
  obtain ⟨P1, P2, N1, N2, -, -, -, -, sN1, sN2, hcov, -⟩ := WipRelay73.z3_crossing net hz
  -- the positive-sum rows are `P1, P2`, hence `j1, j2`
  have hPP : ∀ j, 0 < net.val.toZ.s j → j = P1 ∨ j = P2 := by
    intro j hj
    rcases hcov j hj.ne' with e | e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · rw [e] at hj
      linarith
    · rw [e] at hj
      linarith
  have hpos : ∀ j, 0 < net.val.toZ.s j → j = j1 ∨ j = j2 := by
    intro j hj
    rcases hPP j hj with e | e <;> rcases hPP j1 hs1 with e1 | e1 <;>
      rcases hPP j2 hs2 with e2 | e2
    · exact absurd (e1.trans e2.symm) hj12
    · exact Or.inl (e.trans e1.symm)
    · exact Or.inr (e.trans e2.symm)
    · exact absurd (e1.trans e2.symm) hj12
    · exact absurd (e1.trans e2.symm) hj12
    · exact Or.inr (e.trans e2.symm)
    · exact Or.inl (e.trans e1.symm)
    · exact absurd (e1.trans e2.symm) hj12
  have hpos' : ∀ j, 0 < net.val.toZ.s j → j = j2 ∨ j = j1 := fun j hj => (hpos j hj).symm
  -- `W_{c j1} ≠ 0`, `W_{c j2} ≠ 0`, distinct classes
  have hw1 : net.val.toZ.W c j1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero, zero_mul] at hone
    exact zero_ne_one hone
  have hw2 : net.val.toZ.W c j2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at hsum
    exact hw1 ((mul_eq_zero.1 hsum).resolve_right hs1.ne')
  have hne : WipNormal73z2.fhat net.val.toZ j2 ≠ WipNormal73z2.fhat net.val.toZ j1 := by
    intro e
    rw [e, sub_self, sub_self, add_zero, mul_zero] at hone
    exact zero_ne_one hone
  -- cancelling partners
  obtain ⟨k1, hk1, hf1⟩ := neg_partner net hpos hs1 hne hw1 (hcz j1 hs1.ne')
  obtain ⟨k2, hk2, hf2⟩ := neg_partner net hpos' hs2 (Ne.symm hne) hw2 (hcz j2 hs2.ne')
  have hk12 : k1 ≠ k2 := by
    intro e
    rw [e] at hf1
    exact hne (hf2.symm.trans hf1)
  exact h2 ⟨j1, j2, k1, k2, hj12, hk12, hs1, hs2, hk1, hk2, hf1, hf2⟩

end MaxCaterpillar.Fiber.WipTwoGate73

#print axioms MaxCaterpillar.Fiber.WipTwoGate73.neg_partner
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.z3_unpaired_false
