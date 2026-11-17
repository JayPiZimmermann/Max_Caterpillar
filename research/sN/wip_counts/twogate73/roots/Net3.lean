import research.sN.wip_counts.twogate73.roots.Count3
import research.sN.wip_counts.normal73z2.arch.Strata

/-! # Network form: matching roots for second width three

* `unique_k0_h3` : an exact bias-free network with three second-hidden-layer neurons and fewer
  than six translation-invariant rows has exactly one candidate positive stationary neuron
  (the comparison neuron `k` of `C73.three_roles`).
* `max4_h3_matching_roots_of_three` : for every exact `Network 4 h₁ 3` with exactly three rows
  of zero coordinate sum, two of these rows are positive multiples of `e_p - e_q`, `e_r - e_s`
  for a perfect matching `{p,q},{r,s}`.
* `max4_7_3_matching_roots_of_le_three` : the same for every exact `Network 4 7 3` with at
  most three invariant rows (strata `z = 2` via `C74.max4_seven_two_invariant_frame`, `z = 3`
  via the previous theorem).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73.R1R

open BigOperators
open MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipNormal73z2.C73

variable {h₁ : ℕ}

/-- The comparison neuron is the only possible positive stationary neuron. -/
theorem unique_k0_h3 (net : ZNet 4 h₁ 3) (h : ∀ x, net.eval x = Maximum 4 x)
    (hz : (Finset.univ.filter fun j => net.s j = 0).card < 6) :
    ∃ k0 : Fin 3, ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0 := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hcov, hfree⟩ :=
    exists_free_pair_of_card_lt_six net hz
  obtain ⟨n, m, k, hnm, hnk, hmk, hTn, -, -, hdm, -, -, -⟩ :=
    three_roles net h a b c d hab hac had hbc hbd hcd hcov hfree
  refine ⟨k, fun k' hT hd => ?_⟩
  rcases fin3_cases n m k k' hnm hnk hmk with e | e | e
  · rw [e] at hT
    linarith
  · rw [e] at hd
    linarith
  · exact e

/-- **Second width three, three invariant rows: two root rows on a perfect matching.** -/
theorem max4_h3_matching_roots_of_three (net : Network 4 h₁ 3)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hz3 : (Finset.univ.filter fun j : Fin h₁ => (∑ i, net.W₁ j i) = 0).card = 3) :
    ∃ j k : Fin h₁, ∃ p q r s : Fin 4, ∃ ca cb : ℝ,
      j ≠ k ∧ p ≠ q ∧ r ≠ s ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ 0 < ca ∧ 0 < cb ∧
      (∀ i, net.W₁ j i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0)) ∧
      (∀ i, net.W₁ k i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0)) := by
  have hz := net.toZ_eval_of_max hnet
  have hz3' : (Finset.univ.filter fun j => net.toZ.s j = 0).card = 3 := hz3
  obtain ⟨k0, hk0⟩ := unique_k0_h3 net.toZ hz (by rw [hz3']; norm_num)
  obtain ⟨j, k, p, q, r, s, ca, cb, hjk, h1, h2, h3, h4, h5, h6, hca, hcb, -, -, hj, hk⟩ :=
    matching_root_rows_of_three net.toZ hz k0 hk0 hz3'
  exact ⟨j, k, p, q, r, s, ca, cb, hjk, h1, h2, h3, h4, h5, h6, hca, hcb, hj, hk⟩

/-- **(7,3), at most three invariant rows: two root rows on a perfect matching.** -/
theorem max4_7_3_matching_roots_of_le_three (net : Network 4 7 3)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hz : (Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) = 0).card ≤ 3) :
    ∃ j k : Fin 7, ∃ p q r s : Fin 4, ∃ ca cb : ℝ,
      j ≠ k ∧ p ≠ q ∧ r ≠ s ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ 0 < ca ∧ 0 < cb ∧
      (∀ i, net.W₁ j i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0)) ∧
      (∀ i, net.W₁ k i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0)) := by
  have h2 := WipNormal73z2.C74.max4_two_le_card_invariant net hnet
  rcases Nat.lt_or_ge (Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) = 0).card 3
    with hlt | hge
  · have he : (Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) = 0).card = 2 :=
      le_antisymm (Nat.lt_succ_iff.1 hlt) h2
    obtain ⟨j, k, p, q, r, s, ca, cb, hjk, -, h1, h2', h3, h4, h5, h6, hca, hcb, hj, hk, -⟩ :=
      WipNormal73z2.C74.max4_seven_two_invariant_frame net hnet he
    exact ⟨j, k, p, q, r, s, ca, cb, hjk, h1, h2', h3, h4, h5, h6, hca, hcb, hj, hk⟩
  · exact max4_h3_matching_roots_of_three net hnet (le_antisymm hz hge)

end MaxCaterpillar.Fiber.WipTwoGate73.R1R
