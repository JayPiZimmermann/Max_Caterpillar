import research.sN.wip_counts.twogate73.C2ExcCases

/-! # twogate73 / Classify2: complete classification of genuine two-gate `+∞` ends

Step `b1_classify` (second attempt). Exact `(7,3)` network with `z ∈ {3,4}` zero-sum first rows
and `¬ OneGateEnd`; roles `n, m, c` and the far-field identity
`max = d_n Gp_n + d_m σ(Gp_m) + d_c σ(Gp_c)` (`twoGate_setup`); frame `j0 = ca (e_p - e_q)`,
`k0 = cb (e_r - e_s)` (ported matching roots); `A = max(x_p,x_q)`, `B = max(x_r,x_s)`.

`twoGate_classify_full`: the configuration is one of `MainCase`, `E1Case`, `E2aCase`,
`E2bCase`, `E3Case` (definitions and the list of far-field data in `C2Main.lean`). There is no
unclassified residual: `rows_cases` (`C2Rows2.lean`) shows that the zero-sum rows satisfy
`MainRows`, or `R0E3` (handled in the main case: the two crease identities kill both weights),
or one of the explicit row sets E1, E2a, E2b, E3, which occur only at `z = 4`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)

/-- **Complete classification of the far fields of a genuine two-gate `+∞` end**
(`z ∈ {3,4}`). -/
theorem twoGate_classify_full (net : ExactFiber 4 7 3)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3 ∨
      (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 4)
    (h2 : ¬ OneGateEnd net) :
    ∃ n m c : Fin 3, n ≠ m ∧ n ≠ c ∧ m ≠ c ∧
      0 < net.val.toZ.Tp n ∧ 0 < net.val.w₃ n ∧ net.val.w₃ m < 0 ∧ 0 < net.val.w₃ c ∧
      net.val.toZ.Tp m = 0 ∧ net.val.toZ.Tp c = 0 ∧
      (∃ x : Point 4, net.val.toZ.Gp m x < 0) ∧ (∃ x : Point 4, 0 < net.val.toZ.Gp m x) ∧
      (∀ x : Point 4, Maximum 4 x = net.val.w₃ n * net.val.toZ.Gp n x +
        net.val.w₃ m * relu (net.val.toZ.Gp m x) + net.val.w₃ c * relu (net.val.toZ.Gp c x)) ∧
      ∃ (p q r s : Fin 4) (j0 k0 : Fin 7) (ca cb : ℝ),
        p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧ j0 ≠ k0 ∧ 0 < ca ∧ 0 < cb ∧
        (∀ i, net.val.W₁ j0 i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0)) ∧
        (∀ i, net.val.W₁ k0 i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0)) ∧
        (MainCase net.val.toZ m c p q r s ∨ E1Case net.val.toZ m c p q r s ∨
          E2aCase net.val.toZ m c p q r s ∨ E2bCase net.val.toZ m c p q r s ∨
          E3Case net.val.toZ m c p q r s) := by
  have hnet := exactFiber_eval net
  have hzZ := net.val.toZ_eval_of_max hnet
  obtain ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, -, hdm, hTc, hdc, hTm, hneg, hpos, hid, hW, -⟩ :=
    twoGate_setup net h2
  have hz4 : (Finset.univ.filter fun j : Fin 7 => (∑ i, net.val.W₁ j i) = 0).card ≤ 4 := by
    rcases hz with h | h <;> rw [h] <;> norm_num
  obtain ⟨j0, k0, p, q, r, s, ca, cb, hjk, hpq, hrs, hpr, hps, hqr, hqs, hca, hcb, hj0, hk0⟩ :=
    R1R.max4_7_3_matching_roots_of_le_four net.val hnet hz4
  refine ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hdm, hdc, hTm, hTc, hneg, hpos, hid,
    p, q, r, s, j0, k0, ca, cb, hpq, hpr, hps, hqr, hqs, hrs, hjk, hca, hcb, hj0, hk0, ?_⟩
  have hcov := WipNormal73z2.R1S73.cover4 p q r s hpq hpr hps hqr hqs hrs
  have hR : Roles net.val.toZ n m c := ⟨hnm, hnc, hmc, hTn, hTm, hTc, hdm, hdc⟩
  have hz4' : (Finset.univ.filter fun j => net.val.toZ.s j = 0).card ≤ 4 := hz4
  have hj0' : ∀ i, net.val.toZ.A j0 i =
      ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0) := hj0
  have hk0' : ∀ i, net.val.toZ.A k0 i =
      cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0) := hk0
  have hvc : HVcl net.val.toZ p q r s c := by
    intro c' d' a' b' hct hf x hx hxc hxd
    obtain ⟨hab, hac, had, hbc, hbd, hcd, -⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
    exact hW a' b' c' d' hab hac had hbc hbd hcd hf x hx hxc hxd
  rcases rows_cases net.val.toZ hpq hpr hps hqr hqs hrs hjk hj0' hk0' hz4' with
    hM | hR0 | ⟨i, j, i', j', ja, jb, hE⟩ | ⟨i, j, i', j', ja, jb, θ, hE⟩ |
      ⟨i, j, i', j', ja, jb, θ, hE⟩ | ⟨i, j, i', j', ja, jb, ρ, hE⟩
  · exact Or.inl (main_case _ hzZ hR hpq hpr hps hqr hqs hrs hjk hca hcb hj0' hk0' hz4' hvc
      (Or.inl hM))
  · exact Or.inl (main_case _ hzZ hR hpq hpr hps hqr hqs hrs hjk hca hcb hj0' hk0' hz4' hvc
      (Or.inr hR0))
  · exact Or.inr (Or.inl ⟨i, j, i', j', ja, jb, hE,
      card_four_of_exc _ hjk hj0' hk0' hz4' hE.2.1,
      exc_E1 _ hzZ hR hpq hpr hps hqr hqs hrs hE hvc⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, j, i', j', ja, jb, θ, hE,
      card_four_of_exc _ hjk hj0' hk0' hz4' hE.2.1,
      exc_E2a _ hzZ hR hpq hpr hps hqr hqs hrs hE hvc⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, i', j', ja, jb, θ, hE,
      card_four_of_exc _ hjk hj0' hk0' hz4' hE.2.1,
      exc_E2b _ hzZ hR hpq hpr hps hqr hqs hrs hE hvc⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, i', j', ja, jb, ρ, hE,
      card_four_of_exc _ hjk hj0' hk0' hz4' hE.2.1,
      exc_E3 _ hzZ hR hpq hpr hps hqr hqs hrs hE hvc⟩)))

end MaxCaterpillar.Fiber.WipTwoGate73
