import research.sN.wip_counts.relay73.Z3RootII

/-! # relay73 / Z3Root: `z = 3` with one root, the opposite-plane residual (step `a6e`)

Fix a role tuple `Roles73 net n m c p q r s` of an exact `(7,3)` network with `z = 3` zero-sum
rows, `NoProp`, and the root cross pair `(p, r)`. The step theorem `z3_root` drops the third
clause `u_q ≥ 0 ∨ u_s ≥ 0` of the survivor hypothesis of `z3_rootII`: it assumes only that every
class `u` with `Ω_c(u) ≠ 0` has `u_p ≥ 0` and `u_r ≥ 0` (the output of `z3_root_reduce`).

The frame-sign cases `(a, b) = (q, s)` and `(p, r)` of `z3_rootII` use only these two clauses;
they are restated here with the weaker hypothesis (`partner_qs_w`, `caseIV_qs_w`, `caseII_qs_w`,
`nosurv_pr_w`; same proofs). The cases `(q, r)` and `(p, s)` used the third clause for the fiber
partner `N` of a surviving positive-sum class. Without it:

* `(q, r)` (`nosurv_qr_w`): the positive-sum classes satisfy `u_p = u_s = 0`. A surviving one,
  `u_P`, has `u_P q < 0`; its partner over `(q, r)` (free pair `(p, s)`) is
  `u_N = u_P + λ (e_p - e_s)` with `λ > 0`, negative at `s`. The fiber of `u_N` over `(s, p)`
  (free pair `(q, r)`) contains no positive-sum class (their `p`-coordinate is `0 ≠ λ`), so the
  other negative-sum class has `p`-coordinate `λ` too (`partnerN1`). Then the negative class
  segment lies in `u_p = λ` and the positive one in `u_p = 0`, contradicting `z3_crossing`
  (`cross_coord`).
* `(p, s)` (`nosurv_ps_w`): symmetric, with `u_q = u_r = 0`, the partner
  `u_N = u_P + λ (e_r - e_q)` over `(s, p)`, and the second fiber over `(q, r)` (free pair
  `(p, s)`), giving the planes `u_r = λ` and `u_r = 0`.

Consequences: `z3_root_full` (one root, no survivor hypothesis: `z3_root` with
`z3_root_reduce`) and `z3_corr` (every role tuple with `NoProp` at `z = 3` has `CorrZero73`:
`z3_noroot` when all four cross pairs are free, otherwise the root is moved to `(p, r)` by
`roles73_swap`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipRelay73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2 MaxCaterpillar.Fiber.WipNormal73z2.R1S73

/-! ## Two general tools -/

open Classical in
/-- **Second fiber partner.** If the fiber of the class of the negative-sum row `N1` at
`(c', d')` has vanishing weight, `Ω_k(u_N1) ≠ 0`, and neither positive-sum class lies in the
fiber, then the class of `N2` lies in it. -/
lemma partnerN1 {nt : ZNet 4 7 3} {P1 P2 N1 N2 : Fin 7} (R : Rows4 nt P1 P2 N1 N2)
    (hUN : fhat nt N1 ≠ fhat nt N2) {k : Fin 3} {c' d' : Fin 4}
    (hv : ∑ j in Finset.univ.filter (InFib nt (fhat nt N1) c' d'), nt.W k j * |nt.s j| = 0)
    (hΩ : Omega nt k (fhat nt N1) ≠ 0)
    (h1 : ¬ (fhat nt P1 c' = fhat nt N1 c' ∧ fhat nt P1 d' = fhat nt N1 d'))
    (h2 : ¬ (fhat nt P2 c' = fhat nt N1 c' ∧ fhat nt P2 d' = fhat nt N1 d')) :
    fhat nt N2 c' = fhat nt N1 c' ∧ fhat nt N2 d' = fhat nt N1 d' := by
  rw [Finset.sum_filter, R.sum _ fun j hj => if_neg fun h => h.1 hj] at hv
  have i1 : ¬ InFib nt (fhat nt N1) c' d' P1 := fun h => h1 ⟨h.2.1, h.2.2⟩
  have i2 : ¬ InFib nt (fhat nt N1) c' d' P2 := fun h => h2 ⟨h.2.1, h.2.2⟩
  have i3 : InFib nt (fhat nt N1) c' d' N1 := ⟨R.sN1.ne, rfl, rfl⟩
  have u1 : fhat nt P1 ≠ fhat nt N1 := fun e => h1 ⟨by rw [e], by rw [e]⟩
  have u2 : fhat nt P2 ≠ fhat nt N1 := fun e => h2 ⟨by rw [e], by rw [e]⟩
  rw [if_neg i1, if_neg i2, if_pos i3] at hv
  rw [R.omega, if_neg u1, if_neg u2, if_pos rfl, if_neg (Ne.symm hUN)] at hΩ
  by_contra hno
  have i4 : ¬ InFib nt (fhat nt N1) c' d' N2 := fun h => hno ⟨h.2.1, h.2.2⟩
  rw [if_neg i4] at hv
  exact hΩ (by linarith)

/-- **Separated planes.** If both positive-sum classes vanish at `i` and both negative-sum
classes have the same `i`-coordinate, the crossing of the class segments forces that coordinate
to vanish. -/
lemma cross_coord {nt : ZNet 4 7 3} {P1 P2 N1 N2 : Fin 7} {i : Fin 4}
    (hX : ∃ X, X ∈ segment ℝ (fhat nt P1) (fhat nt P2) ∧
      X ∈ segment ℝ (fhat nt N1) (fhat nt N2))
    (h1 : fhat nt P1 i = 0) (h2 : fhat nt P2 i = 0) (h3 : fhat nt N1 i = fhat nt N2 i) :
    fhat nt N1 i = 0 := by
  obtain ⟨X, ⟨a1, b1, -, -, -, hX1⟩, ⟨a2, b2, -, -, hab2, hX2⟩⟩ := hX
  have x1 : X i = a1 * fhat nt P1 i + b1 * fhat nt P2 i := by
    rw [← hX1]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have x2 : X i = a2 * fhat nt N1 i + b2 * fhat nt N2 i := by
    rw [← hX2]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h1, h2] at x1
  rw [← h3] at x2
  have e : X i = (a2 + b2) * fhat nt N1 i := by rw [x2]; ring
  rw [hab2, one_mul] at e
  linarith

/-! ## Frame signs `(+, -)` and `(-, +)`: the opposite planes -/

/-- **Frame signs `(+, -)`** (`(a, b) = (q, r)`), weak survivor hypothesis: a positive-sum class
on the line through `-e_q`, `-e_r` does not survive. -/
theorem nosurv_qr_w (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3)
    (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s)
    (hsurv : ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 →
      0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r)
    {P1 P2 N1 N2 : Fin 7} (R : Rows4 net.val.toZ P1 P2 N1 N2)
    (hX : ∃ X, X ∈ segment ℝ (fhat net.val.toZ P1) (fhat net.val.toZ P2) ∧
      X ∈ segment ℝ (fhat net.val.toZ N1) (fhat net.val.toZ N2))
    (hl1 : fhat net.val.toZ P1 p = 0 ∧ fhat net.val.toZ P1 s = 0)
    (hl2 : fhat net.val.toZ P2 p = 0 ∧ fhat net.val.toZ P2 s = 0) :
    Omega net.val.toZ c (fhat net.val.toZ P1) = 0 := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  obtain ⟨fps, fqr, -⟩ := roots_z3 hR hnp hz hroot
  set nt := net.val.toZ
  have hU := fhat_ne_P nt hnp R.p12 R.sP1 R.sP2
  have hUN := fhat_ne_N nt hnp R.n12 R.sN1 R.sN2
  by_contra hΩ
  obtain ⟨-, hr1⟩ := hsurv P1 R.sP1.ne' hΩ
  have s1 := fsum4 nt R.sP1.ne' hpq hpr hps hqr hqs hrs
  have hq1 : fhat nt P1 q < 0 := by linarith [hl1.1, hl1.2]
  -- first fiber: over `(q, r)`, free pair `(p, s)`
  have hv := visible73 hR hnp (Or.inl rfl) (Or.inr rfl) hps hpq hpr hqs.symm hrs.symm hqr fps
    (fhat nt P1) hq1
  have hout : ¬ (fhat nt P2 q = fhat nt P1 q ∧ fhat nt P2 r = fhat nt P1 r) := by
    rintro ⟨e1, e2⟩
    exact hU (pt_ext4 hpq hpr hps hqr hqs hrs (by rw [hl1.1, hl2.1]) e1.symm e2.symm
      (by rw [hl1.2, hl2.2]))
  obtain ⟨N, hN, hc, hd, hne, hΩN, -⟩ := partner73 R hUN hv hΩ hout
  have hsN := rows4_sN R hN
  obtain ⟨hNp, -⟩ := hsurv N hsN hΩN
  have sN := fsum4 nt hsN hpq hpr hps hqr hqs hrs
  have hNs : fhat nt N s = -fhat nt N p := by linarith [hl1.1, hl1.2]
  have hlam : 0 < fhat nt N p := by
    refine lt_of_le_of_ne hNp (Ne.symm fun h0 => hne ?_)
    exact pt_ext4 hpq hpr hps hqr hqs hrs (by rw [h0, hl1.1]) hc hd
      (by rw [hNs, h0, hl1.2, neg_zero])
  have hNs' : fhat nt N s < 0 := by linarith
  -- second fiber: over `(s, p)`, free pair `(q, r)`
  have hv2 := visible73 hR hnp (Or.inr rfl) (Or.inl rfl) hqr hqs hpq.symm hrs hpr.symm hps.symm
    (freePair_swap34.1 fqr) (fhat nt N) hNs'
  have o1 : ¬ (fhat nt P1 s = fhat nt N s ∧ fhat nt P1 p = fhat nt N p) := fun h => by
    have := h.2; rw [hl1.1] at this; linarith
  have o2 : ¬ (fhat nt P2 s = fhat nt N s ∧ fhat nt P2 p = fhat nt N p) := fun h => by
    have := h.2; rw [hl2.1] at this; linarith
  rcases hN with e | e
  · rw [e] at hv2 hΩN o1 o2 hlam
    obtain ⟨-, k2⟩ := partnerN1 R hUN hv2 hΩN o1 o2
    have := cross_coord hX hl1.1 hl2.1 k2.symm
    linarith
  · rw [e] at hv2 hΩN o1 o2 hlam
    obtain ⟨-, k2⟩ := partnerN1 R.swapN (Ne.symm hUN) hv2 hΩN o1 o2
    have := cross_coord hX hl1.1 hl2.1 k2
    linarith

/-- **Frame signs `(-, +)`** (`(a, b) = (p, s)`), weak survivor hypothesis: a positive-sum class
on the line through `-e_p`, `-e_s` does not survive. -/
theorem nosurv_ps_w (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3)
    (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s)
    (hsurv : ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 →
      0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r)
    {P1 P2 N1 N2 : Fin 7} (R : Rows4 net.val.toZ P1 P2 N1 N2)
    (hX : ∃ X, X ∈ segment ℝ (fhat net.val.toZ P1) (fhat net.val.toZ P2) ∧
      X ∈ segment ℝ (fhat net.val.toZ N1) (fhat net.val.toZ N2))
    (hl1 : fhat net.val.toZ P1 q = 0 ∧ fhat net.val.toZ P1 r = 0)
    (hl2 : fhat net.val.toZ P2 q = 0 ∧ fhat net.val.toZ P2 r = 0) :
    Omega net.val.toZ c (fhat net.val.toZ P1) = 0 := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  obtain ⟨fps, fqr, -⟩ := roots_z3 hR hnp hz hroot
  set nt := net.val.toZ
  have hU := fhat_ne_P nt hnp R.p12 R.sP1 R.sP2
  have hUN := fhat_ne_N nt hnp R.n12 R.sN1 R.sN2
  by_contra hΩ
  obtain ⟨hp1, -⟩ := hsurv P1 R.sP1.ne' hΩ
  have s1 := fsum4 nt R.sP1.ne' hpq hpr hps hqr hqs hrs
  have hs1 : fhat nt P1 s < 0 := by linarith [hl1.1, hl1.2]
  -- first fiber: over `(s, p)`, free pair `(q, r)`
  have hv := visible73 hR hnp (Or.inr rfl) (Or.inl rfl) hqr hqs hpq.symm hrs hpr.symm hps.symm
    (freePair_swap34.1 fqr) (fhat nt P1) hs1
  have hout : ¬ (fhat nt P2 s = fhat nt P1 s ∧ fhat nt P2 p = fhat nt P1 p) := by
    rintro ⟨e1, e2⟩
    exact hU (pt_ext4 hpq hpr hps hqr hqs hrs e2.symm (by rw [hl1.1, hl2.1])
      (by rw [hl1.2, hl2.2]) e1.symm)
  obtain ⟨N, hN, hc, hd, hne, hΩN, -⟩ := partner73 R hUN hv hΩ hout
  have hsN := rows4_sN R hN
  obtain ⟨-, hNr⟩ := hsurv N hsN hΩN
  have sN := fsum4 nt hsN hpq hpr hps hqr hqs hrs
  have hNq : fhat nt N q = -fhat nt N r := by linarith [hl1.1, hl1.2]
  have hlam : 0 < fhat nt N r := by
    refine lt_of_le_of_ne hNr (Ne.symm fun h0 => hne ?_)
    exact pt_ext4 hpq hpr hps hqr hqs hrs hd (by rw [hNq, h0, hl1.1, neg_zero])
      (by rw [h0, hl1.2]) hc
  have hNq' : fhat nt N q < 0 := by linarith
  -- second fiber: over `(q, r)`, free pair `(p, s)`
  have hv2 := visible73 hR hnp (Or.inl rfl) (Or.inr rfl) hps hpq hpr hqs.symm hrs.symm hqr fps
    (fhat nt N) hNq'
  have o1 : ¬ (fhat nt P1 q = fhat nt N q ∧ fhat nt P1 r = fhat nt N r) := fun h => by
    have := h.2; rw [hl1.2] at this; linarith
  have o2 : ¬ (fhat nt P2 q = fhat nt N q ∧ fhat nt P2 r = fhat nt N r) := fun h => by
    have := h.2; rw [hl2.2] at this; linarith
  rcases hN with e | e
  · rw [e] at hv2 hΩN o1 o2 hlam
    obtain ⟨-, k2⟩ := partnerN1 R hUN hv2 hΩN o1 o2
    have := cross_coord hX hl1.2 hl2.2 k2.symm
    linarith
  · rw [e] at hv2 hΩN o1 o2 hlam
    obtain ⟨-, k2⟩ := partnerN1 R.swapN (Ne.symm hUN) hv2 hΩN o1 o2
    have := cross_coord hX hl1.2 hl2.2 k2
    linarith

/-! ## Frame signs `(-, -)` and `(+, +)` with the weak survivor hypothesis -/

/-- **Frame signs `(-, -)`** (`(a, b) = (p, r)`), weak survivor hypothesis. -/
theorem nosurv_pr_w (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s)
    (hsurv : ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 →
      0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r)
    {P : Fin 7} (hsP : net.val.toZ.s P ≠ 0)
    (hl : fhat net.val.toZ P q = 0 ∧ fhat net.val.toZ P s = 0) :
    Omega net.val.toZ c (fhat net.val.toZ P) = 0 := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  by_contra hΩ
  obtain ⟨hp1, hr1⟩ := hsurv P hsP hΩ
  have s1 := fsum4 net.val.toZ hsP hpq hpr hps hqr hqs hrs
  linarith [hl.1, hl.2]

open Classical in
/-- `partner_qs` of `Z3RootII` with the weak survivor hypothesis (same proof). -/
theorem partner_qs_w (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3)
    (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s)
    (hsurv : ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 →
      0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r)
    {P1 P2 N1 N2 : Fin 7} (R : Rows4 net.val.toZ P1 P2 N1 N2)
    (hl1 : fhat net.val.toZ P1 p = 0 ∧ fhat net.val.toZ P1 r = 0)
    (hl2 : fhat net.val.toZ P2 p = 0 ∧ fhat net.val.toZ P2 r = 0)
    (hΩ : Omega net.val.toZ c (fhat net.val.toZ P1) ≠ 0) :
    ∃ N, (N = N1 ∨ N = N2) ∧ 0 ≤ fhat net.val.toZ N p ∧ 0 ≤ fhat net.val.toZ N r ∧
      0 < fhat net.val.toZ N p + fhat net.val.toZ N r ∧
      ((fhat net.val.toZ N r = 0 ∧ fhat net.val.toZ N q = fhat net.val.toZ P1 q ∧
          fhat net.val.toZ N s = fhat net.val.toZ P1 s - fhat net.val.toZ N p) ∨
        (fhat net.val.toZ N p = 0 ∧ fhat net.val.toZ N s = fhat net.val.toZ P1 s ∧
          fhat net.val.toZ N q = fhat net.val.toZ P1 q - fhat net.val.toZ N r)) ∧
      (∀ N', (N' = N1 ∨ N' = N2) → N' ≠ N → fhat net.val.toZ N' = fhat net.val.toZ P2 →
        net.val.toZ.W c P1 * |net.val.toZ.s P1| + net.val.toZ.W c N * |net.val.toZ.s N| = 0) := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  obtain ⟨fps, fqr, -⟩ := roots_z3 hR hnp hz hroot
  set nt := net.val.toZ
  have hU := fhat_ne_P nt hnp R.p12 R.sP1 R.sP2
  have hUN := fhat_ne_N nt hnp R.n12 R.sN1 R.sN2
  have s1 := fsum4 nt R.sP1.ne' hpq hpr hps hqr hqs hrs
  have s2 := fsum4 nt R.sP2.ne' hpq hpr hps hqr hqs hrs
  by_cases hq1 : fhat nt P1 q < 0
  · have hv := visible73 hR hnp (Or.inl rfl) (Or.inr rfl) hps hpq hpr hqs.symm hrs.symm hqr fps
      (fhat nt P1) hq1
    have hout : ¬ (fhat nt P2 q = fhat nt P1 q ∧ fhat nt P2 r = fhat nt P1 r) := by
      rintro ⟨e1, e2⟩
      exact hU (pt_ext4 hpq hpr hps hqr hqs hrs (by rw [hl1.1, hl2.1]) e1.symm e2.symm
        (by linarith [hl1.1, hl1.2, hl2.1, hl2.2]))
    obtain ⟨N, hN, hc, hd, hne, hΩN, hfib⟩ := partner73 R hUN hv hΩ hout
    have hsN := rows4_sN R hN
    obtain ⟨hNp, hNr⟩ := hsurv N hsN hΩN
    have sN := fsum4 nt hsN hpq hpr hps hqr hqs hrs
    have hr0 : fhat nt N r = 0 := by rw [hd, hl1.2]
    have hp0 : fhat nt N p ≠ 0 := by
      intro h0
      exact hne (pt_ext4 hpq hpr hps hqr hqs hrs (by rw [h0, hl1.1]) hc hd
        (by linarith [hl1.1, hl1.2]))
    refine ⟨N, hN, hNp, hNr, ?_, Or.inl ⟨hr0, hc, by linarith [hl1.1, hl1.2]⟩, hfib⟩
    rw [hr0, add_zero]
    exact lt_of_le_of_ne hNp (Ne.symm hp0)
  · have hs1 : fhat nt P1 s < 0 := by
      have := not_lt.1 hq1
      linarith [hl1.1, hl1.2]
    have hv := visible73 hR hnp (Or.inr rfl) (Or.inl rfl) hqr hqs hpq.symm hrs hpr.symm hps.symm
      (freePair_swap34.1 fqr) (fhat nt P1) hs1
    have hout : ¬ (fhat nt P2 s = fhat nt P1 s ∧ fhat nt P2 p = fhat nt P1 p) := by
      rintro ⟨e1, e2⟩
      exact hU (pt_ext4 hpq hpr hps hqr hqs hrs e2.symm (by linarith [hl1.1, hl1.2, hl2.1, hl2.2])
        (by rw [hl1.2, hl2.2]) e1.symm)
    obtain ⟨N, hN, hc, hd, hne, hΩN, hfib⟩ := partner73 R hUN hv hΩ hout
    have hsN := rows4_sN R hN
    obtain ⟨hNp, hNr⟩ := hsurv N hsN hΩN
    have sN := fsum4 nt hsN hpq hpr hps hqr hqs hrs
    have hp0 : fhat nt N p = 0 := by rw [hd, hl1.1]
    have hr0 : fhat nt N r ≠ 0 := by
      intro h0
      exact hne (pt_ext4 hpq hpr hps hqr hqs hrs hd (by linarith [hl1.1, hl1.2])
        (by rw [h0, hl1.2]) hc)
    refine ⟨N, hN, hNp, hNr, ?_, Or.inr ⟨hp0, hc, by linarith [hl1.1, hl1.2]⟩, hfib⟩
    rw [hp0, zero_add]
    exact lt_of_le_of_ne hNr (Ne.symm hr0)

/-- `caseIV_qs` of `Z3RootII` with the weak survivor hypothesis (same proof). -/
theorem caseIV_qs_w (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3)
    (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s)
    (hsurv : ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 →
      0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r)
    {P1 P2 N1 N2 : Fin 7} (R : Rows4 net.val.toZ P1 P2 N1 N2)
    (hl1 : fhat net.val.toZ P1 p = 0 ∧ fhat net.val.toZ P1 r = 0)
    (hl2 : fhat net.val.toZ P2 p = 0 ∧ fhat net.val.toZ P2 r = 0)
    (hX : ∃ X, X ∈ segment ℝ (fhat net.val.toZ P1) (fhat net.val.toZ P2) ∧
      X ∈ segment ℝ (fhat net.val.toZ N1) (fhat net.val.toZ N2))
    (h1 : Omega net.val.toZ c (fhat net.val.toZ P1) ≠ 0)
    (h2 : Omega net.val.toZ c (fhat net.val.toZ P2) ≠ 0) : False := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  set nt := net.val.toZ
  have hU := fhat_ne_P nt hnp R.p12 R.sP1 R.sP2
  obtain ⟨N, hN, hNp, hNr, hNpos, hsh, -⟩ :=
    partner_qs_w net hR hnp hz hroot hsurv R hl1 hl2 h1
  obtain ⟨N', hN', hN'p, hN'r, hN'pos, hsh', -⟩ :=
    partner_qs_w net hR hnp hz hroot hsurv R.swapP hl2 hl1 h2
  by_cases hNN : N = N'
  · rw [← hNN] at hsh'
    rcases hsh with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases hsh' with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
    · exact hU (pt_ext4 hpq hpr hps hqr hqs hrs (by rw [hl1.1, hl2.1]) (a2.symm.trans b2)
        (by rw [hl1.2, hl2.2]) (by linarith [hl1.1, hl1.2, hl2.1, hl2.2]))
    · linarith
    · linarith
    · exact hU (pt_ext4 hpq hpr hps hqr hqs hrs (by rw [hl1.1, hl2.1])
        (by linarith [hl1.1, hl1.2, hl2.1, hl2.2]) (by rw [hl1.2, hl2.2]) (a2.symm.trans b2))
  · have cover : ∀ M, (M = N1 ∨ M = N2) → M = N ∨ M = N' := by
      intro M hM
      rcases hN with e | e <;> rcases hN' with e' | e' <;> rcases hM with eM | eM <;>
        first
        | exact Or.inl (eM.trans e.symm)
        | exact Or.inr (eM.trans e'.symm)
        | exact absurd (e.trans e'.symm) hNN
    have pos : ∀ M, (M = N1 ∨ M = N2) → 0 ≤ fhat nt M p ∧ 0 ≤ fhat nt M r ∧
        0 < fhat nt M p + fhat nt M r := by
      intro M hM
      rcases cover M hM with e | e <;> rw [e]
      exacts [⟨hNp, hNr, hNpos⟩, ⟨hN'p, hN'r, hN'pos⟩]
    obtain ⟨-, -, S1⟩ := pos N1 (Or.inl rfl)
    obtain ⟨-, -, S2⟩ := pos N2 (Or.inr rfl)
    obtain ⟨X, ⟨a1, b1, -, -, -, hX1⟩, ⟨a2, b2, ha2, hb2, hab2, hX2⟩⟩ := hX
    have xp1 : X p = a1 * fhat nt P1 p + b1 * fhat nt P2 p := by
      rw [← hX1]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have xr1 : X r = a1 * fhat nt P1 r + b1 * fhat nt P2 r := by
      rw [← hX1]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have xp2 : X p = a2 * fhat nt N1 p + b2 * fhat nt N2 p := by
      rw [← hX2]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have xr2 : X r = a2 * fhat nt N1 r + b2 * fhat nt N2 r := by
      rw [← hX2]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hl1.1, hl2.1] at xp1
    rw [hl1.2, hl2.2] at xr1
    have hsum : a2 * (fhat nt N1 p + fhat nt N1 r) + b2 * (fhat nt N2 p + fhat nt N2 r) = 0 := by
      linarith
    rcases eq_or_lt_of_le ha2 with h0 | h0
    · rw [← h0] at hab2 hsum
      have : b2 = 1 := by linarith
      rw [this] at hsum
      linarith
    · have := mul_pos h0 S1
      have := mul_nonneg hb2 S2.le
      linarith

/-- `caseII_qs` of `Z3RootII` with the weak survivor hypothesis (same proof). -/
theorem caseII_qs_w (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3)
    (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s)
    (hsurv : ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 →
      0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r)
    {f1 f2 f3 : Fin 7} {κ1 κ2 κ3 : ℝ} (h1 : κ1 ≠ 0) (h2 : κ2 ≠ 0) (h3 : κ3 ≠ 0)
    (hA1 : net.val.toZ.A f1 = κ1 • (unitVec p - unitVec q))
    (hA2 : net.val.toZ.A f2 = κ2 • (unitVec r - unitVec s))
    (hA3 : net.val.toZ.A f3 = κ3 • (unitVec p - unitVec r))
    (hzero : ∀ j, net.val.toZ.s j = 0 → j = f1 ∨ j = f2 ∨ j = f3)
    {P1 P2 N1 N2 : Fin 7} (R : Rows4 net.val.toZ P1 P2 N1 N2)
    (hW1 : net.val.toZ.W c P1 ≠ 0)
    (hτ : net.val.toZ.W c P1 * net.val.toZ.s P1 + net.val.toZ.W c P2 * net.val.toZ.s P2 = 0)
    (hl1 : fhat net.val.toZ P1 p = 0 ∧ fhat net.val.toZ P1 r = 0)
    (hl2 : fhat net.val.toZ P2 p = 0 ∧ fhat net.val.toZ P2 r = 0)
    (hΩ1 : Omega net.val.toZ c (fhat net.val.toZ P1) ≠ 0)
    (hΩ2 : Omega net.val.toZ c (fhat net.val.toZ P2) = 0) : False := by
  obtain ⟨N, hN, hNp, hNr, hNpos, hsh, hfib⟩ :=
    partner_qs_w net hR hnp hz hroot hsurv R hl1 hl2 hΩ1
  set nt := net.val.toZ
  have hU := fhat_ne_P nt hnp R.p12 R.sP1 R.sP2
  have hW2 : nt.W c P2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at hτ
    exact hW1 ((mul_eq_zero.1 hτ).resolve_right R.sP1.ne')
  have hw2 : nt.W c P2 * |nt.s P2| ≠ 0 := mul_ne_zero hW2 (abs_pos.2 R.sP2.ne').ne'
  rw [R.omega, if_neg hU, if_pos rfl, zero_add] at hΩ2
  have hNu2 : fhat nt N ≠ fhat nt P2 := fun e => by
    have : fhat nt N p + fhat nt N r = 0 := by rw [e, hl2.1, hl2.2]; ring
    linarith
  rcases hN with e | e
  · rw [e] at hNu2 hNpos hsh
    rw [if_neg hNu2, add_zero] at hΩ2
    have hb : fhat nt N2 = fhat nt P2 := by
      by_contra hb
      rw [if_neg hb] at hΩ2
      exact hw2 (by linarith)
    rw [if_pos hb] at hΩ2
    have hωN := hfib N2 (Or.inr rfl) (by rw [e]; exact R.n12.symm) hb
    rw [e] at hωN
    exact caseII_core net hR h1 h2 h3 hA1 hA2 hA3 hzero R hW1 hτ hl1 hNpos hsh hb hΩ2 hωN
  · rw [e] at hNu2 hNpos hsh
    rw [if_neg hNu2, add_zero] at hΩ2
    have hb : fhat nt N1 = fhat nt P2 := by
      by_contra hb
      rw [if_neg hb, add_zero] at hΩ2
      exact hw2 hΩ2
    rw [if_pos hb] at hΩ2
    have hωN := hfib N1 (Or.inl rfl) (by rw [e]; exact R.n12) hb
    rw [e] at hωN
    exact caseII_core net hR h1 h2 h3 hA1 hA2 hA3 hzero R.swapN hW1 hτ hl1 hNpos hsh hb hΩ2 hωN

/-! ## The step theorem -/

/-- **One root, the opposite-plane residual** (step `a6e`). At `z = 3` with the root `(p, r)`,
if every class with `Ω_c ≠ 0` is nonnegative at `p` and at `r`, then `Ω_c` vanishes on every
class. -/
theorem z3_root (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3) (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s)
    (hsurv : ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 → 0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r) : CorrZero73 net c := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, hTc, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  obtain ⟨f1, f2, f3, κ1, κ2, κ3, h1, h2, h3, hA1, hA2, hA3, hzero⟩ := rows73 net hR hz hroot
  obtain ⟨hc, γ, hn⟩ := coeffs73 net hR h1 h2 h3 hA1 hA2 hA3 hzero
  obtain ⟨P1, P2, N1, N2, hP12, hN12, sP1, sP2, sN1, sN2, hcov, hX⟩ := z3_crossing net hz
  have R : Rows4 net.val.toZ P1 P2 N1 N2 := ⟨hP12, hN12, sP1, sP2, sN1, sN2, hcov⟩
  have hX' : ∃ X, X ∈ segment ℝ (fhat net.val.toZ P2) (fhat net.val.toZ P1) ∧
      X ∈ segment ℝ (fhat net.val.toZ N1) (fhat net.val.toZ N2) := by
    obtain ⟨X, hX1, hX2⟩ := hX
    refine ⟨X, ?_, hX2⟩
    rw [segment_symm]
    exact hX1
  have hab : (if 0 < κ1 then q else p) ≠ (if 0 < κ2 then s else r) := by
    split_ifs
    exacts [hqs, hqr, hps, hpr]
  obtain ⟨hW1, hτ, hline⟩ := pline73 R hab hc hn hTc
  have hτ' : net.val.toZ.W c P2 * net.val.toZ.s P2 + net.val.toZ.W c P1 * net.val.toZ.s P1 = 0 :=
    by linarith
  have hW2 : net.val.toZ.W c P2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at hτ
    exact hW1 ((mul_eq_zero.1 hτ).resolve_right R.sP1.ne')
  by_cases k1 : 0 < κ1 <;> by_cases k2 : 0 < κ2
  · -- `(a, b) = (q, s)`
    rw [if_pos k1, if_pos k2] at hline
    have hl1 : fhat net.val.toZ P1 p = 0 ∧ fhat net.val.toZ P1 r = 0 :=
      ⟨(hline p hpq hps).1, (hline r hqr.symm hrs).1⟩
    have hl2 : fhat net.val.toZ P2 p = 0 ∧ fhat net.val.toZ P2 r = 0 :=
      ⟨(hline p hpq hps).2, (hline r hqr.symm hrs).2⟩
    by_cases e1 : Omega net.val.toZ c (fhat net.val.toZ P1) = 0 <;>
      by_cases e2 : Omega net.val.toZ c (fhat net.val.toZ P2) = 0
    · exact caseI73 net hnp R hW1 hτ e1 e2
    · exact (caseII_qs_w net hR hnp hz hroot hsurv h1 h2 h3 hA1 hA2 hA3 hzero R.swapP hW2 hτ'
        hl2 hl1 e2 e1).elim
    · exact (caseII_qs_w net hR hnp hz hroot hsurv h1 h2 h3 hA1 hA2 hA3 hzero R hW1 hτ hl1 hl2
        e1 e2).elim
    · exact (caseIV_qs_w net hR hnp hz hroot hsurv R hl1 hl2 hX e1 e2).elim
  · -- `(a, b) = (q, r)`
    rw [if_pos k1, if_neg k2] at hline
    have hl1 : fhat net.val.toZ P1 p = 0 ∧ fhat net.val.toZ P1 s = 0 :=
      ⟨(hline p hpq hpr).1, (hline s hqs.symm hrs.symm).1⟩
    have hl2 : fhat net.val.toZ P2 p = 0 ∧ fhat net.val.toZ P2 s = 0 :=
      ⟨(hline p hpq hpr).2, (hline s hqs.symm hrs.symm).2⟩
    exact caseI73 net hnp R hW1 hτ (nosurv_qr_w net hR hnp hz hroot hsurv R hX hl1 hl2)
      (nosurv_qr_w net hR hnp hz hroot hsurv R.swapP hX' hl2 hl1)
  · -- `(a, b) = (p, s)`
    rw [if_neg k1, if_pos k2] at hline
    have hl1 : fhat net.val.toZ P1 q = 0 ∧ fhat net.val.toZ P1 r = 0 :=
      ⟨(hline q hpq.symm hqs).1, (hline r hpr.symm hrs).1⟩
    have hl2 : fhat net.val.toZ P2 q = 0 ∧ fhat net.val.toZ P2 r = 0 :=
      ⟨(hline q hpq.symm hqs).2, (hline r hpr.symm hrs).2⟩
    exact caseI73 net hnp R hW1 hτ (nosurv_ps_w net hR hnp hz hroot hsurv R hX hl1 hl2)
      (nosurv_ps_w net hR hnp hz hroot hsurv R.swapP hX' hl2 hl1)
  · -- `(a, b) = (p, r)`
    rw [if_neg k1, if_neg k2] at hline
    exact caseI73 net hnp R hW1 hτ
      (nosurv_pr_w net hR hsurv R.sP1.ne' ⟨(hline q hpq.symm hqr).1, (hline s hps.symm hrs.symm).1⟩)
      (nosurv_pr_w net hR hsurv R.sP2.ne' ⟨(hline q hpq.symm hqr).2, (hline s hps.symm hrs.symm).2⟩)

/-! ## Consequences: the whole `z = 3` case -/

/-- **One root, no survivor hypothesis.** `z3_root` with the output of `z3_root_reduce`. -/
theorem z3_root_full (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3)
    (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s) : CorrZero73 net c :=
  z3_root net hR hnp hz hroot (z3_root_reduce net hR hnp hz hroot)

/-- **`z = 3`.** For every role tuple with `NoProp`, `Ω_c` vanishes on every class: with all
four cross pairs free by `z3_noroot`, otherwise the root is moved to `(p, r)` by
`roles73_swap` and `z3_root_full` applies. -/
theorem z3_corr (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3) :
    CorrZero73 net c := by
  by_cases h1 : WipNormal73z2.C73.FreePair net.val.toZ p r q s
  · by_cases h2 : WipNormal73z2.C73.FreePair net.val.toZ p s q r
    · by_cases h3 : WipNormal73z2.C73.FreePair net.val.toZ q r p s
      · by_cases h4 : WipNormal73z2.C73.FreePair net.val.toZ q s p r
        · exact z3_noroot net hR hnp hz ⟨h1, h2, h3, h4⟩
        · exact z3_root_full net (roles73_swap (roles73_swap hR).1).2 hnp hz h4
      · exact z3_root_full net (roles73_swap hR).1 hnp hz h3
    · exact z3_root_full net (roles73_swap hR).2 hnp hz h2
  · exact z3_root_full net hR hnp hz h1

end MaxCaterpillar.Fiber.WipRelay73

#print axioms MaxCaterpillar.Fiber.WipRelay73.z3_root_full
#print axioms MaxCaterpillar.Fiber.WipRelay73.z3_corr
#print axioms MaxCaterpillar.Fiber.WipRelay73.partnerN1
#print axioms MaxCaterpillar.Fiber.WipRelay73.cross_coord
#print axioms MaxCaterpillar.Fiber.WipRelay73.nosurv_qr_w
#print axioms MaxCaterpillar.Fiber.WipRelay73.nosurv_ps_w
#print axioms MaxCaterpillar.Fiber.WipRelay73.z3_root
