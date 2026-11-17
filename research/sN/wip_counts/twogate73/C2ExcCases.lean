import research.sN.wip_counts.twogate73.C2Main

/-! # twogate73 / C2ExcCases: far-field data in the exceptional row configurations

For each of E1, E2a, E2b, E3: the form of `d_c Gp_c`, its slope across every free cross wall
(piece) with the lock alternatives of `m` (`WallSlope`), `1 ≤ |slope|` on two walls covering
both slope values, and the form of every neuron vanishing on the free cross walls.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)

variable {h₁ h₂ : ℕ}

lemma card_four_of_exc (nt : ZNet 4 h₁ h₂) {p q r s : Fin 4} {j0 k0 : Fin h₁} {ca cb : ℝ}
    (hjk : j0 ≠ k0)
    (hj0 : ∀ i, nt.A j0 i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0))
    (hk0 : ∀ i, nt.A k0 i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0))
    (hz : (Finset.univ.filter fun u => nt.s u = 0).card ≤ 4) {ja jb : Fin h₁}
    (hB : ExcBase nt p q r s ja jb) : (Finset.univ.filter fun u => nt.s u = 0).card = 4 := by
  obtain ⟨hab, -, hsa, hsb, hFa, hFb⟩ := hB
  have hF0 : FM p q r s (nt.A j0) := ⟨ca, Or.inl hj0⟩
  have hF1 : FM p q r s (nt.A k0) := ⟨cb, Or.inr hk0⟩
  have n0a : j0 ≠ ja := fun e => hFa (e ▸ hF0)
  have n0b : j0 ≠ jb := fun e => hFb (e ▸ hF0)
  have n1a : k0 ≠ ja := fun e => hFa (e ▸ hF1)
  have n1b : k0 ≠ jb := fun e => hFb (e ▸ hF1)
  have hsub : ({j0, k0, ja, jb} : Finset (Fin h₁)) ⊆ Finset.univ.filter fun u => nt.s u = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hi with rfl | rfl | rfl | rfl
    · exact pairRow_sum hj0
    · exact pairRow_sum hk0
    · exact hsa
    · exact hsb
  have hcard : ({j0, k0, ja, jb} : Finset (Fin h₁)).card = 4 := by
    rw [Finset.card_insert_of_not_mem, Finset.card_insert_of_not_mem, Finset.card_doubleton hab]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨n1a, n1b⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hjk, n0a, n0b⟩
  have := Finset.card_le_of_subset hsub
  rw [hcard] at this
  exact le_antisymm hz this

/-! ## E1 -/

theorem exc_E1 (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hR : Roles nt n m c) {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {i j i' j' : Fin 4} {ja jb : Fin h₁}
    (hE : E1Rows nt p q r s i j i' j' ja jb) (hvc : HVcl nt p q r s c) :
    (∃ κ ω1 ω2 : ℝ,
      (∀ x, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) +
        ω1 * hook i j j' x + ω2 * hook i' j' j x) ∧
      1 ≤ |κ + ω1| ∧ 1 ≤ |κ + ω2| ∧
      WallSlope nt m c i j' i' j (κ + ω1) (fun _ => True) ∧
      WallSlope nt m c i' j i j' (κ + ω2) (fun _ => True)) ∧
    (∀ k : Fin 3, nt.Tp k = 0 → HVcl nt p q r s k → ∃ κ ω1 ω2 : ℝ, ∀ x,
      nt.Gp k x = κ * (max (x p) (x q) - max (x r) (x s)) +
        ω1 * hook i j j' x + ω2 * hook i' j' j x) := by
  have hcov := WipNormal73z2.R1S73.cover4 p q r s hpq hpr hps hqr hqs hrs
  refine ⟨?_, fun k hTk hvk => form_E1 nt k hTk hpq hpr hps hqr hqs hrs hE hvk⟩
  obtain ⟨κ0, ω1, ω2, hf⟩ := form_E1 nt c hR.2.2.2.2.2.1 hpq hpr hps hqr hqs hrs hE hvc
  obtain ⟨hct, hB, ⟨lam, hl, hla⟩, ⟨mu, hm, hmb⟩⟩ := hE
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
  obtain ⟨c1, c2, c3, c4, c5, c6, ccv⟩ :=
    crossTuple_facts hpq hpr hps hqr hqs hrs hcov (ct_swap1 hct)
  obtain ⟨d1, d2, d3, d4, d5, d6, dcv⟩ :=
    crossTuple_facts hpq hpr hps hqr hqs hrs hcov (ct_swap2 hct)
  obtain ⟨ai, aj, -⟩ := root_entries h6 hla
  obtain ⟨bi', bj', -⟩ := root_entries h1 hmb
  have fc : FreePair nt i j' i' j :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs (ct_swap1 hct) hB.2.1
      (fun _ h => absurd h (by rw [aj]; exact neg_ne_zero.2 hl))
      (fun h _ => absurd h (by rw [bi']; exact hm))
  have fd : FreePair nt i' j i j' :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs (ct_swap2 hct) hB.2.1
      (fun h _ => absurd h (by rw [ai]; exact hl))
      (fun _ h => absurd h (by rw [bj']; exact neg_ne_zero.2 hm))
  have hWc : WallSlope nt m c i j' i' j (nt.d c * κ0 + nt.d c * ω1) (fun _ => True) := by
    refine ws_piece nt h hR (ct_swap1 hct) c1 c2 c3 c4 c5 c6 (κ := nt.d c * κ0)
      (Ψ := fun x => nt.d c * ω1 * hook i j j' x + nt.d c * ω2 * hook i' j' j x)
      (fun x => by rw [hf x]; ring) fun y hy hyc hyd _ => ⟨1, one_pos, fun ε hε _ => ?_⟩
    show nt.d c * ω1 * hook i j j' (y + ε • unitVec i) +
      nt.d c * ω2 * hook i' j' j (y + ε • unitVec i) = nt.d c * ω1 * ε
    rw [hook_shift_self h6 h4.symm hy hyd.le hε.le, hook_shift_other h2 h4 h6.symm,
      hook_zero2 (by linarith) (by linarith)]
    ring
  have hWd : WallSlope nt m c i' j i j' (nt.d c * κ0 + nt.d c * ω2) (fun _ => True) := by
    refine ws_piece nt h hR (ct_swap2 hct) d1 d2 d3 d4 d5 d6 (κ := nt.d c * κ0)
      (Ψ := fun x => nt.d c * ω1 * hook i j j' x + nt.d c * ω2 * hook i' j' j x)
      (fun x => by rw [hf x]; ring) fun y hy hyc hyd _ => ⟨1, one_pos, fun ε hε _ => ?_⟩
    show nt.d c * ω1 * hook i j j' (y + ε • unitVec i') +
      nt.d c * ω2 * hook i' j' j (y + ε • unitVec i') = nt.d c * ω2 * ε
    rw [hook_shift_other h2.symm h3.symm h1.symm, hook_zero2 (by linarith) (by linarith),
      hook_shift_self h1 h3 hy hyd.le hε.le]
    ring
  exact ⟨nt.d c * κ0, nt.d c * ω1, nt.d c * ω2, fun x => by rw [hf x]; ring,
    one_le_on nt c1 c2 c3 c4 c5 c6 ccv fc hWc le_rfl one_pos (fun _ _ _ => trivial),
    one_le_on nt d1 d2 d3 d4 d5 d6 dcv fd hWd le_rfl one_pos (fun _ _ _ => trivial), hWc, hWd⟩

/-! ## E2a -/

theorem exc_E2a (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hR : Roles nt n m c) {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {i j i' j' : Fin 4} {ja jb : Fin h₁} {θ : ℝ}
    (hE : E2aRows nt p q r s i j i' j' ja jb θ) (hvc : HVcl nt p q r s c) :
    (∃ κ ω : ℝ,
      (∀ x, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) +
        ω * psiA i' j j' θ x) ∧
      1 ≤ |κ| ∧ 1 ≤ |κ + ω| ∧
      WallSlope nt m c i' j' i j κ (fun _ => True) ∧
      WallSlope nt m c i j' i' j κ (fun _ => True) ∧
      WallSlope nt m c i' j i j' (κ + ω) (fun _ => True)) ∧
    (∀ k : Fin 3, nt.Tp k = 0 → HVcl nt p q r s k → ∃ κ ω : ℝ, ∀ x,
      nt.Gp k x = κ * (max (x p) (x q) - max (x r) (x s)) + ω * psiA i' j j' θ x) := by
  have hcov := WipNormal73z2.R1S73.cover4 p q r s hpq hpr hps hqr hqs hrs
  refine ⟨?_, fun k hTk hvk => form_E2a nt k hTk hpq hpr hps hqr hqs hrs hE hvk⟩
  obtain ⟨κ0, ω0, hf⟩ := form_E2a nt c hR.2.2.2.2.2.1 hpq hpr hps hqr hqs hrs hE hvc
  obtain ⟨hct, hB, hθ, ⟨lam, hl, hla⟩, ⟨t, ht, htb⟩⟩ := hE
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
  obtain ⟨c1, c2, c3, c4, c5, c6, ccv⟩ :=
    crossTuple_facts hpq hpr hps hqr hqs hrs hcov (ct_swap1 hct)
  obtain ⟨d1, d2, d3, d4, d5, d6, dcv⟩ :=
    crossTuple_facts hpq hpr hps hqr hqs hrs hcov (ct_swap2 hct)
  obtain ⟨ai, aj, -⟩ := root_entries h6 hla
  have bi' : nt.A jb i' = t := by
    rw [entry_of_lin htb, unitVec_self, unitVec_ne h3.symm, unitVec_ne h1.symm]
    ring
  have bj' : nt.A jb j' = -(t * (1 + θ)) := by
    rw [entry_of_lin htb, unitVec_ne h1, unitVec_ne h5.symm, unitVec_self]
    ring
  have fc : FreePair nt i j' i' j :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs (ct_swap1 hct) hB.2.1
      (fun _ h => absurd h (by rw [aj]; exact neg_ne_zero.2 hl))
      (fun h _ => absurd h (by rw [bi']; exact ht))
  have fd : FreePair nt i' j i j' :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs (ct_swap2 hct) hB.2.1
      (fun h _ => absurd h (by rw [ai]; exact hl))
      (fun _ h => absurd h (by
        rw [bj']
        exact neg_ne_zero.2 (mul_ne_zero ht (by linarith : (0:ℝ) < 1 + θ).ne')))
  have hform : ∀ x, nt.d c * nt.Gp c x = nt.d c * κ0 * (max (x p) (x q) - max (x r) (x s)) +
      nt.d c * ω0 * psiA i' j j' θ x := fun x => by rw [hf x]; ring
  have hWa : WallSlope nt m c i' j' i j (nt.d c * κ0 + 0) (fun _ => True) := by
    refine ws_piece nt h hR hct a1 a2 a3 a4 a5 a6 hform fun y hy hyc hyd _ =>
      ⟨θ * (y i' - y j), mul_pos hθ (by linarith), fun ε hε hεδ => ?_⟩
    rw [psiA_shift_a h3 h1 hθ hy hyd hε.le hεδ.le]
    ring
  have hWc : WallSlope nt m c i j' i' j (nt.d c * κ0 + 0) (fun _ => True) := by
    refine ws_piece nt h hR (ct_swap1 hct) c1 c2 c3 c4 c5 c6 hform fun y hy hyc hyd _ =>
      ⟨1, one_pos, fun ε hε _ => ?_⟩
    rw [psiA_shift_other h2 h6.symm h4, psiA_zero_c hθ.le (by linarith) (by linarith)]
    ring
  have hWd : WallSlope nt m c i' j i j' (nt.d c * κ0 + nt.d c * ω0) (fun _ => True) := by
    refine ws_piece nt h hR (ct_swap2 hct) d1 d2 d3 d4 d5 d6 hform fun y hy hyc hyd _ =>
      ⟨1, one_pos, fun ε hε _ => ?_⟩
    rw [psiA_shift_d h3 h1 hθ.le hy (by linarith) hε.le]
  rw [add_zero] at hWa hWc
  exact ⟨nt.d c * κ0, nt.d c * ω0, hform,
    one_le_on nt c1 c2 c3 c4 c5 c6 ccv fc hWc le_rfl one_pos (fun _ _ _ => trivial),
    one_le_on nt d1 d2 d3 d4 d5 d6 dcv fd hWd le_rfl one_pos (fun _ _ _ => trivial),
    hWa, hWc, hWd⟩

/-! ## E2b -/

theorem exc_E2b (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hR : Roles nt n m c) {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {i j i' j' : Fin 4} {ja jb : Fin h₁} {θ : ℝ}
    (hE : E2bRows nt p q r s i j i' j' ja jb θ) (hvc : HVcl nt p q r s c) :
    (∃ κ ω : ℝ,
      (∀ x, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) +
        ω * psiB i i' j j' θ x) ∧
      1 ≤ |κ| ∧ 1 ≤ |κ + (1 - θ) * ω| ∧
      WallSlope nt m c i' j' i j (κ + (1 - θ) * ω) (fun _ => True) ∧
      WallSlope nt m c i j' i' j κ (fun _ => True) ∧
      WallSlope nt m c i' j i j' (κ + (1 - θ) * ω) (fun _ => True)) ∧
    (∀ k : Fin 3, nt.Tp k = 0 → HVcl nt p q r s k → ∃ κ ω : ℝ, ∀ x,
      nt.Gp k x = κ * (max (x p) (x q) - max (x r) (x s)) + ω * psiB i i' j j' θ x) := by
  have hcov := WipNormal73z2.R1S73.cover4 p q r s hpq hpr hps hqr hqs hrs
  refine ⟨?_, fun k hTk hvk => form_E2b nt k hTk hpq hpr hps hqr hqs hrs hE hvk⟩
  obtain ⟨κ0, ω0, hf⟩ := form_E2b nt c hR.2.2.2.2.2.1 hpq hpr hps hqr hqs hrs hE hvc
  obtain ⟨hct, hB, hθ0, hθ1, ⟨lam, hl, hla⟩, ⟨t, ht, htb⟩⟩ := hE
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
  obtain ⟨a1, a2, a3, a4, a5, a6, acv⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
  obtain ⟨c1, c2, c3, c4, c5, c6, ccv⟩ :=
    crossTuple_facts hpq hpr hps hqr hqs hrs hcov (ct_swap1 hct)
  obtain ⟨d1, d2, d3, d4, d5, d6, -⟩ :=
    crossTuple_facts hpq hpr hps hqr hqs hrs hcov (ct_swap2 hct)
  obtain ⟨ai, aj, -⟩ := root_entries h6 hla
  have bi : nt.A jb i = -(t * θ) := by
    rw [entry_of_lin htb, unitVec_ne h2, unitVec_self, unitVec_ne h4]
    ring
  have bi' : nt.A jb i' = t := by
    rw [entry_of_lin htb, unitVec_self, unitVec_ne h2.symm, unitVec_ne h1.symm]
    ring
  have htθ : t * θ ≠ 0 := mul_ne_zero ht hθ0.ne'
  have fa : FreePair nt i' j' i j :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs hct hB.2.1
      (fun h _ => absurd h (by rw [ai]; exact hl))
      (fun h _ => absurd h (by rw [bi]; exact neg_ne_zero.2 htθ))
  have fc : FreePair nt i j' i' j :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs (ct_swap1 hct) hB.2.1
      (fun _ h => absurd h (by rw [aj]; exact neg_ne_zero.2 hl))
      (fun h _ => absurd h (by rw [bi']; exact ht))
  have hform : ∀ x, nt.d c * nt.Gp c x = nt.d c * κ0 * (max (x p) (x q) - max (x r) (x s)) +
      nt.d c * ω0 * psiB i i' j j' θ x := fun x => by rw [hf x]; ring
  have hWa : WallSlope nt m c i' j' i j (nt.d c * κ0 + (1 - θ) * (nt.d c * ω0))
      (fun _ => True) := by
    refine ws_piece nt h hR hct a1 a2 a3 a4 a5 a6 hform fun y hy hyc hyd _ =>
      ⟨1, one_pos, fun ε hε _ => ?_⟩
    rw [psiB_shift_a h2.symm h3.symm h1.symm hθ0.le hy hyc.le hyd.le hε.le]
    ring
  have hWc : WallSlope nt m c i j' i' j (nt.d c * κ0 + 0) (fun _ => True) := by
    refine ws_piece nt h hR (ct_swap1 hct) c1 c2 c3 c4 c5 c6 hform fun y hy hyc hyd _ =>
      ⟨1, one_pos, fun ε hε _ => ?_⟩
    rw [psiB_shift_c h2 h6.symm h4 hθ0.le hy hyc.le hyd.le hε.le]
    ring
  have hWd : WallSlope nt m c i' j i j' (nt.d c * κ0 + (1 - θ) * (nt.d c * ω0))
      (fun _ => True) := by
    refine ws_piece nt h hR (ct_swap2 hct) d1 d2 d3 d4 d5 d6 hform fun y hy hyc hyd _ =>
      ⟨1, one_pos, fun ε hε _ => ?_⟩
    rw [psiB_shift_d h2.symm h3.symm h1.symm hθ0.le hθ1.le hy (by linarith) (by linarith) hε.le]
    ring
  rw [add_zero] at hWc
  exact ⟨nt.d c * κ0, nt.d c * ω0, hform,
    one_le_on nt c1 c2 c3 c4 c5 c6 ccv fc hWc le_rfl one_pos (fun _ _ _ => trivial),
    one_le_on nt a1 a2 a3 a4 a5 a6 acv fa hWa le_rfl one_pos (fun _ _ _ => trivial),
    hWa, hWc, hWd⟩

/-! ## E3 -/

theorem exc_E3 (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hR : Roles nt n m c) {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {i j i' j' : Fin 4} {ja jb : Fin h₁} {ρ : ℝ}
    (hE : E3Rows nt p q r s i j i' j' ja jb ρ) (hvc : HVcl nt p q r s c) :
    (∃ κ ω : ℝ,
      (∀ x, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) +
        ω * psiC i i' j j' ρ x) ∧
      1 ≤ |κ| ∧ 1 ≤ |κ - ρ * ω| ∧
      WallSlope nt m c i' j' i j (κ - ρ * ω) (fun y => y j < y i) ∧
      WallSlope nt m c i' j' i j κ (fun y => y i < y j) ∧
      WallSlope nt m c i j' i' j (κ - ρ * ω) (fun _ => True) ∧
      WallSlope nt m c i' j i j' κ (fun _ => True)) ∧
    (∀ k : Fin 3, nt.Tp k = 0 → HVcl nt p q r s k → ∃ κ ω : ℝ, ∀ x,
      nt.Gp k x = κ * (max (x p) (x q) - max (x r) (x s)) + ω * psiC i i' j j' ρ x) := by
  have hcov := WipNormal73z2.R1S73.cover4 p q r s hpq hpr hps hqr hqs hrs
  refine ⟨?_, fun k hTk hvk => form_E3 nt k hTk hpq hpr hps hqr hqs hrs hE hvk⟩
  obtain ⟨κ0, ω0, hf⟩ := form_E3 nt c hR.2.2.2.2.2.1 hpq hpr hps hqr hqs hrs hE hvc
  obtain ⟨hct, hB, hρ, ⟨lam, hl, hla⟩, ⟨t, ht, htb⟩⟩ := hE
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
  obtain ⟨c1, c2, c3, c4, c5, c6, ccv⟩ :=
    crossTuple_facts hpq hpr hps hqr hqs hrs hcov (ct_swap1 hct)
  obtain ⟨d1, d2, d3, d4, d5, d6, dcv⟩ :=
    crossTuple_facts hpq hpr hps hqr hqs hrs hcov (ct_swap2 hct)
  obtain ⟨ai, aj, -⟩ := root_entries h6 hla
  have bi : nt.A jb i = t := by
    rw [entry_of_lin htb, unitVec_self, unitVec_ne h6.symm, unitVec_ne h2, unitVec_ne h4]
    ring
  have bi' : nt.A jb i' = -(t * ρ) := by
    rw [entry_of_lin htb, unitVec_ne h2.symm, unitVec_ne h3.symm, unitVec_self,
      unitVec_ne h1.symm]
    ring
  have fc : FreePair nt i j' i' j :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs (ct_swap1 hct) hB.2.1
      (fun _ h => absurd h (by rw [aj]; exact neg_ne_zero.2 hl))
      (fun h _ => absurd h (by rw [bi']; exact neg_ne_zero.2 (mul_ne_zero ht hρ.ne')))
  have fd : FreePair nt i' j i j' :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs (ct_swap2 hct) hB.2.1
      (fun h _ => absurd h (by rw [ai]; exact hl)) (fun h _ => absurd h (by rw [bi]; exact ht))
  have hform : ∀ x, nt.d c * nt.Gp c x = nt.d c * κ0 * (max (x p) (x q) - max (x r) (x s)) +
      nt.d c * ω0 * psiC i i' j j' ρ x := fun x => by rw [hf x]; ring
  have hWa1 : WallSlope nt m c i' j' i j (nt.d c * κ0 + -ρ * (nt.d c * ω0))
      (fun y => y j < y i) := by
    refine ws_piece nt h hR hct a1 a2 a3 a4 a5 a6 hform fun y hy hyc hyd hP =>
      ⟨(y i - y j) / ρ, div_pos (by linarith) hρ, fun ε hε hεδ => ?_⟩
    have hερ : ρ * ε ≤ y i - y j := by
      have := (lt_div_iff hρ).1 hεδ
      linarith
    rw [psiC_shift_a_pos h2.symm h3.symm h1.symm hρ.le hy hyc.le hε.le hερ]
    ring
  have hWa2 : WallSlope nt m c i' j' i j (nt.d c * κ0 + 0) (fun y => y i < y j) := by
    refine ws_piece nt h hR hct a1 a2 a3 a4 a5 a6 hform fun y hy hyc hyd hP =>
      ⟨1, one_pos, fun ε hε _ => ?_⟩
    rw [psiC_shift_a_neg h2.symm h3.symm h1.symm hρ.le hy hyc.le hP.le hε.le]
    ring
  have hWc : WallSlope nt m c i j' i' j (nt.d c * κ0 + -ρ * (nt.d c * ω0)) (fun _ => True) := by
    refine ws_piece nt h hR (ct_swap1 hct) c1 c2 c3 c4 c5 c6 hform fun y hy hyc hyd _ =>
      ⟨1, one_pos, fun ε hε _ => ?_⟩
    rw [psiC_shift_c h2 h6.symm h4 hρ.le hy hyc.le hyd.le hε.le]
    ring
  have hWd : WallSlope nt m c i' j i j' (nt.d c * κ0 + 0) (fun _ => True) := by
    refine ws_piece nt h hR (ct_swap2 hct) d1 d2 d3 d4 d5 d6 hform fun y hy hyc hyd _ =>
      ⟨1, one_pos, fun ε hε _ => ?_⟩
    rw [psiC_shift_d h2.symm h3.symm h1.symm hρ.le hy (by linarith) (by linarith) hε.le]
    ring
  rw [add_zero] at hWa2 hWd
  rw [show nt.d c * κ0 + -ρ * (nt.d c * ω0) = nt.d c * κ0 - ρ * (nt.d c * ω0) by ring]
    at hWa1 hWc
  exact ⟨nt.d c * κ0, nt.d c * ω0, hform,
    one_le_on nt d1 d2 d3 d4 d5 d6 dcv fd hWd le_rfl one_pos (fun _ _ _ => trivial),
    one_le_on nt c1 c2 c3 c4 c5 c6 ccv fc hWc le_rfl one_pos (fun _ _ _ => trivial),
    hWa1, hWa2, hWc, hWd⟩

end MaxCaterpillar.Fiber.WipTwoGate73
