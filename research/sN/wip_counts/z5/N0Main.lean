import research.sN.wip_counts.z5.CaseB

/-! # z5 / N0Main: the collapsed network lies in the component of `ref73`

`n0_component` : unless two rows of `N₀ = colN nt c p q r s ν₃ 0` are nonnegatively
proportional (listed degeneracy, `exit_prop`), the comparison neuron reads rows on both rays of
the line `ℝ(e_p - e_q)` (case A: rotate it off one of them, `rot_component`, `exit_outdead`), or
`N₀` has rows on both rays of `ℝ(e_r - e_s)` (case B: `caseB_core`, in one of the two
orientations of `r, s`). Otherwise the seven rows would occupy at most six positions.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators Classical MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 MaxCaterpillar.Fiber.WipNormal73z2
open MaxCaterpillar.Fiber.Padding

lemma smul_flip (l : ℝ) (r s : Fin 4) :
    l • (unitVec r - unitVec s : Point 4) = (-l) • (unitVec s - unitVec r) := by
  rw [neg_smul, ← smul_neg, neg_sub]

lemma card_le_six {a b : Fin 7} {U Zp Zm V : Finset (Fin 7)} (hU : U.card ≤ 1) (hZp : Zp.card ≤ 1)
    (hZm : Zm.card ≤ 1) (hV : V.card ≤ 1)
    (hcov : ∀ j, j = a ∨ j = b ∨ j ∈ U ∨ j ∈ Zp ∨ j ∈ Zm ∨ j ∈ V) : False := by
  have hsub : (Finset.univ : Finset (Fin 7)) ⊆ insert a (insert b (U ∪ Zp ∪ Zm ∪ V)) := by
    intro j _
    rcases hcov j with h | h | h | h | h | h <;> simp [h]
  have h1 := Finset.card_le_of_subset hsub
  have h2 := Finset.card_insert_le a (insert b (U ∪ Zp ∪ Zm ∪ V))
  have h3 := Finset.card_insert_le b (U ∪ Zp ∪ Zm ∪ V)
  have h4 := Finset.card_union_le (U ∪ Zp ∪ Zm) V
  have h5 := Finset.card_union_le (U ∪ Zp) Zm
  have h6 := Finset.card_union_le U Zp
  rw [Finset.card_univ, Fintype.card_fin] at h1
  linarith

/-- **The collapsed network.** -/
theorem n0_component {nt : ZNet 4 7 3} (h : ∀ x, nt.eval x = Maximum 4 x) (D : Z5Data nt)
    {n m c : Fin 3} (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hdn : 0 < nt.d n)
    (hdm : nt.d m < 0) {p q r s : Fin 4} (C : CompData nt D c p q r s) {ν3 : Point 4}
    (hν : ∑ i, ν3 i = 0) (hα : ν3 p + ν3 q ≠ 0)
    (hrows3 : ∀ j, nt.W c j ≠ 0 → (∃ κ : ℝ, nt.A j = κ • (unitVec p - unitVec q)) ∨
      (∃ κ : ℝ, nt.A j = κ • ν3) ∨ (∃ κ : ℝ, nt.A j = κ • (unitVec r - unitVec s)))
    (hex0 : ∀ x, (colN nt c p q r s ν3 0).eval x = Maximum 4 x) :
    (ConnectedComponents.mk (quotientMk (zfib (colN nt c p q r s ν3 0) hex0)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk WipPlanar73.ref73) := by
  have hpq := C.hpq
  have hpr := C.hpr
  have hps := C.hps
  have hqr := C.hqr
  have hqs := C.hqs
  have hrs := C.hrs
  set N0 := colN nt c p q r s ν3 0 with hN0
  by_cases hdeg : ∃ j j' : Fin 7, j ≠ j' ∧ ∃ t : ℝ, 0 ≤ t ∧ N0.A j' = t • N0.A j
  · obtain ⟨j, j', hjj, t, ht, hA⟩ := hdeg
    exact exit_prop N0 hex0 hjj ht hA
  push_neg at hdeg
  have hnz : ∀ j, N0.A j ≠ 0 := by
    intro j hj
    obtain ⟨j', hj'⟩ : ∃ j' : Fin 7, j' ≠ j := by
      by_cases e : j = 0
      · exact ⟨1, by rw [e]; decide⟩
      · exact ⟨0, Ne.symm e⟩
    exact hdeg j' j hj' 0 le_rfl (by rw [hj, zero_smul])
  obtain ⟨hK3m, hK3p⟩ := K3_facts D C hν hα hrows3
  -- the rows on the line `ℝν₃`
  obtain ⟨Z, hZdef⟩ : ∃ Z : Finset (Fin 7), Z = Finset.univ.filter (cl2 nt c p q ν3) := ⟨_, rfl⟩
  have isE_of_cl2 : ∀ j, cl2 nt c p q ν3 j → IsE nt c p q ν3 j := fun j hc =>
    ⟨hc.1, 0, kap nt ν3 j, by rw [zero_smul, zero_add]; exact kap_spec nt hc.2.2⟩
  have memZ : ∀ j, j ∈ Z ↔ cl2 nt c p q ν3 j := fun j => by rw [hZdef]; simp
  have hZ : ∀ j ∈ Z, N0.A j = kap nt ν3 j • ν3 := fun j hj => by
    have hc := (memZ j).1 hj
    rw [hN0, n0_A_E (isE_of_cl2 j hc)]
    exact kap_spec nt hc.2.2
  have hZb : ∀ k, k ≠ c → ∀ j ∈ Z, N0.W k j = 0 := fun k hk j hj =>
    n0_W_E (isE_of_cl2 j ((memZ j).1 hj)) hk
  have hK : ∑ j in Z, N0.W c j * relu (kap nt ν3 j) = K3p nt c p q ν3 := by
    rw [hZdef, Finset.sum_filter]
    unfold K3p
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hN0, n0_W_c]
  have hK' : ∑ j in Z, N0.W c j * relu (-kap nt ν3 j) = -K3p nt c p q ν3 := by
    rw [← hK3m, hZdef, Finset.sum_filter]
    unfold K3m
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hN0, n0_W_c]
  have notZ_of_nE : ∀ j, ¬ IsE nt c p q ν3 j → j ∉ Z := fun j hE hj =>
    hE (isE_of_cl2 j ((memZ j).1 hj))
  -- the zero-sum rows outside the comparison plane
  have hV : ∀ j, ¬ IsE nt c p q ν3 j → j ≠ D.a → j ≠ D.b →
      N0.A j = (nt.A j r + (nt.A j p + nt.A j q) * dlt p q r ν3 0) • (unitVec r - unitVec s) :=
    fun j hE ha hb => by
      rw [hN0, n0_A_nE hE]
      exact T0_zero_sum hpq hpr hps hqr hqs hrs ν3 (nt.A j) (D.hz j ha hb)
  have hEa := not_isE_a (ν3 := ν3) D C
  have hEb := not_isE_b (ν3 := ν3) D C
  by_cases hA : ∃ j1 j2 : Fin 7, ∃ κ1 κ2 : ℝ, IsE nt c p q ν3 j1 ∧ IsE nt c p q ν3 j2 ∧
      0 < κ1 ∧ κ2 < 0 ∧ nt.A j1 = κ1 • (unitVec p - unitVec q) ∧
      nt.A j2 = κ2 • (unitVec p - unitVec q)
  · -- case A
    obtain ⟨j1, j2, κ1, κ2, hE1, hE2, hκ1, hκ2, hA1, hA2⟩ := hA
    have h12 : j1 ≠ j2 := by
      rintro rfl
      have e := congrFun (hA1.symm.trans hA2) p
      simp [unitVec, hpq, hpq.symm] at e
      linarith
    have R : RotData N0 c (unitVec p - unitVec q) ν3 Z (kap nt ν3) j1 j2 κ1 κ2
        (K3p nt c p q ν3) :=
      { hZ := hZ
        hZb := hZb
        hK := hK
        hK' := hK'
        hK0 := hK3p
        hpZ := fun hj => ((memZ j1).1 hj).2.1 ⟨hE1.1, κ1, hA1⟩
        hmZ := fun hj => ((memZ j2).1 hj).2.1 ⟨hE2.1, κ2, hA2⟩
        hpm := h12
        hAp := by rw [hN0, n0_A_E hE1]; exact hA1
        hAm := by rw [hN0, n0_A_E hE2]; exact hA2
        hlp := hκ1
        hlm := hκ2 }
    rw [rot_component R hex0]
    refine exit_outdead _ _ j2 fun k => ?_
    by_cases hk : k = c
    · subst hk; exact rot_one_W
    · rw [rot_W_other 1 k hk j2]
      exact n0_W_E hE2 hk
  by_cases hB : ∃ jp jm : Fin 7, ∃ lp lm : ℝ, ¬ IsE nt c p q ν3 jp ∧ ¬ IsE nt c p q ν3 jm ∧
      jp ≠ D.a ∧ jp ≠ D.b ∧ jm ≠ D.a ∧ jm ≠ D.b ∧ 0 < lp ∧ lm < 0 ∧
      N0.A jp = lp • (unitVec r - unitVec s) ∧ N0.A jm = lm • (unitVec r - unitVec s)
  · -- case B
    obtain ⟨jp, jm, lp, lm, hEp, hEm, hpa, hpb, hma, hmb, hlp, hlm, hAp, hAm⟩ := hB
    have hpm : jp ≠ jm := by
      rintro rfl
      have e := congrFun (hAp.symm.trans hAm) r
      simp [unitVec, hrs] at e
      linarith
    obtain ⟨a1, ha1⟩ : ∃ a1 : ℝ,
        a1 = nt.A D.a r + (nt.A D.a p + nt.A D.a q) * dlt p q r ν3 0 := ⟨_, rfl⟩
    obtain ⟨a2, ha2⟩ : ∃ a2 : ℝ,
        a2 = nt.A D.a s + (nt.A D.a p + nt.A D.a q) * (1 - 0 - dlt p q r ν3 0) := ⟨_, rfl⟩
    have hAa : N0.A D.a = a1 • unitVec r + a2 • unitVec s := by
      rw [hN0, n0_A_nE hEa, T0_form hpq hpr hps hqr hqs hrs, ha1, ha2]
    have hs0 : 0 < a1 + a2 := by
      have e := sum4' p q r s hpq hpr hps hqr hqs hrs (nt.A D.a)
      have hsa := D.hsa
      unfold ZNet.s at hsa
      rw [ha1, ha2]
      linarith
    have hAb : N0.A D.b = (-D.κ) • N0.A D.a := by
      rw [hN0, n0_A_nE hEb, n0_A_nE hEa, D.hAb, T0_smul]
    have hb0 : ∀ k, k ≠ c → ∀ j, j ≠ D.a → j ≠ D.b → j ≠ jp → j ≠ jm → N0.W k j = 0 := by
      intro k hk j h1 h2 h3 h4
      by_cases hE : IsE nt c p q ν3 j
      · exact n0_W_E hE hk
      · exfalso
        have hj := hV j hE h1 h2
        obtain ⟨l, hl⟩ : ∃ l : ℝ,
            l = nt.A j r + (nt.A j p + nt.A j q) * dlt p q r ν3 0 := ⟨_, rfl⟩
        rw [← hl] at hj
        have hl0 : l ≠ 0 := by rintro rfl; exact hnz j (by rw [hj, zero_smul])
        rcases lt_or_gt_of_ne hl0 with hneg | hpos
        · exact h4 (uniq_ray hdeg hAm hj (mul_pos_of_neg_of_neg hlm hneg)).symm
        · exact h3 (uniq_ray hdeg hAp hj (mul_pos hlp hpos)).symm
    have hca : N0.W c D.a = 0 := by rw [hN0, n0_W_c]; exact C.hWa
    have hcb : N0.W c D.b = 0 := by rw [hN0, n0_W_c]; exact C.hWb
    have hbase : ∀ x, N0.d n * relu (preact N0 n x) + N0.d m * relu (preact N0 m x) =
        max (x r) (x s) := n0_base D h hnm hnc hmc C hν hα
    by_cases hc1 : a1 / (a1 + a2) < 1
    · have R : RotData N0 c (unitVec r - unitVec s) ν3 Z (kap nt ν3) jp jm lp lm
          (K3p nt c p q ν3) :=
        { hZ := hZ, hZb := hZb, hK := hK, hK' := hK', hK0 := hK3p
          hpZ := notZ_of_nE jp hEp, hmZ := notZ_of_nE jm hEm, hpm := hpm
          hAp := hAp, hAm := hAm, hlp := hlp, hlm := hlm }
      have F : BForm N0 c r s D.a D.b jp jm D.κ lp lm :=
        { hAb := hAb, hAp := hAp, hAm := hAm, hb0 := hb0 }
      exact caseB_core hex0 R F hAa hnm hnc hmc hrs D.hab hpa.symm hma.symm hpb.symm hmb.symm
        (notZ_of_nE _ hEa) (notZ_of_nE _ hEb) hs0 D.hκ hca hcb hdn hdm hbase hc1
    · push_neg at hc1
      have ha1p : 0 < a1 := by
        rw [le_div_iff hs0, one_mul] at hc1
        linarith
      have R : RotData N0 c (unitVec s - unitVec r) ν3 Z (kap nt ν3) jm jp (-lm) (-lp)
          (K3p nt c p q ν3) :=
        { hZ := hZ, hZb := hZb, hK := hK, hK' := hK', hK0 := hK3p
          hpZ := notZ_of_nE jm hEm, hmZ := notZ_of_nE jp hEp, hpm := hpm.symm
          hAp := by rw [hAm, smul_flip]
          hAm := by rw [hAp, smul_flip]
          hlp := neg_pos.2 hlm
          hlm := neg_lt_zero.2 hlp }
      have F : BForm N0 c s r D.a D.b jm jp D.κ (-lm) (-lp) :=
        { hAb := hAb
          hAp := by rw [hAm, smul_flip]
          hAm := by rw [hAp, smul_flip]
          hb0 := fun k hk j h1 h2 h3 h4 => hb0 k hk j h1 h2 h4 h3 }
      have hAa' : N0.A D.a = a2 • unitVec s + a1 • unitVec r := by rw [hAa, add_comm]
      have hc1' : a2 / (a2 + a1) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      exact caseB_core hex0 R F hAa' hnm hnc hmc hrs.symm D.hab hma.symm hpa.symm hmb.symm
        hpb.symm (notZ_of_nE _ hEa) (notZ_of_nE _ hEb) (by linarith) D.hκ hca hcb hdn hdm
        (fun x => by rw [hbase x, max_comm]) hc1'
  · -- the counting contradiction
    exfalso
    have hrs_plane : ∀ j, IsE nt c p q ν3 j → ∀ κ : ℝ,
        nt.A j = κ • (unitVec r - unitVec s) → κ = 0 := by
      intro j hE κ hκ
      obtain ⟨-, l1, l2, hl⟩ := hE
      rw [hκ] at hl
      have ep := congrFun hl p
      have eq' := congrFun hl q
      have er := congrFun hl r
      simp [unitVec, hpq, hpq.symm, hpr, hpr.symm, hps, hps.symm, hqr, hqr.symm, hqs, hqs.symm,
        hrs, hrs.symm] at ep eq' er
      have hl2 : l2 = 0 := by
        have : l2 * (ν3 p + ν3 q) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hα
      subst hl2
      have hl1 : l1 = 0 := by linarith
      subst hl1
      simpa using er
    let U := Finset.univ.filter fun j => IsE nt c p q ν3 j ∧
      ∃ κ : ℝ, nt.A j = κ • (unitVec p - unitVec q)
    let Zp := Finset.univ.filter fun j => IsE nt c p q ν3 j ∧ ∃ κ : ℝ, 0 < κ ∧ nt.A j = κ • ν3
    let Zm := Finset.univ.filter fun j => IsE nt c p q ν3 j ∧ ∃ κ : ℝ, κ < 0 ∧ nt.A j = κ • ν3
    let V := Finset.univ.filter fun j => ¬ IsE nt c p q ν3 j ∧ j ≠ D.a ∧ j ≠ D.b
    have hE_A : ∀ j, IsE nt c p q ν3 j → N0.A j = nt.A j := fun j hE => by
      rw [hN0, n0_A_E hE]
    apply card_le_six (a := D.a) (b := D.b) (U := U) (Zp := Zp) (Zm := Zm) (V := V)
    · refine Finset.card_le_one.2 fun j hj j' hj' => ?_
      obtain ⟨hE, κ, hκ⟩ := (Finset.mem_filter.1 hj).2
      obtain ⟨hE', κ', hκ'⟩ := (Finset.mem_filter.1 hj').2
      have h1 : N0.A j = κ • (unitVec p - unitVec q) := by rw [hE_A j hE, hκ]
      have h2 : N0.A j' = κ' • (unitVec p - unitVec q) := by rw [hE_A j' hE', hκ']
      have hκ0 : κ ≠ 0 := by rintro rfl; exact hnz j (by rw [h1, zero_smul])
      have hκ0' : κ' ≠ 0 := by rintro rfl; exact hnz j' (by rw [h2, zero_smul])
      refine uniq_ray hdeg h1 h2 ?_
      rcases lt_or_gt_of_ne hκ0 with a1 | a1 <;> rcases lt_or_gt_of_ne hκ0' with a2 | a2
      · exact mul_pos_of_neg_of_neg a1 a2
      · exact absurd ⟨j', j, κ', κ, hE', hE, a2, a1, hκ', hκ⟩ hA
      · exact absurd ⟨j, j', κ, κ', hE, hE', a1, a2, hκ, hκ'⟩ hA
      · exact mul_pos a1 a2
    · refine Finset.card_le_one.2 fun j hj j' hj' => ?_
      obtain ⟨hE, κ, hκ0, hκ⟩ := (Finset.mem_filter.1 hj).2
      obtain ⟨hE', κ', hκ0', hκ'⟩ := (Finset.mem_filter.1 hj').2
      exact uniq_ray hdeg (by rw [hE_A j hE, hκ]) (by rw [hE_A j' hE', hκ'])
        (mul_pos hκ0 hκ0')
    · refine Finset.card_le_one.2 fun j hj j' hj' => ?_
      obtain ⟨hE, κ, hκ0, hκ⟩ := (Finset.mem_filter.1 hj).2
      obtain ⟨hE', κ', hκ0', hκ'⟩ := (Finset.mem_filter.1 hj').2
      exact uniq_ray hdeg (by rw [hE_A j hE, hκ]) (by rw [hE_A j' hE', hκ'])
        (mul_pos_of_neg_of_neg hκ0 hκ0')
    · refine Finset.card_le_one.2 fun j hj j' hj' => ?_
      obtain ⟨hE, ha, hb⟩ := (Finset.mem_filter.1 hj).2
      obtain ⟨hE', ha', hb'⟩ := (Finset.mem_filter.1 hj').2
      have h1 := hV j hE ha hb
      have h2 := hV j' hE' ha' hb'
      obtain ⟨l, hl⟩ : ∃ l : ℝ, l = nt.A j r + (nt.A j p + nt.A j q) * dlt p q r ν3 0 :=
        ⟨_, rfl⟩
      obtain ⟨l', hl'⟩ : ∃ l' : ℝ, l' = nt.A j' r + (nt.A j' p + nt.A j' q) * dlt p q r ν3 0 :=
        ⟨_, rfl⟩
      rw [← hl] at h1
      rw [← hl'] at h2
      have hl0 : l ≠ 0 := by rintro rfl; exact hnz j (by rw [h1, zero_smul])
      have hl0' : l' ≠ 0 := by rintro rfl; exact hnz j' (by rw [h2, zero_smul])
      refine uniq_ray hdeg h1 h2 ?_
      rcases lt_or_gt_of_ne hl0 with a1 | a1 <;> rcases lt_or_gt_of_ne hl0' with a2 | a2
      · exact mul_pos_of_neg_of_neg a1 a2
      · exact absurd ⟨j', j, l', l, hE', hE, ha', hb', ha, hb, a2, a1, h2, h1⟩ hB
      · exact absurd ⟨j, j', l, l', hE, hE', ha, hb, ha', hb', a1, a2, h1, h2⟩ hB
      · exact mul_pos a1 a2
    · intro j
      by_cases ha : j = D.a
      · exact Or.inl ha
      by_cases hb : j = D.b
      · exact Or.inr (Or.inl hb)
      by_cases hE : IsE nt c p q ν3 j
      · rcases hrows3 j hE.1 with ⟨κ, hκ⟩ | ⟨κ, hκ⟩ | ⟨κ, hκ⟩
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, hE, κ, hκ⟩)))
        · rcases lt_trichotomy κ 0 with h1 | h1 | h1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, hE, κ, h1, hκ⟩)))))
          · exfalso
            exact hnz j (by rw [hE_A j hE, hκ, h1, zero_smul])
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, hE, κ, h1, hκ⟩))))
        · exfalso
          have h0 := hrs_plane j hE κ hκ
          exact hnz j (by rw [hE_A j hE, hκ, h0, zero_smul])
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hE, ha, hb⟩)))))

end MaxCaterpillar.Fiber.WipZ5
