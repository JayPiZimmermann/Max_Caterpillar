import research.sN.wip_counts.twogate73.C2Rows

/-! # twogate73 / C2Rows2: two transversal rows without a separating crossing; `rows_cases`

* `e3_of` : a cross root and a second row meeting the free walls only at the root's crossing
  give case E3.
* `r0e3_of` : two transversal rows, neither a cross root, without separating crossings: their
  crossing sets coincide; one common crossing forces proportionality, so there are two
  complementary common crossings, and the ratios there have different absolute values.
* `rows_cases` : `MainRows ∨ R0E3 ∨ E1 ∨ E2a ∨ E2b ∨ E3`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)

variable {h₁ h₂ : ℕ}

theorem e3_of (nt : ZNet 4 h₁ h₂) {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s)
    {jr jo : Fin h₁} (hro : jr ≠ jo) (hT : OnlyT nt p q r s jr jo) (hsr : nt.s jr = 0)
    (hso : nt.s jo = 0) (hnFr : ¬ FM p q r s (nt.A jr)) (hnFo : ¬ FM p q r s (nt.A jo))
    {c1 d1 a1 b1 : Fin 4} (hct1 : CrossTuple p q r s c1 d1 a1 b1)
    (hrx : nt.A jr c1 * nt.A jr d1 < 0) (hsa : nt.A jr a1 = 0 ∧ nt.A jr b1 = 0)
    (hox : nt.A jo c1 * nt.A jo d1 < 0)
    (hpar : nt.A jr c1 * nt.A jo d1 = nt.A jr d1 * nt.A jo c1)
    (hsep : ¬ HasSepCross nt p q r s (nt.A jo) (nt.A jr))
    (hnp : ∀ lam : ℝ, nt.A jo ≠ lam • nt.A jr) :
    ∃ ρ : ℝ, E3Rows nt p q r s c1 d1 a1 b1 jr jo ρ := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd, hcov1⟩ :=
    crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct1
  have hc0 : nt.A jr c1 ≠ 0 := cross_ne_zero hrx
  have hoc : nt.A jo c1 ≠ 0 := cross_ne_zero hox
  have hsr1 : nt.A jr a1 + nt.A jr b1 + nt.A jr c1 + nt.A jr d1 = 0 := by
    rw [← sum_four hab hac had hbc hbd hcd hcov1 (nt.A jr)]
    exact hsr
  have hso1 : nt.A jo a1 + nt.A jo b1 + nt.A jo c1 + nt.A jo d1 = 0 := by
    rw [← sum_four hab hac had hbc hbd hcd hcov1 (nt.A jo)]
    exact hso
  have hrd : nt.A jr d1 = -nt.A jr c1 := by linarith [hsa.1, hsa.2]
  have hod : nt.A jo d1 = -nt.A jo c1 := by
    rw [hrd] at hpar
    have h1 : nt.A jr c1 * (nt.A jo d1 + nt.A jo c1) = 0 := by linarith
    have h2 := (mul_eq_zero.1 h1).resolve_left hc0
    linarith
  have hd0 : nt.A jr d1 ≠ 0 := by
    rw [hrd]
    exact neg_ne_zero.2 hc0
  have hgc : 0 ≤ nt.A jo a1 * nt.A jo d1 := by
    by_contra hneg
    push_neg at hneg
    apply hsep
    refine ⟨a1, d1, c1, b1, ct_swap1 hct1, ⟨?_, hneg⟩, ?_⟩
    · exact free_of_onlyT nt hpq hpr hps hqr hqs hrs (ct_swap1 hct1) hT
        (fun _ h => absurd h hd0) (fun h _ => absurd h (cross_ne_zero hneg))
    · rw [hsa.1, mul_zero]
      exact mul_ne_zero (cross_ne_zero hneg) hd0
  have hob : nt.A jo b1 = -nt.A jo a1 := by linarith
  have hoa : nt.A jo a1 ≠ 0 := by
    intro h0
    apply hnp (nt.A jo c1 / nt.A jr c1)
    refine smul_of_four hcov1 ?_ ?_ ?_ ?_
    · rw [h0, hsa.1, mul_zero]
    · rw [hob, h0, hsa.2]
      ring
    · exact (div_mul_cancel _ hc0).symm
    · rw [hod, hrd, mul_neg, div_mul_cancel _ hc0]
  have hac0 : nt.A jo a1 * nt.A jo c1 < 0 := by
    have h1 : nt.A jo a1 * nt.A jo c1 ≤ 0 := by
      rw [hod] at hgc
      linarith
    exact lt_of_le_of_ne h1 (mul_ne_zero hoa hoc)
  have hcc : 0 < nt.A jo c1 * nt.A jo c1 := mul_self_pos.2 hoc
  have hρ : 0 < -nt.A jo a1 / nt.A jo c1 := by
    have e : -nt.A jo a1 / nt.A jo c1 =
        -(nt.A jo a1 * nt.A jo c1) / (nt.A jo c1 * nt.A jo c1) := by
      field_simp
      ring
    rw [e]
    exact div_pos (by linarith) hcc
  refine ⟨-nt.A jo a1 / nt.A jo c1, hct1, ⟨hro, hT, hsr, hso, hnFr, hnFo⟩, hρ,
    ⟨nt.A jr c1, hc0, fun x => ?_⟩, ⟨nt.A jo c1, hoc, fun x => ?_⟩⟩
  · rw [lin_four hab hac had hbc hbd hcd hcov1, hsa.1, hsa.2, hrd]
    ring
  · rw [lin_four hab hac had hbc hbd hcd hcov1, hob, hod]
    field_simp
    ring

theorem r0e3_of (nt : ZNet 4 h₁ h₂) {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s)
    {jx jy : Fin h₁} (hxy : jx ≠ jy) (hT : OnlyT nt p q r s jx jy) (hsx : nt.s jx = 0)
    (hsy : nt.s jy = 0) (hnFx : ¬ FM p q r s (nt.A jx)) (hnFy : ¬ FM p q r s (nt.A jy))
    (hnp : ∀ lam : ℝ, nt.A jy ≠ lam • nt.A jx)
    (hsep1 : ¬ HasSepCross nt p q r s (nt.A jx) (nt.A jy))
    (hsep2 : ¬ HasSepCross nt p q r s (nt.A jy) (nt.A jx))
    {c1 d1 a1 b1 : Fin 4} (hct1 : CrossTuple p q r s c1 d1 a1 b1)
    (hf1 : FreePair nt a1 b1 c1 d1) (hx1 : nt.A jx c1 * nt.A jx d1 < 0)
    (hpar1 : nt.A jx c1 * nt.A jy d1 = nt.A jx d1 * nt.A jy c1)
    (hy1 : nt.A jy c1 * nt.A jy d1 < 0)
    (hsa : ¬ (nt.A jx a1 = 0 ∧ nt.A jx b1 = 0)) (hsb : ¬ (nt.A jy a1 = 0 ∧ nt.A jy b1 = 0)) :
    R0E3 nt p q r s := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd, hcov1⟩ :=
    crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct1
  have hsx1 : nt.A jx a1 + nt.A jx b1 + nt.A jx c1 + nt.A jx d1 = 0 := by
    rw [← sum_four hab hac had hbc hbd hcd hcov1 (nt.A jx)]
    exact hsx
  have hsy1 : nt.A jy a1 + nt.A jy b1 + nt.A jy c1 + nt.A jy d1 = 0 := by
    rw [← sum_four hab hac had hbc hbd hcd hcov1 (nt.A jy)]
    exact hsy
  have hxc : nt.A jx c1 ≠ 0 := cross_ne_zero hx1
  have hxd : nt.A jx d1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hx1
    exact lt_irrefl _ hx1
  have hyc : nt.A jy c1 ≠ 0 := cross_ne_zero hy1
  have hyd : nt.A jy d1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hy1
    exact lt_irrefl _ hy1
  have hf2 : FreePair nt c1 d1 a1 b1 :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs (ct_swap12 hct1) hT
      (fun h1 h2 => absurd ⟨h1, h2⟩ hsa) (fun h1 h2 => absurd ⟨h1, h2⟩ hsb)
  have hf3 : FreePair nt a1 d1 c1 b1 :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs (ct_swap2 hct1) hT
      (fun h _ => absurd h hxc) (fun h _ => absurd h hyc)
  have hf4 : FreePair nt c1 b1 a1 d1 :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs (ct_swap1 hct1) hT
      (fun _ h => absurd h hxd) (fun _ h => absurd h hyd)
  -- proportionality is excluded
  have hprop : nt.A jx c1 * nt.A jy a1 ≠ nt.A jx a1 * nt.A jy c1 := by
    intro h
    apply hnp (nt.A jy c1 / nt.A jx c1)
    refine smul_of_four hcov1 ?_ ?_ ?_ ?_
    · rw [div_mul_eq_mul_div, eq_div_iff hxc]
      linear_combination h
    · rw [div_mul_eq_mul_div, eq_div_iff hxc]
      linear_combination nt.A jx c1 * hsy1 - nt.A jy c1 * hsx1 - h - hpar1
    · exact (div_mul_cancel _ hxc).symm
    · rw [div_mul_eq_mul_div, eq_div_iff hxc]
      linear_combination hpar1
  have hA3 : 0 ≤ nt.A jx c1 * nt.A jx b1 := by
    by_contra hneg
    push_neg at hneg
    have hp3 : nt.A jx c1 * nt.A jy b1 = nt.A jx b1 * nt.A jy c1 := by
      by_contra hne
      exact hsep1 ⟨c1, b1, a1, d1, ct_swap2 hct1, ⟨hf3, hneg⟩, hne⟩
    apply hprop
    linear_combination nt.A jx c1 * hsy1 - nt.A jy c1 * hsx1 - hp3 - hpar1
  have hA4 : 0 ≤ nt.A jx a1 * nt.A jx d1 := by
    by_contra hneg
    push_neg at hneg
    have hp4 : nt.A jx a1 * nt.A jy d1 = nt.A jx d1 * nt.A jy a1 := by
      by_contra hne
      exact hsep1 ⟨a1, d1, c1, b1, ct_swap1 hct1, ⟨hf4, hneg⟩, hne⟩
    apply hprop
    have h1 : nt.A jx d1 * (nt.A jx c1 * nt.A jy a1 - nt.A jx a1 * nt.A jy c1) = 0 := by
      linear_combination (-nt.A jx c1) * hp4 + nt.A jx a1 * hpar1
    have h2 := (mul_eq_zero.1 h1).resolve_left hxd
    linarith
  have hB3 : 0 ≤ nt.A jy c1 * nt.A jy b1 := by
    by_contra hneg
    push_neg at hneg
    have hp3 : nt.A jy c1 * nt.A jx b1 = nt.A jy b1 * nt.A jx c1 := by
      by_contra hne
      exact hsep2 ⟨c1, b1, a1, d1, ct_swap2 hct1, ⟨hf3, hneg⟩, hne⟩
    apply hprop
    linear_combination nt.A jx c1 * hsy1 - nt.A jy c1 * hsx1 + hp3 - hpar1
  have hB4 : 0 ≤ nt.A jy a1 * nt.A jy d1 := by
    by_contra hneg
    push_neg at hneg
    have hp4 : nt.A jy a1 * nt.A jx d1 = nt.A jy d1 * nt.A jx a1 := by
      by_contra hne
      exact hsep2 ⟨a1, d1, c1, b1, ct_swap1 hct1, ⟨hf4, hneg⟩, hne⟩
    apply hprop
    have h1 : nt.A jx d1 * (nt.A jx c1 * nt.A jy a1 - nt.A jx a1 * nt.A jy c1) = 0 := by
      linear_combination nt.A jx c1 * hp4 + nt.A jx a1 * hpar1
    have h2 := (mul_eq_zero.1 h1).resolve_left hxd
    linarith
  by_cases hA2 : nt.A jx a1 * nt.A jx b1 < 0
  · have hpar2 : nt.A jx a1 * nt.A jy b1 = nt.A jx b1 * nt.A jy a1 := by
      by_contra hne
      exact hsep1 ⟨a1, b1, c1, d1, ct_swap12 hct1, ⟨hf2, hA2⟩, hne⟩
    refine ⟨jx, jy, ⟨hxy, hT, hsx, hsy, hnFx, hnFy⟩, c1, d1, a1, b1, a1, b1, c1, d1, hct1, hf1,
      ct_swap12 hct1, hf2, hx1, hA2, hpar1, hpar2, ?_⟩
    intro habs
    have hsq : (nt.A jx c1 * nt.A jy a1) * (nt.A jx c1 * nt.A jy a1) =
        (nt.A jx a1 * nt.A jy c1) * (nt.A jx a1 * nt.A jy c1) := by
      have h1 : |nt.A jx c1 * nt.A jy a1| = |nt.A jx a1 * nt.A jy c1| := by
        rw [abs_mul, abs_mul]
        exact habs
      rw [← abs_mul_abs_self (nt.A jx c1 * nt.A jy a1), h1, abs_mul_abs_self]
    have hfac : (nt.A jx c1 * nt.A jy a1 - nt.A jx a1 * nt.A jy c1) *
        (nt.A jx c1 * nt.A jy a1 + nt.A jx a1 * nt.A jy c1) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.1 hfac with h | h
    · exact hprop (by linarith)
    · have hneg' : nt.A jx c1 * nt.A jy a1 = -(nt.A jx a1 * nt.A jy c1) := by linarith
      have hxa : nt.A jx a1 ≠ 0 := cross_ne_zero hA2
      have h1 : nt.A jx a1 * (nt.A jx c1 * nt.A jy b1 + nt.A jx b1 * nt.A jy c1) = 0 := by
        linear_combination nt.A jx c1 * hpar2 + nt.A jx b1 * hneg'
      have h2 : nt.A jx c1 * nt.A jy b1 = -(nt.A jx b1 * nt.A jy c1) := by
        have := (mul_eq_zero.1 h1).resolve_left hxa
        linarith
      have h3 : (nt.A jy c1 * nt.A jy b1) * (nt.A jx c1 * nt.A jx c1) =
          -(nt.A jy c1 * nt.A jy c1) * (nt.A jx c1 * nt.A jx b1) := by
        linear_combination nt.A jy c1 * nt.A jx c1 * h2
      have h4 : 0 ≤ (nt.A jy c1 * nt.A jy b1) * (nt.A jx c1 * nt.A jx c1) :=
        mul_nonneg hB3 (mul_self_nonneg _)
      have hyy : 0 < nt.A jy c1 * nt.A jy c1 := mul_self_pos.2 hyc
      have h6 : nt.A jx c1 * nt.A jx b1 ≤ 0 := by
        by_contra hpos
        push_neg at hpos
        have := mul_pos hyy hpos
        linarith
      have h5 : nt.A jx c1 * nt.A jx b1 = 0 := le_antisymm h6 hA3
      have hb0 : nt.A jx b1 = 0 := (mul_eq_zero.1 h5).resolve_left hxc
      rw [hb0, mul_zero] at hA2
      exact lt_irrefl _ hA2
  · push_neg at hA2
    exfalso
    by_cases hB2 : nt.A jy a1 * nt.A jy b1 < 0
    · have hp2 : nt.A jy a1 * nt.A jx b1 = nt.A jy b1 * nt.A jx a1 := by
        by_contra hne
        exact hsep2 ⟨a1, b1, c1, d1, ct_swap12 hct1, ⟨hf2, hB2⟩, hne⟩
      have hya : nt.A jy a1 ≠ 0 := cross_ne_zero hB2
      have hyb : nt.A jy b1 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hB2
        exact lt_irrefl _ hB2
      have h1 : (nt.A jy a1 * nt.A jy b1) * (nt.A jx a1 * nt.A jx b1) =
          (nt.A jy a1 * nt.A jx b1) * (nt.A jy a1 * nt.A jx b1) := by
        linear_combination (-(nt.A jy a1 * nt.A jx b1)) * hp2
      have h2 : (nt.A jy a1 * nt.A jy b1) * (nt.A jx a1 * nt.A jx b1) ≤ 0 :=
        mul_nonpos_iff.2 (Or.inr ⟨hB2.le, hA2⟩)
      have h3 : nt.A jy a1 * nt.A jx b1 = 0 := by
        have h4 := mul_self_nonneg (nt.A jy a1 * nt.A jx b1)
        exact mul_self_eq_zero.1 (le_antisymm (by linarith) h4)
      have hxb : nt.A jx b1 = 0 := (mul_eq_zero.1 h3).resolve_left hya
      rw [hxb, mul_zero] at hp2
      have hxa : nt.A jx a1 = 0 := (mul_eq_zero.1 hp2.symm).resolve_left hyb
      exact hsa ⟨hxa, hxb⟩
    · push_neg at hB2
      apply hprop
      -- each of the two rows crosses only the wall `W1`
      have hxab : nt.A jx a1 * nt.A jx b1 = 0 := by
        refine le_antisymm ?_ hA2
        by_contra hpos
        push_neg at hpos
        have h0 := mul_nonneg hA3 hA4
        have : (nt.A jx a1 * nt.A jx b1) * (nt.A jx c1 * nt.A jx d1) < 0 :=
          mul_neg_of_pos_of_neg hpos hx1
        nlinarith
      have hyab : nt.A jy a1 * nt.A jy b1 = 0 := by
        refine le_antisymm ?_ hB2
        by_contra hpos
        push_neg at hpos
        have h0 := mul_nonneg hB3 hB4
        have : (nt.A jy a1 * nt.A jy b1) * (nt.A jy c1 * nt.A jy d1) < 0 :=
          mul_neg_of_pos_of_neg hpos hy1
        nlinarith
      have hstar : nt.A jx c1 * nt.A jy a1 - nt.A jx a1 * nt.A jy c1 =
          -(nt.A jx c1 * nt.A jy b1 - nt.A jx b1 * nt.A jy c1) := by
        linear_combination nt.A jx c1 * hsy1 - nt.A jy c1 * hsx1 - hpar1
      rcases mul_eq_zero.1 hxab with hxa | hxb <;> rcases mul_eq_zero.1 hyab with hya | hyb
      · rw [hxa, hya]
        ring
      · -- `x_a = 0`, `y_b = 0`
        rw [hxa, hyb] at hstar
        have e1 : nt.A jx c1 * nt.A jy a1 = nt.A jy c1 * nt.A jx b1 := by linarith
        have e2 : (nt.A jy a1 * nt.A jy d1) * (nt.A jx c1 * nt.A jx c1) =
            (nt.A jy c1 * nt.A jy c1) * (nt.A jx b1 * nt.A jx d1) := by
          linear_combination (nt.A jx c1 * nt.A jy d1) * e1 + (nt.A jy c1 * nt.A jx b1) * hpar1
        have hyy : 0 < nt.A jy c1 * nt.A jy c1 := mul_self_pos.2 hyc
        have e3 : 0 ≤ nt.A jx b1 * nt.A jx d1 := by
          by_contra hneg
          push_neg at hneg
          have h0 := mul_nonneg hB4 (mul_self_nonneg (nt.A jx c1))
          have := mul_neg_of_pos_of_neg hyy hneg
          linarith
        have e4 : nt.A jx b1 = 0 := by
          have h0 := mul_nonneg hA3 e3
          have e5 : (nt.A jx c1 * nt.A jx b1) * (nt.A jx b1 * nt.A jx d1) =
              (nt.A jx b1 * nt.A jx b1) * (nt.A jx c1 * nt.A jx d1) := by ring
          have h6 : nt.A jx b1 * nt.A jx b1 ≤ 0 := by
            by_contra hpos
            push_neg at hpos
            have := mul_neg_of_pos_of_neg hpos hx1
            linarith
          exact mul_self_eq_zero.1 (le_antisymm h6 (mul_self_nonneg _))
        rw [e1, e4, hxa]
        ring
      · -- `x_b = 0`, `y_a = 0`
        rw [hxb, hya] at hstar
        have e1 : nt.A jx a1 * nt.A jy c1 = nt.A jx c1 * nt.A jy b1 := by linarith
        have e2 : (nt.A jy c1 * nt.A jy b1) * (nt.A jx c1 * nt.A jx c1) =
            (nt.A jy c1 * nt.A jy c1) * (nt.A jx c1 * nt.A jx a1) := by
          linear_combination (-(nt.A jy c1 * nt.A jx c1)) * e1
        have hyy : 0 < nt.A jy c1 * nt.A jy c1 := mul_self_pos.2 hyc
        have e3 : 0 ≤ nt.A jx c1 * nt.A jx a1 := by
          by_contra hneg
          push_neg at hneg
          have h0 := mul_nonneg hB3 (mul_self_nonneg (nt.A jx c1))
          have := mul_neg_of_pos_of_neg hyy hneg
          linarith
        have e4 : nt.A jx a1 = 0 := by
          have h0 := mul_nonneg e3 hA4
          have e5 : (nt.A jx c1 * nt.A jx a1) * (nt.A jx a1 * nt.A jx d1) =
              (nt.A jx a1 * nt.A jx a1) * (nt.A jx c1 * nt.A jx d1) := by ring
          have h6 : nt.A jx a1 * nt.A jx a1 ≤ 0 := by
            by_contra hpos
            push_neg at hpos
            have := mul_neg_of_pos_of_neg hpos hx1
            linarith
          exact mul_self_eq_zero.1 (le_antisymm h6 (mul_self_nonneg _))
        rw [e4, hya]
        ring
      · rw [hxb, hyb] at hstar
        linarith

theorem case_ii (nt : ZNet 4 h₁ h₂) {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s)
    (h3 : ∀ x y w : Fin h₁, x ≠ y → x ≠ w → y ≠ w → nt.s x = 0 → nt.s y = 0 → nt.s w = 0 →
      ¬ FM p q r s (nt.A x) → ¬ FM p q r s (nt.A y) → ¬ FM p q r s (nt.A w) → False)
    {jx jy : Fin h₁} (hxy : jx ≠ jy) (hsx : nt.s jx = 0) (hsy : nt.s jy = 0)
    (hnFx : ¬ FM p q r s (nt.A jx)) (hnFy : ¬ FM p q r s (nt.A jy))
    (hnp : ∀ lam : ℝ, nt.A jy ≠ lam • nt.A jx)
    (hsep1 : ¬ HasSepCross nt p q r s (nt.A jx) (nt.A jy))
    (hsep2 : ¬ HasSepCross nt p q r s (nt.A jy) (nt.A jx))
    (hfx : HasFreeCross nt p q r s (nt.A jx)) :
    R0E3 nt p q r s ∨
      ∃ (i j i' j' : Fin 4) (ja jb : Fin h₁) (ρ : ℝ), E3Rows nt p q r s i j i' j' ja jb ρ := by
  obtain ⟨c1, d1, a1, b1, hct1, hf1, hx1⟩ := hfx
  obtain ⟨hab, hac, had, hbc, hbd, hcd, hcov1⟩ :=
    crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct1
  have hxc : nt.A jx c1 ≠ 0 := cross_ne_zero hx1
  have hT : OnlyT nt p q r s jx jy := by
    intro i hsi hFi
    by_contra hne
    push_neg at hne
    exact h3 jx jy i hxy (Ne.symm hne.1) (Ne.symm hne.2) hsx hsy hsi hnFx hnFy hFi
  have hpar1 : nt.A jx c1 * nt.A jy d1 = nt.A jx d1 * nt.A jy c1 := by
    by_contra hne
    exact hsep1 ⟨c1, d1, a1, b1, hct1, ⟨hf1, hx1⟩, hne⟩
  have hsy1 : nt.A jy a1 + nt.A jy b1 + nt.A jy c1 + nt.A jy d1 = 0 := by
    rw [← sum_four hab hac had hbc hbd hcd hcov1 (nt.A jy)]
    exact hsy
  have hyc : nt.A jy c1 ≠ 0 := by
    intro h0
    have hyd : nt.A jy d1 = 0 := by
      rw [h0, mul_zero] at hpar1
      exact (mul_eq_zero.1 hpar1).resolve_left hxc
    have hab' := hf1 jy hsy h0 hyd
    apply hnFy
    refine zero_fm fun i => ?_
    rcases hcov1 i with rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · exact h0
    · exact hyd
  have hy1 : nt.A jy c1 * nt.A jy d1 < 0 := by
    have e : (nt.A jx c1 * nt.A jx c1) * (nt.A jy c1 * nt.A jy d1) =
        (nt.A jy c1 * nt.A jy c1) * (nt.A jx c1 * nt.A jx d1) := by
      linear_combination (nt.A jx c1 * nt.A jy c1) * hpar1
    have hxx : 0 < nt.A jx c1 * nt.A jx c1 := mul_self_pos.2 hxc
    have hyy : 0 < nt.A jy c1 * nt.A jy c1 := mul_self_pos.2 hyc
    by_contra hnn
    push_neg at hnn
    have h1 := mul_nonneg hxx.le hnn
    have h2 := mul_neg_of_pos_of_neg hyy hx1
    linarith
  by_cases hsa : nt.A jx a1 = 0 ∧ nt.A jx b1 = 0
  · right
    obtain ⟨ρ, h⟩ := e3_of nt hpq hpr hps hqr hqs hrs hcov hxy hT hsx hsy hnFx hnFy hct1 hx1 hsa
      hy1 hpar1 hsep2 hnp
    exact ⟨_, _, _, _, _, _, ρ, h⟩
  by_cases hsb : nt.A jy a1 = 0 ∧ nt.A jy b1 = 0
  · right
    have hnp' : ∀ lam : ℝ, nt.A jx ≠ lam • nt.A jy := by
      intro lam h
      have hl : lam ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at h
        exact hnFx (zero_fm fun i => by rw [h]; rfl)
      apply hnp lam⁻¹
      rw [h, smul_smul, inv_mul_cancel hl, one_smul]
    obtain ⟨ρ, h⟩ := e3_of nt hpq hpr hps hqr hqs hrs hcov hxy.symm
      (fun i hsi hFi => (hT i hsi hFi).symm) hsy hsx hnFy hnFx hct1 hy1 hsb hx1
      (by linarith) hsep1 hnp'
    exact ⟨_, _, _, _, _, _, ρ, h⟩
  · left
    exact r0e3_of nt hpq hpr hps hqr hqs hrs hcov hxy hT hsx hsy hnFx hnFy hnp hsep1 hsep2 hct1
      hf1 hx1 hpar1 hy1 hsa hsb

/-- **The zero-sum row configurations.** -/
theorem rows_cases (nt : ZNet 4 h₁ h₂) {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {j0 k0 : Fin h₁} {ca cb : ℝ}
    (hjk : j0 ≠ k0)
    (hj0 : ∀ i, nt.A j0 i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0))
    (hk0 : ∀ i, nt.A k0 i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0))
    (hz : (Finset.univ.filter fun j => nt.s j = 0).card ≤ 4) :
    MainRows nt p q r s ∨ R0E3 nt p q r s ∨
    (∃ (i j i' j' : Fin 4) (ja jb : Fin h₁), E1Rows nt p q r s i j i' j' ja jb) ∨
    (∃ (i j i' j' : Fin 4) (ja jb : Fin h₁) (θ : ℝ), E2aRows nt p q r s i j i' j' ja jb θ) ∨
    (∃ (i j i' j' : Fin 4) (ja jb : Fin h₁) (θ : ℝ), E2bRows nt p q r s i j i' j' ja jb θ) ∨
    (∃ (i j i' j' : Fin 4) (ja jb : Fin h₁) (ρ : ℝ), E3Rows nt p q r s i j i' j' ja jb ρ) := by
  have hcov := WipNormal73z2.R1S73.cover4 p q r s hpq hpr hps hqr hqs hrs
  have hs0 : nt.s j0 = 0 := pairRow_sum hj0
  have hs1 : nt.s k0 = 0 := pairRow_sum hk0
  have hF0 : FM p q r s (nt.A j0) := ⟨ca, Or.inl hj0⟩
  have hF1 : FM p q r s (nt.A k0) := ⟨cb, Or.inr hk0⟩
  have h3 := three_T nt hjk hs0 hs1 hF0 hF1 hz
  by_cases hM : MainRows nt p q r s
  · exact Or.inl hM
  by_cases h1 : ∀ j, nt.s j = 0 → ¬ FM p q r s (nt.A j) → HasFreeCross nt p q r s (nt.A j)
  · have h2 : ¬ (∀ j j', nt.s j = 0 → nt.s j' = 0 → j ≠ j' → ¬ FM p q r s (nt.A j) →
        ¬ FM p q r s (nt.A j') → (∀ lam : ℝ, nt.A j' ≠ lam • nt.A j) →
        HasSepCross nt p q r s (nt.A j) (nt.A j') ∨
          HasSepCross nt p q r s (nt.A j') (nt.A j)) := fun h2 => hM ⟨h1, h2⟩
    push_neg at h2
    obtain ⟨jx, jy, hsx, hsy, hxy, hnFx, hnFy, hnp, hns1, hns2⟩ := h2
    rcases case_ii nt hpq hpr hps hqr hqs hrs hcov h3 hxy hsx hsy hnFx hnFy hnp hns1 hns2
      (h1 jx hsx hnFx) with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · push_neg at h1
    obtain ⟨jx, hsx, hnFx, hno⟩ := h1
    rcases case_i nt hpq hpr hps hqr hqs hrs hcov h3 hsx hnFx hno with h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

end MaxCaterpillar.Fiber.WipTwoGate73
