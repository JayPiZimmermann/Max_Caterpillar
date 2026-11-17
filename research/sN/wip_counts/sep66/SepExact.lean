import research.sN.wip_counts.sep66.SepForms
import MaxCaterpillar.Fiber.Count65.SectorSeparation.PairedReconstruction

/-! # Exact networks whose first matrix lies in a cone

* `inX_of_coneS`, `inX_of_coneSN`, `inX_of_coneF`: an exact network (any second width)
  whose first matrix lies in the star, star-nonroot or fork cone is star, star-nonroot or
  fork (it cannot be paired or mixed, and the five forms are exhaustive).
* `inPM_of_coneM`, `inPM_of_coneP`: the mixed cone and the library's closed paired wedge
  only contain paired or mixed exact networks (the mixed cone's boundary `t = 0` is the
  paired wall, its boundary `t = ∞` is excluded by first-row irredundancy).
* membership of the five forms in the permuted cones.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace MaxCaterpillar.Fiber.WipSep66

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Count65

variable {h₂ : ℕ}

/-! ## Permuting rows and inputs -/

def permNet (net : Network 4 6 h₂) (p : Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 4)) :
    Network 4 6 h₂ :=
  permuteInputs (permuteHidden net p (Equiv.refl _)) q

theorem permNet_W₁ (net : Network 4 6 h₂) (p : Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 4))
    (j : Fin 6) (i : Fin 4) : (permNet net p q).W₁ j i = net.W₁ (p j) (q i) := rfl

theorem permNet_exact (net : Network 4 6 h₂) (hnet : ∀ x, net.eval x = Maximum 4 x)
    (p : Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 4)) :
    ∀ x, (permNet net p q).eval x = Maximum 4 x := by
  intro x
  rw [permNet, permuteInputs_eval, permuteHidden_eval, hnet, maximum_permute]

theorem SP_permNet (net : Network 4 6 h₂) (p : Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 4)) :
    SP net.W₁ (permNet net p q).W₁ :=
  ⟨fun _ => 1, fun _ => one_pos, p.symm, q.symm, fun j i => by
    rw [permNet_W₁, p.apply_symm_apply, q.apply_symm_apply, one_mul]⟩

theorem rows_ne_of_exact (net : Network 4 6 h₂) (hnet : ∀ x, net.eval x = Maximum 4 x) :
    ∀ j, net.W₁ j ≠ 0 := by
  intro j hz
  obtain ⟨i, hi⟩ := net.first_row_ne_zero_of_max4_six hnet j
  exact hi (congrFun hz i)

/-! ## Exact networks in the cones -/

theorem inX_of_coneS (net : Network 4 6 h₂) (hnet : ∀ x, net.eval x = Maximum 4 x)
    (h : ConeS net.W₁) : InX net := by
  have hne := rows_ne_of_exact net hnet
  apply inX_of_not_PM net hnet
  · intro hP
    exact coneS_not_NP2 h hne hP.np2
  · intro hM
    exact coneS_not_R21 h hM.r21

theorem inX_of_coneSN (net : Network 4 6 h₂) (hnet : ∀ x, net.eval x = Maximum 4 x)
    (h : ConeSN net.W₁) : InX net := by
  have hne := rows_ne_of_exact net hnet
  apply inX_of_not_PM net hnet
  · intro hP
    exact coneSN_not_NP2 h hne hP.np2
  · intro hM
    by_cases hz : net.W₁ 3 0 = 0 ∨ net.W₁ 3 1 = 0 ∨ net.W₁ 3 3 = 0
    · exact coneSN_not_R21 h hz hM.r21
    · push_neg at hz
      exact hM.not_colProp (coneSN_colProp h hne hz.1 hz.2.1 hz.2.2)

theorem inX_of_coneF (net : Network 4 6 h₂) (hnet : ∀ x, net.eval x = Maximum 4 x)
    (h : ConeF net.W₁) : InX net := by
  have hne := rows_ne_of_exact net hnet
  apply inX_of_not_PM net hnet
  · intro hP
    exact coneF_not_NP2 h hne hP.np2
  · intro hM
    exact coneF_not_R21 h hM.r21

theorem inPM_of_coneM (net : Network 4 6 h₂) (hnet : ∀ x, net.eval x = Maximum 4 x)
    (h : ConeM net.W₁) : InPM net := by
  have hne := rows_ne_of_exact net hnet
  obtain ⟨p0, p1, p2, p4, p5, p3⟩ := coneM_pos h hne
  have e := coneM_ent h
  rcases lt_or_eq_of_le h.2.2.2.1 with hu | hu
  · rcases lt_or_eq_of_le h.2.2.2.2.1 with hv | hv
    · right
      let c : Fin 6 → ℝ :=
        ![net.W₁ 0 0, net.W₁ 1 1, net.W₁ 2 3, net.W₁ 3 2, net.W₁ 4 2, -net.W₁ 5 2]
      refine ⟨net.W₁ 3 0 / net.W₁ 3 2, div_pos hu hv, c, ?_, Equiv.refl _, Equiv.refl _, ?_⟩
      · refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_
        · exact p0
        · exact p1
        · exact p2
        · exact hv
        · exact p4
        · show 0 < -net.W₁ 5 2; linarith
      · intro j i
        simp only [Equiv.refl_apply]
        have hsc := congrFun (congrFun (scaled_tplM c (net.W₁ 3 0 / net.W₁ 3 2)) j) i
        rw [mixed_eq_tplM, hsc, e j i]
        have h3 : c 3 * (net.W₁ 3 0 / net.W₁ 3 2) = net.W₁ 3 0 := by
          show net.W₁ 3 2 * (net.W₁ 3 0 / net.W₁ 3 2) = net.W₁ 3 0
          field_simp
          ring
        rw [h3]
        rfl
    · exfalso
      have hprop : net.W₁ 3 = (net.W₁ 3 0 / net.W₁ 0 0) • net.W₁ 0 := by
        funext i
        rw [Pi.smul_apply, smul_eq_mul, e 3 i, e 0 i]
        revert i
        refine fin4_forall ?_ ?_ ?_ ?_
        · show net.W₁ 3 0 = net.W₁ 3 0 / net.W₁ 0 0 * net.W₁ 0 0
          field_simp
        · show -(net.W₁ 3 0 + net.W₁ 3 2) = net.W₁ 3 0 / net.W₁ 0 0 * -net.W₁ 0 0
          rw [← hv]
          field_simp
        · show net.W₁ 3 2 = net.W₁ 3 0 / net.W₁ 0 0 * 0
          rw [← hv]
          ring
        · show (0 : ℝ) = net.W₁ 3 0 / net.W₁ 0 0 * 0
          ring
      exact net.first_rows_not_pos_proportional_of_max4_six hnet (j := 3) (k := 0)
        (by decide) (div_pos hu p0) hprop
  · left
    exact pairedForm_of_np2 net hnet (coneM_np2_of_wall h hne hu.symm)

theorem inPM_of_coneP (net : Network 4 6 h₂) (hnet : ∀ x, net.eval x = Maximum 4 x)
    (h : SectorSeparation.PairedClosedRows net.W₁) : InPM net := by
  left
  obtain ⟨a, b, c, d, hd, s, hs, hA⟩ := SectorSeparation.labeled_of_pairedClosedRows net.W₁
    (rows_ne_of_exact net hnet)
    (fun j k hjk t ht => net.first_rows_not_pos_proportional_of_max4_six hnet hjk ht) h
  exact ⟨a, b, c, d, hd, s, hs, Equiv.refl _, Equiv.refl _, fun j i => by
    rw [hA]; rfl⟩

/-! ## The forms lie in permuted cones -/

theorem coneS_of_starForm (net : Network 4 6 h₂) (h : StarForm net) :
    ∃ p q, ConeS (permNet net p q).W₁ := by
  obtain ⟨r, hr, hr1, s, hs, p, q, hW⟩ := h
  refine ⟨p.symm, q.symm, ?_⟩
  have hB : (permNet net p.symm q.symm).W₁ =
      fun j i => (fun j => s (p.symm j)) j * tplS 1 1 1 1 r 1 1 j i := by
    funext j i
    rw [permNet_W₁, hW, p.apply_symm_apply, q.apply_symm_apply, star_eq_tplS]
  rw [hB, scaled_tplS]
  exact coneS_tpl _ _ _ _ _ _ _ (hs _).le (hs _).le (hs _).le (mul_nonneg (hs _).le hr.le)
    (mul_le_of_le_one_right (hs _).le hr1) (hs _).le (hs _).le

theorem coneM_of_mixedForm (net : Network 4 6 h₂) (h : MixedForm net) :
    ∃ p q, ConeM (permNet net p q).W₁ := by
  obtain ⟨t, ht, s, hs, p, q, hW⟩ := h
  refine ⟨p.symm, q.symm, ?_⟩
  have hB : (permNet net p.symm q.symm).W₁ =
      fun j i => (fun j => s (p.symm j)) j * tplM 1 1 1 t 1 1 1 j i := by
    funext j i
    rw [permNet_W₁, hW, p.apply_symm_apply, q.apply_symm_apply, mixed_eq_tplM]
  rw [hB, scaled_tplM]
  exact coneM_tpl _ _ _ _ _ _ _ (hs _).le (hs _).le (hs _).le (mul_nonneg (hs _).le ht.le)
    (hs _).le (hs _).le (hs _).le

theorem coneSN_of_snForm (net : Network 4 6 h₂) (h : SNForm net) :
    ∃ p q, ConeSN (permNet net p q).W₁ := by
  obtain ⟨a, b, c, _, _, _, habc, s, hs, p, q, hW⟩ := h
  refine ⟨p.symm, q.symm, ?_⟩
  have hB : (permNet net p.symm q.symm).W₁ =
      fun j i => (fun j => s (p.symm j)) j * tplSN 1 1 1 a b c 1 1 j i := by
    funext j i
    rw [permNet_W₁, hW, p.apply_symm_apply, q.apply_symm_apply, snTemplate_eq a b c habc]
  rw [hB, scaled_tplSN]
  exact coneSN_tpl _ _ _ _ _ _ _ _ (hs _).le (hs _).le (hs _).le
    (by linear_combination (s (p.symm 3)) * habc) (hs _).le (hs _).le

theorem coneF_of_forkForm (net : Network 4 6 h₂) (h : ForkForm net) :
    ∃ p q, ConeF (permNet net p q).W₁ := by
  obtain ⟨α, β, κ, hα, hβ, hαβ, hκ, _, s, hs, p, q, hW⟩ := h
  have hακ : α ≤ κ := le_trans (le_max_left _ _) hκ
  have hβκ : β ≤ κ := le_trans (le_max_right _ _) hκ
  refine ⟨p.symm, q.symm, ?_⟩
  have hB : (permNet net p.symm q.symm).W₁ =
      fun j i => (fun j => s (p.symm j)) j * tplF 1 1 α β α β κ 1 1 j i := by
    funext j i
    rw [permNet_W₁, hW, p.apply_symm_apply, q.apply_symm_apply, forkTemplate_eq α β κ hαβ]
  rw [hB, scaled_tplF]
  have h3 := hs (p.symm 3)
  exact coneF_tpl _ _ _ _ _ _ _ _ _ (hs _).le (hs _).le (mul_nonneg (hs _).le hα.le)
    (mul_nonneg (hs _).le hβ.le) (mul_nonneg h3.le hα.le) (mul_nonneg h3.le hβ.le)
    (mul_le_mul_of_nonneg_left hακ h3.le) (mul_le_mul_of_nonneg_left hβκ h3.le) (by ring)
    (hs _).le (hs _).le

theorem coneP_of_pairedForm (net : Network 4 6 h₂) (h : PairedForm net) :
    ∃ p q, SectorSeparation.PairedClosedRows (permNet net p q).W₁ := by
  obtain ⟨a, b, c, d, hd, s, hs, p, q, hW⟩ := h
  refine ⟨p.symm, q.symm, SectorSeparation.pairedClosedRows_of_labeled ?_⟩
  refine ⟨a, b, c, d, hd, fun j => s (p.symm j), fun j => hs _, ?_⟩
  funext j i
  change net.W₁ (p.symm j) (q.symm i) = _
  rw [hW, p.apply_symm_apply, q.apply_symm_apply]

end MaxCaterpillar.Fiber.WipSep66
