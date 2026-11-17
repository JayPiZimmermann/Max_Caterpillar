import research.sN.fiber_counts.c64.TwoDPaths

/-! # Every three-neuron solution of the quadrant problem joins the canonical one -/
set_option autoImplicit false
noncomputable section
namespace MaxCaterpillar.Fiber.C64
open BigOperators Frontier

lemma sum_three' (f : Fin 3 → ℝ) (k j l : Fin 3) (hkj : k ≠ j) (hkl : k ≠ l) (hjl : j ≠ l) :
    ∑ i, f i = f k + f j + f l := by
  have hu : (Finset.univ : Finset (Fin 3)) = {k, j, l} := by
    revert k j l
    decide
  have h1 : k ∉ ({j, l} : Finset (Fin 3)) := by simp [hkj, hkl]
  have h2 : j ∉ ({l} : Finset (Fin 3)) := by simp [hjl]
  rw [hu, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  ring

lemma exists_two_others (i : Fin 3) : ∃ j l : Fin 3, j ≠ i ∧ l ≠ i ∧ j ≠ l := by
  revert i
  decide

lemma sol2_three (x y w : Fin 3 → ℝ) (h : Sol2 x y w) (k j l : Fin 3) (hkj : k ≠ j)
    (hkl : k ≠ l) (hjl : j ≠ l) :
    ∀ ρ ν : ℝ, 0 ≤ ρ → 0 ≤ ν →
      w k * relu (x k * ρ + y k * ν) + w j * relu (x j * ρ + y j * ν) +
        w l * relu (x l * ρ + y l * ν) = ρ - ν := by
  intro ρ ν hρ hν
  have h' := h ρ ν hρ hν
  unfold Sum2 at h'
  rw [sum_three' _ k j l hkj hkl hjl] at h'
  exact h'

/-- Crease balance along the zero ray of a neuron with a sign-changing row. -/
lemma kink3 (x y w : Fin 3 → ℝ) (h : Sol2 x y w) (k : Fin 3) (hk : x k * y k < 0) :
    (∑ j, (if x j * |y k| + y j * |x k| = 0 then w j * |x j| else 0)) = 0 := by
  have hy : y k ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at hk
    exact lt_irrefl _ hk
  have hδ : 0 < |y k| := abs_pos.mpr hy
  have hb := affine_jump_balance x (fun j => x j * |y k| + y j * |x k|) w 1
    (|y k| - |x k|) (|y k|) hδ (by
      intro s hs
      show (1:ℝ) * s + (|y k| - |x k|) =
        ∑ i, w i * relu (x i * s + (x i * |y k| + y i * |x k|))
      have hρ : 0 ≤ |y k| + s := by
        have := abs_lt.mp hs
        linarith
      have h' := h (|y k| + s) (|x k|) hρ (abs_nonneg _)
      unfold Sum2 at h'
      have e : (1:ℝ) * s + (|y k| - |x k|) = |y k| + s - |x k| := by ring
      rw [e, ← h']
      apply Finset.sum_congr rfl
      intro j _
      have e' : x j * s + (x j * |y k| + y j * |x k|) = x j * (|y k| + s) + y j * |x k| := by
        ring
      rw [e'])
  rw [Finset.sum_filter] at hb
  exact hb

lemma mixed_self (a b : ℝ) (h : a * b < 0) : a * |b| + b * |a| = 0 := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hb : 0 < b := by
      by_contra hb
      push_neg at hb
      have := mul_nonneg_of_nonpos_of_nonpos ha.le hb
      linarith
    rw [abs_of_pos hb, abs_of_neg ha]
    ring
  · rw [ha, zero_mul] at h
    exact absurd h (lt_irrefl _)
  · have hb : b < 0 := by
      by_contra hb
      push_neg at hb
      have := mul_nonneg ha.le hb
      linarith
    rw [abs_of_neg hb, abs_of_pos ha]
    ring

lemma par_exists (a b c d : ℝ) (h : a * b < 0) (hj : c * |b| + d * |a| = 0) :
    c = (c / a) * a ∧ d = (c / a) * b := by
  have ha : a ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at h
    exact lt_irrefl _ h
  have hcross : c * b = d * a := by
    rcases lt_or_gt_of_ne ha with ha' | ha'
    · have hb : 0 < b := by
        by_contra hb
        push_neg at hb
        have := mul_nonneg_of_nonpos_of_nonpos ha'.le hb
        linarith
      rw [abs_of_pos hb, abs_of_neg ha'] at hj
      linarith
    · have hb : b < 0 := by
        by_contra hb
        push_neg at hb
        have := mul_nonneg ha'.le hb
        linarith
      rw [abs_of_neg hb, abs_of_pos ha'] at hj
      linarith
  constructor
  · field_simp
  · field_simp
    linarith

lemma kink_partner (x y w : Fin 3 → ℝ) (h : Sol2 x y w) (k : Fin 3) (hk : x k * y k < 0)
    (hw : w k ≠ 0) :
    ∃ j, j ≠ k ∧ x j * |y k| + y j * |x k| = 0 ∧ x j ≠ 0 := by
  by_contra hne
  push_neg at hne
  have hs := kink3 x y w h k hk
  rw [Finset.sum_eq_single k] at hs
  · rw [if_pos (mixed_self _ _ hk)] at hs
    have hx : x k ≠ 0 := by
      rintro h0
      rw [h0, zero_mul] at hk
      exact lt_irrefl _ hk
    exact mul_ne_zero hw (abs_pos.mpr hx).ne' hs
  · intro j _ hj
    by_cases hb : x j * |y k| + y j * |x k| = 0
    · rw [if_pos hb, hne j hj hb, abs_zero, mul_zero]
    · rw [if_neg hb]
  · intro hk'
    exact absurd (Finset.mem_univ k) hk'

lemma nonneg_of (a b : ℝ) (h1 : ¬ (a ≤ 0 ∧ b ≤ 0)) (h2 : ¬ a * b < 0) : 0 ≤ a ∧ 0 ≤ b := by
  rcases lt_or_ge a 0 with ha | ha
  · have hb : 0 < b := by
      by_contra hb
      push_neg at hb
      exact h1 ⟨ha.le, hb⟩
    exact absurd (mul_neg_of_neg_of_pos ha hb) h2
  · refine ⟨ha, ?_⟩
    by_contra hb
    push_neg at hb
    rcases eq_or_lt_of_le ha with h0 | h0
    · exact h1 ⟨le_of_eq h0.symm, hb.le⟩
    · exact h2 (mul_neg_of_pos_of_neg h0 hb)

lemma relu_add_nonmixed (a b : ℝ) (h : relu (a + b) = relu a + relu b) : ¬ a * b < 0 := by
  intro hab
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hb : 0 < b := by
      by_contra hb
      push_neg at hb
      have := mul_nonneg_of_nonpos_of_nonpos ha.le hb
      linarith
    rw [relu_of_nonpos ha.le, relu_of_nonneg hb.le] at h
    rcases le_total (a + b) 0 with hs | hs
    · rw [relu_of_nonpos hs] at h
      linarith
    · rw [relu_of_nonneg hs] at h
      linarith
  · rw [ha, zero_mul] at hab
    exact lt_irrefl _ hab
  · have hb : b < 0 := by
      by_contra hb
      push_neg at hb
      have := mul_nonneg ha.le hb
      linarith
    rw [relu_of_nonneg ha.le, relu_of_nonpos hb.le] at h
    rcases le_total (a + b) 0 with hs | hs
    · rw [relu_of_nonpos hs] at h
      linarith
    · rw [relu_of_nonneg hs] at h
      linarith

lemma single_false (w a b : ℝ) (h1 : w * relu a = 1) (h2 : w * relu b = -1) : False := by
  have hw : 0 < w := by
    rcases lt_or_ge 0 w with h | h
    · exact h
    · exfalso
      have := mul_nonpos_of_nonpos_of_nonneg h (relu_nonneg a)
      linarith
  have := mul_nonneg hw.le (relu_nonneg b)
  linarith

/-- Step A: reach a configuration with a vanishing output weight. -/
theorem exists_zero_weight (x y w : Fin 3 → ℝ) (h : Sol2 x y w) :
    ∃ x' y' w' : Fin 3 → ℝ, Conn2 (x, y, w) (x', y', w') ∧ ∃ i, w' i = 0 := by
  by_cases h0 : ∃ i, w i = 0
  · exact ⟨x, y, w, Conn2.refl _, h0⟩
  push_neg at h0
  by_cases hd : ∃ i, x i ≤ 0 ∧ y i ≤ 0
  · obtain ⟨i, hxi, hyi⟩ := hd
    obtain ⟨j, l, hji, hli, hjl⟩ := exists_two_others i
    have hS := sol2_three x y w h j l i hjl hji hli
    exact ⟨_, _, _, (conn2_reorder x y w j l i hjl hji hli).trans
      (dead_weight _ _ _ _ _ _ _ _ _ hxi hyi hS), 2, rfl⟩
  have hd' : ∀ i, ¬ (x i ≤ 0 ∧ y i ≤ 0) := fun i hi => hd ⟨i, hi⟩
  by_cases hm : ∃ k, x k * y k < 0
  · obtain ⟨k, hk⟩ := hm
    obtain ⟨j, hjk, hbj, hxj⟩ := kink_partner x y w h k hk (h0 k)
    have hxk : x k ≠ 0 := by
      rintro h0'
      rw [h0', zero_mul] at hk
      exact lt_irrefl _ hk
    obtain ⟨c, hc0, ej1, ej2⟩ : ∃ c : ℝ, c ≠ 0 ∧ x j = c * x k ∧ y j = c * y k :=
      ⟨x j / x k, div_ne_zero hxj hxk, (par_exists _ _ _ _ hk hbj).1,
        (par_exists _ _ _ _ hk hbj).2⟩
    obtain ⟨l, hkl, hjl⟩ := exists_third k j hjk.symm
    rcases lt_or_gt_of_ne hc0 with hcn | hcp
    · by_cases hl : x l * |y k| + y l * |x k| = 0 ∧ x l ≠ 0
      · obtain ⟨hbl, hxl⟩ := hl
        obtain ⟨c', hc'0, el1, el2⟩ : ∃ c' : ℝ, c' ≠ 0 ∧ x l = c' * x k ∧ y l = c' * y k :=
          ⟨x l / x k, div_ne_zero hxl hxk, (par_exists _ _ _ _ hk hbl).1,
            (par_exists _ _ _ _ hk hbl).2⟩
        rcases lt_or_gt_of_ne hc'0 with hn' | hp'
        · have e1 : x l = (c' / c) * x j := by
            rw [el1, ej1]
            field_simp
            ring
          have e2 : y l = (c' / c) * y j := by
            rw [el2, ej2]
            field_simp
            ring
          have hS := sol2_three x y w h j l k hjl hjk hkl.symm
          have hre := conn2_reorder x y w j l k hjl hjk hkl.symm
          rw [e1, e2] at hS hre
          exact ⟨_, _, _, hre.trans (merge_parallel _ _ _ _ _ _ _ _
            (div_pos_of_neg_of_neg hn' hcn) hS), 1, rfl⟩
        · have hS := sol2_three x y w h k l j hkl hjk.symm hjl.symm
          have hre := conn2_reorder x y w k l j hkl hjk.symm hjl.symm
          rw [el1, el2] at hS hre
          exact ⟨_, _, _, hre.trans (merge_parallel _ _ _ _ _ _ _ _ hp' hS), 1, rfl⟩
      · -- signed pair `k, j`; the third neuron has a nonnegative row
        have hks := kink3 x y w h k hk
        rw [sum_three' _ k j l hjk.symm hkl hjl, if_pos (mixed_self _ _ hk), if_pos hbj] at hks
        have hthird : (if x l * |y k| + y l * |x k| = 0 then w l * |x l| else 0) = 0 := by
          by_cases hbl : x l * |y k| + y l * |x k| = 0
          · have hxl : x l = 0 := by
              by_contra hxl
              exact hl ⟨hbl, hxl⟩
            rw [if_pos hbl, hxl, abs_zero, mul_zero]
          · rw [if_neg hbl]
        rw [hthird, add_zero, ej1, abs_mul, abs_of_neg hcn] at hks
        have hwj : w j = w k / c := by
          have hax : |x k| ≠ 0 := (abs_pos.mpr hxk).ne'
          have h1 : (w k - w j * c) * |x k| = 0 := by linarith
          have h2 : w k - w j * c = 0 := by
            rcases mul_eq_zero.mp h1 with h2 | h2
            · exact h2
            · exact absurd h2 hax
          field_simp
          linarith
        have hS := sol2_three x y w h k j l hjk.symm hkl hjl
        have hre := conn2_reorder x y w k j l hjk.symm hkl hjl
        rw [ej1, ej2, hwj] at hS hre
        have hlin : ∀ ρ ν : ℝ, 0 ≤ ρ → 0 ≤ ν →
            w k * (x k * ρ + y k * ν) + w l * relu (x l * ρ + y l * ν) = ρ - ν := by
          intro ρ ν hρ hν
          have h' := hS ρ ν hρ hν
          have e : c * x k * ρ + c * y k * ν = c * (x k * ρ + y k * ν) := by ring
          rw [e, relu_signed (w k) c _ hcn] at h'
          exact h'
        have h10 := hlin 1 0 zero_le_one le_rfl
        have h01 := hlin 0 1 le_rfl zero_le_one
        have h11 := hlin 1 1 zero_le_one zero_le_one
        simp only [mul_one, mul_zero, add_zero, zero_add, sub_zero, zero_sub, sub_self]
          at h10 h01 h11
        have hadd : relu (x l + y l) = relu (x l) + relu (y l) := by
          have h3 : w l * (relu (x l + y l) - relu (x l) - relu (y l)) = 0 := by
            linear_combination h11 - h10 - h01
          rcases mul_eq_zero.mp h3 with h4 | h4
          · exact absurd h4 (h0 l)
          · linarith
        obtain ⟨hxl, hyl⟩ := nonneg_of _ _ (hd' l) (relu_add_nonmixed _ _ hadd)
        have hwk : w k ≠ 0 := h0 k
        have hg1 : w k * (w l * x l / w k) = w l * x l := by
          field_simp
          ring
        have hg2 : w k * (w l * y l / w k) = w l * y l := by
          field_simp
          ring
        exact ⟨_, _, _, hre.trans (signed_absorb _ _ _ _ _ _ _ _ _ hcn hxl hyl hg1 hg2 hS),
          2, rfl⟩
    · have hS := sol2_three x y w h k j l hjk.symm hkl hjl
      have hre := conn2_reorder x y w k j l hjk.symm hkl hjl
      rw [ej1, ej2] at hS hre
      exact ⟨_, _, _, hre.trans (merge_parallel _ _ _ _ _ _ _ _ hcp hS), 1, rfl⟩
  · have hm' : ∀ k, ¬ x k * y k < 0 := fun k hk => hm ⟨k, hk⟩
    have hnn : ∀ k, 0 ≤ x k ∧ 0 ≤ y k := fun k => nonneg_of _ _ (hd' k) (hm' k)
    obtain ⟨i, j, hij, hp⟩ : ∃ i j : Fin 3, i ≠ j ∧ 0 < w i * w j := by
      rcases lt_or_gt_of_ne (h0 0) with a | a <;> rcases lt_or_gt_of_ne (h0 1) with b | b <;>
        rcases lt_or_gt_of_ne (h0 2) with c | c
      · exact ⟨0, 1, by decide, mul_pos_of_neg_of_neg a b⟩
      · exact ⟨0, 1, by decide, mul_pos_of_neg_of_neg a b⟩
      · exact ⟨0, 2, by decide, mul_pos_of_neg_of_neg a c⟩
      · exact ⟨1, 2, by decide, mul_pos b c⟩
      · exact ⟨1, 2, by decide, mul_pos_of_neg_of_neg b c⟩
      · exact ⟨0, 2, by decide, mul_pos a c⟩
      · exact ⟨0, 1, by decide, mul_pos a b⟩
      · exact ⟨0, 1, by decide, mul_pos a b⟩
    obtain ⟨l, hil, hjl⟩ := exists_third i j hij
    have hS := sol2_three x y w h i j l hij hil hjl
    have hre := conn2_reorder x y w i j l hij hil hjl
    have hr : 0 < w j / w i := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hp with ⟨a, b⟩ | ⟨a, b⟩
      · exact div_pos b a
      · exact div_pos_of_neg_of_neg b a
    have hw : w i * (w j / w i) = w j := by
      have := h0 i
      field_simp
      ring
    exact ⟨_, _, _, hre.trans (merge_nonneg _ _ _ _ _ _ _ _ _ _ (hnn i).1 (hnn i).2
      (hnn j).1 (hnn j).2 hr.le hw hS), 1, rfl⟩

end MaxCaterpillar.Fiber.C64
