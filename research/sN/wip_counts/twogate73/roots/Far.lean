import research.sN.wip_counts.twogate73.roots.Crease

/-! # The intercept `Gp k` far along a coordinate ray

Along `y - T e_d` with `T` large and `y` bounded, every translation-invariant row with nonzero
`d`-entry has a fixed sign, so `Gp k` is a linear form plus the hinges of the rows with zero
`d`-entry.  If these rows are multiples `t j • u` of one vector, the hinges combine into
`cp * relu (lin u y) + cm * relu (-(lin u y))` (`far_form`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73.R1R

open BigOperators
open MaxCaterpillar.Frontier

variable {h₁ h₂ : ℕ}

lemma relu_mul_split (t z : ℝ) :
    relu (t * z) = relu t * relu z + relu (-t) * relu (-z) := by
  rcases le_total 0 t with ht | ht <;> rcases le_total 0 z with hz | hz
  · rw [relu_of_nonneg (mul_nonneg ht hz), relu_of_nonneg ht, relu_of_nonneg hz,
      relu_of_nonpos (by linarith : -t ≤ 0), relu_of_nonpos (by linarith : -z ≤ 0)]
    ring
  · rw [relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht hz), relu_of_nonneg ht,
      relu_of_nonpos hz, relu_of_nonpos (by linarith : -t ≤ 0)]
    ring
  · rw [relu_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ht hz), relu_of_nonpos ht,
      relu_of_nonpos (by linarith : -z ≤ 0)]
    ring
  · rw [relu_of_nonneg (mul_nonneg_of_nonpos_of_nonpos ht hz), relu_of_nonpos ht,
      relu_of_nonpos hz, relu_of_nonneg (by linarith : 0 ≤ -t),
      relu_of_nonneg (by linarith : 0 ≤ -z)]
    ring

lemma abs_lin_le (c y : Point 4) (B : ℝ) (hy : ∀ i, |y i| ≤ B) :
    |lin c y| ≤ B * ∑ i, |c i| := by
  unfold lin
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hy i) (abs_nonneg _)

/-- The far linear part of row `j`. -/
noncomputable def farRow (nt : ZNet 4 h₁ h₂) (d : Fin 4) (j : Fin h₁) : Point 4 :=
  if 0 < nt.s j then nt.A j else if nt.s j < 0 then 0 else
    if nt.A j d < 0 then nt.A j else 0

lemma sum_farRow (nt : ZNet 4 h₁ h₂) (d : Fin 4) (j : Fin h₁) :
    ∑ i, farRow nt d j i = pick (nt.s j) (nt.s j) 0 := by
  unfold farRow pick
  split_ifs with h1 h2 h3
  · rfl
  · simp
  · have h0 : nt.s j = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    exact h0
  · simp

theorem far_form (nt : ZNet 4 h₁ h₂) (k : Fin h₂) (d : Fin 4) (u : Point 4)
    (t : Fin h₁ → ℝ) (ht : ∀ j, nt.s j = 0 → nt.A j d = 0 → nt.A j = t j • u) (K : ℝ) :
    ∃ T0 : ℝ, 0 < T0 ∧ ∃ M : Point 4, ∃ cp cm : ℝ, (∑ i, M i) = nt.Tp k ∧
      ∀ T : ℝ, T0 ≤ T → ∀ y : Point 4, (∀ i, |y i| ≤ 3) →
        nt.Gp k (y + (-T) • unitVec d) =
          lin M y - T * M d + cp * relu (lin u y) + cm * relu (-(lin u y)) ∧
        ∀ j, nt.s j = 0 → nt.A j d ≠ 0 → K < |lin (nt.A j) (y + (-T) • unitVec d)| := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Fin h₁ → ℝ, S = fun j => ∑ i, |nt.A j i| := ⟨_, rfl⟩
  obtain ⟨T0, hT0⟩ : ∃ T0 : ℝ, T0 = 1 + ∑ j, (3 * S j + |K|) / |nt.A j d| := ⟨_, rfl⟩
  have hSnn : ∀ j, 0 ≤ S j := fun j => by
    rw [hS]; exact Finset.sum_nonneg fun i _ => abs_nonneg _
  have hterm : ∀ j, 0 ≤ (3 * S j + |K|) / |nt.A j d| := fun j =>
    div_nonneg (by have := hSnn j; have := abs_nonneg K; linarith) (abs_nonneg _)
  have hT0pos : 0 < T0 := by
    have : 0 ≤ ∑ j, (3 * S j + |K|) / |nt.A j d| := Finset.sum_nonneg fun j _ => hterm j
    rw [hT0]; linarith
  -- far rows keep their sign
  have hfar : ∀ T : ℝ, T0 ≤ T → ∀ y : Point 4, (∀ i, |y i| ≤ 3) → ∀ j, nt.A j d ≠ 0 →
      |lin (nt.A j) y| + |K| < T * |nt.A j d| := by
    intro T hT y hy j hjd
    have hpos : 0 < |nt.A j d| := abs_pos.2 hjd
    have h1 : (3 * S j + |K|) / |nt.A j d| ≤ ∑ j, (3 * S j + |K|) / |nt.A j d| :=
      Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ j)
    have h2 : 1 + (3 * S j + |K|) / |nt.A j d| ≤ T :=
      calc 1 + (3 * S j + |K|) / |nt.A j d|
          ≤ 1 + ∑ j, (3 * S j + |K|) / |nt.A j d| := add_le_add_left h1 1
        _ = T0 := hT0.symm
        _ ≤ T := hT
    have h3 : (1 + (3 * S j + |K|) / |nt.A j d|) * |nt.A j d| ≤ T * |nt.A j d| :=
      mul_le_mul_of_nonneg_right h2 hpos.le
    have h4 : (1 + (3 * S j + |K|) / |nt.A j d|) * |nt.A j d| =
        |nt.A j d| + (3 * S j + |K|) := by
      field_simp
    have h5 := abs_lin_le (nt.A j) y 3 hy
    have h6 : (∑ i, |nt.A j i|) = S j := by rw [hS]
    rw [h6] at h5
    linarith
  have hlinx : ∀ (T : ℝ) (y : Point 4) (j : Fin h₁),
      lin (nt.A j) (y + (-T) • unitVec d) = lin (nt.A j) y - T * nt.A j d := by
    intro T y j
    rw [lin_add_right, lin_smul_right, lin_unitVec]
    ring
  refine ⟨T0, hT0pos, fun i => ∑ j, nt.W k j * farRow nt d j i,
    ∑ j, nt.W k j * (if nt.s j = 0 ∧ nt.A j d = 0 then relu (t j) else 0),
    ∑ j, nt.W k j * (if nt.s j = 0 ∧ nt.A j d = 0 then relu (-(t j)) else 0), ?_, ?_⟩
  · rw [Finset.sum_comm]
    unfold ZNet.Tp
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, sum_farRow]
  · intro T hT y hy
    constructor
    · have hM : lin (fun i => ∑ j, nt.W k j * farRow nt d j i) y =
          ∑ j, nt.W k j * lin (farRow nt d j) y := by
        unfold lin
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        ring
      have hpt : ∀ j, nt.W k j * pick (nt.s j) (lin (nt.A j) (y + (-T) • unitVec d))
            (relu (lin (nt.A j) (y + (-T) • unitVec d))) =
          nt.W k j * lin (farRow nt d j) y - T * (nt.W k j * farRow nt d j d) +
            nt.W k j * (if nt.s j = 0 ∧ nt.A j d = 0 then relu (t j) else 0) *
              relu (lin u y) +
            nt.W k j * (if nt.s j = 0 ∧ nt.A j d = 0 then relu (-(t j)) else 0) *
              relu (-(lin u y)) := by
        intro j
        rw [hlinx]
        rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
        · have hfr : farRow nt d j = 0 := by
            unfold farRow
            rw [if_neg (not_lt.2 hs.le), if_pos hs]
          have hpk : ∀ a b : ℝ, pick (nt.s j) a b = 0 := fun a b => by
            unfold pick
            rw [if_neg (not_lt.2 hs.le), if_pos hs]
          rw [hfr, hpk, if_neg (fun hh => absurd hh.1 (ne_of_lt hs)),
            if_neg (fun hh => absurd hh.1 (ne_of_lt hs)), lin_zero_left]
          simp
        · have hpk : ∀ a b : ℝ, pick (nt.s j) a b = b := fun a b => by
            unfold pick
            rw [hs, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0)]
          rw [hpk]
          rcases lt_trichotomy (nt.A j d) 0 with hd | hd | hd
          · have hfr : farRow nt d j = nt.A j := by
              unfold farRow
              rw [hs, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0), if_pos hd]
            have hjd : nt.A j d ≠ 0 := ne_of_lt hd
            have hf := hfar T hT y hy j hjd
            rw [abs_of_neg hd] at hf
            have h7 := neg_le_of_abs_le (le_refl |lin (nt.A j) y|)
            have h8 := abs_nonneg K
            rw [hfr, if_neg (fun hh => hjd hh.2), if_neg (fun hh => hjd hh.2),
              relu_of_nonneg (by nlinarith)]
            ring
          · have hfr : farRow nt d j = 0 := by
              unfold farRow
              rw [hs, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0), hd, if_neg (lt_irrefl 0)]
            have hA := ht j hs hd
            have hl : lin (nt.A j) y = t j * lin u y := by rw [hA, lin_smul_left]
            rw [hfr, if_pos ⟨hs, hd⟩, if_pos ⟨hs, hd⟩, hd, hl, mul_zero, sub_zero, relu_mul_split, lin_zero_left]
            simp only [Pi.zero_apply]
            ring
          · have hfr : farRow nt d j = 0 := by
              unfold farRow
              rw [hs, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0), if_neg (not_lt.2 hd.le)]
            have hjd : nt.A j d ≠ 0 := ne_of_gt hd
            have hf := hfar T hT y hy j hjd
            rw [abs_of_pos hd] at hf
            have h7 := le_abs_self (lin (nt.A j) y)
            have h8 := abs_nonneg K
            rw [hfr, if_neg (fun hh => hjd hh.2), if_neg (fun hh => hjd hh.2),
              relu_of_nonpos (by nlinarith), lin_zero_left]
            simp
        · have hfr : farRow nt d j = nt.A j := by
            unfold farRow
            rw [if_pos hs]
          have hpk : ∀ a b : ℝ, pick (nt.s j) a b = a := fun a b => by
            unfold pick
            rw [if_pos hs]
          rw [hfr, hpk, if_neg (fun hh => absurd hh.1 (ne_of_gt hs)),
            if_neg (fun hh => absurd hh.1 (ne_of_gt hs))]
          ring
      calc nt.Gp k (y + (-T) • unitVec d)
          = ∑ j, (nt.W k j * lin (farRow nt d j) y - T * (nt.W k j * farRow nt d j d) +
            nt.W k j * (if nt.s j = 0 ∧ nt.A j d = 0 then relu (t j) else 0) *
              relu (lin u y) +
            nt.W k j * (if nt.s j = 0 ∧ nt.A j d = 0 then relu (-(t j)) else 0) *
              relu (-(lin u y))) := Finset.sum_congr rfl fun j _ => hpt j
        _ = (∑ j, nt.W k j * lin (farRow nt d j) y) -
            T * (∑ j, nt.W k j * farRow nt d j d) +
            (∑ j, nt.W k j * (if nt.s j = 0 ∧ nt.A j d = 0 then relu (t j) else 0)) *
              relu (lin u y) +
            (∑ j, nt.W k j * (if nt.s j = 0 ∧ nt.A j d = 0 then relu (-(t j)) else 0)) *
              relu (-(lin u y)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
        _ = _ := by rw [hM]
    · intro j _ hjd
      rw [hlinx]
      have hf := hfar T hT y hy j hjd
      have h8 := le_abs_self K
      have h9 : T * |nt.A j d| = |T * nt.A j d| := by
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le hT0pos hT)]
      have h10 := abs_sub_abs_le_abs_sub (T * nt.A j d) (lin (nt.A j) y)
      rw [abs_sub_comm] at h10
      linarith

end MaxCaterpillar.Fiber.WipTwoGate73.R1R
