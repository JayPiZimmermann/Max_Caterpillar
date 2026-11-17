import research.sN.wip_counts.normal73z2.Cone

/-! # Fiber cancellation on a cross tie cone

`corr nt k` is the part of the preactivation of neuron `k` made of relus of negative-sum
forms (`preact = Gp + corr`). Every nonzero-sum row `j` gives the normalized form
`fhat j = -A_j / s_j` (coordinate sum `-1`), and along the diagonal
`tauf j (y + t·1) = |s_j| σ(fhat_j·y - t)`.

`fiber_cancel` : if `corr nt k` vanishes on the open cross tie cone `x_a = x_b > x_c', x_d'`
with positive maximum, then for every `v` with coordinate sum `-1` and `v c' < 0` the rows
whose normalized forms agree with `v` at `c'` and `d'` have total weight
`Σ W_kj |s_j| = 0` (second difference along the diagonal at a generic point of the cone on
the hyperplane `v·x = 0`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipNormal73z2

open BigOperators Filter Topology MaxCaterpillar.Frontier
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73

variable {h₁ : ℕ}

/-- The relu of the negative-sum form of row `j` (zero for zero-sum rows). -/
noncomputable def tauf (nt : ZNet 4 h₁ 3) (j : Fin h₁) (x : Point 4) : ℝ :=
  pick (nt.s j) (relu (-lin (nt.A j) x)) 0 + pick (-nt.s j) (relu (lin (nt.A j) x)) 0

/-- The correction term of neuron `k`. -/
noncomputable def corr (nt : ZNet 4 h₁ 3) (k : Fin 3) (x : Point 4) : ℝ :=
  ∑ j, nt.W k j * tauf nt j x

lemma preact_eq_Gp_corr (nt : ZNet 4 h₁ 3) (k : Fin 3) (x : Point 4) :
    preact nt k x = nt.Gp k x + corr nt k x :=
  preact_eq_Gp_add nt k x

/-- The normalized negative-sum form of row `j`. -/
noncomputable def fhat (nt : ZNet 4 h₁ 3) (j : Fin h₁) : Point 4 := fun i => -nt.A j i / nt.s j

lemma lin_fhat (nt : ZNet 4 h₁ 3) (j : Fin h₁) (x : Point 4) :
    lin (fhat nt j) x = -lin (nt.A j) x / nt.s j := by
  unfold lin fhat
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma sum_fhat (nt : ZNet 4 h₁ 3) (j : Fin h₁) (hs : nt.s j ≠ 0) : ∑ i, fhat nt j i = -1 := by
  unfold fhat
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  change -nt.s j / nt.s j = -1
  rw [neg_div, div_self hs]

lemma tauf_zero (nt : ZNet 4 h₁ 3) (j : Fin h₁) (hs : nt.s j = 0) (x : Point 4) :
    tauf nt j x = 0 := by
  unfold tauf
  have hs' : -nt.s j = 0 := by rw [hs, neg_zero]
  rw [pick_zero hs, pick_zero hs']
  ring

lemma tauf_shift (nt : ZNet 4 h₁ 3) (j : Fin h₁) (hs : nt.s j ≠ 0) (y : Point 4) (t : ℝ) :
    tauf nt j (y + diag t) = |nt.s j| * relu (lin (fhat nt j) y - t) := by
  unfold tauf
  rw [lin_fhat, lin_add_right, lin_diag]
  change pick (nt.s j) (relu (-(lin (nt.A j) y + t * nt.s j))) 0 +
      pick (-nt.s j) (relu (lin (nt.A j) y + t * nt.s j)) 0 =
    |nt.s j| * relu (-lin (nt.A j) y / nt.s j - t)
  rcases lt_or_gt_of_ne hs with hn | hp
  · have e : -nt.s j * (-lin (nt.A j) y / nt.s j - t) = lin (nt.A j) y + t * nt.s j := by
      field_simp
      ring
    rw [pick_neg hn, pick_pos (neg_pos.2 hn), abs_of_neg hn, ← Frontier.relu_mul_pos
      (neg_pos.2 hn), e, zero_add]
  · have e : nt.s j * (-lin (nt.A j) y / nt.s j - t) = -(lin (nt.A j) y + t * nt.s j) := by
      field_simp
      ring
    rw [pick_pos hp, pick_neg (neg_neg_of_pos hp), abs_of_pos hp, ← Frontier.relu_mul_pos hp, e,
      add_zero]

/-- The fiber of `v` at the coordinates `c'`, `d'`. -/
def InFib (nt : ZNet 4 h₁ 3) (v : Point 4) (c' d' : Fin 4) (j : Fin h₁) : Prop :=
  nt.s j ≠ 0 ∧ fhat nt j c' = v c' ∧ fhat nt j d' = v d'

open Classical in
/-- **Fiber cancellation.** -/
theorem fiber_cancel (nt : ZNet 4 h₁ 3) (k : Fin 3)
    (a b c' d' : Fin 4) (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d') (hbc : b ≠ c')
    (hbd : b ≠ d') (hcd : c' ≠ d')
    (hC : ∀ y : Point 4, y a = y b → y c' < y a → y d' < y a → 0 < y a → corr nt k y = 0)
    (v : Point 4) (hneg : v c' < 0) :
    ∑ j in Finset.univ.filter (InFib nt v c' d'), nt.W k j * |nt.s j| = 0 := by
  classical
  have hs4 : ∀ f : Point 4, ∑ i, f i = f a + f b + f c' + f d' :=
    fun f => sum4 a b c' d' hab hac had hbc hbd hcd f
  -- the test points: `y a = y b = M`, `y c' = M - 1`, `y d' = M - q`, with `v·y = 0`
  set M : ℝ → ℝ := fun q => -v c' - v d' * q with hM
  set y : ℝ → Point 4 := fun q i => if i = c' then M q - 1 else if i = d' then M q - q else M q
    with hy
  have ya : ∀ q, y q a = M q := fun q => by simp [hy, hac, had]
  have yb : ∀ q, y q b = M q := fun q => by simp [hy, hbc, hbd]
  have yc : ∀ q, y q c' = M q - 1 := fun q => by simp [hy]
  have yd : ∀ q, y q d' = M q - q := fun q => by simp [hy, hcd.symm]
  have hval : ∀ j, nt.s j ≠ 0 → ∀ q, lin (fhat nt j) (y q) =
      (v c' - fhat nt j c') + (v d' - fhat nt j d') * q := by
    intro j hs q
    have hsum := sum_fhat nt j hs
    rw [hs4] at hsum
    unfold lin
    rw [hs4 (fun i => fhat nt j i * y q i), ya, yb, yc, yd]
    simp only [hM]
    linear_combination (-v c' - v d' * q) * hsum
  have hfib0 : ∀ j, InFib nt v c' d' j → ∀ q, lin (fhat nt j) (y q) = 0 := by
    rintro j ⟨hs, h1, h2⟩ q
    rw [hval j hs, h1, h2]
    ring
  -- the bad parameters
  set B : Finset ℝ := Finset.univ.image
    (fun j => if v d' - fhat nt j d' ≠ 0 then -(v c' - fhat nt j c') / (v d' - fhat nt j d')
      else 0) with hB
  have good : ∀ q, q ∉ B → ∀ j, nt.s j ≠ 0 → ¬ InFib nt v c' d' j →
      lin (fhat nt j) (y q) ≠ 0 := by
    intro q hq j hs hn hz
    rw [hval j hs] at hz
    by_cases hl : v d' - fhat nt j d' = 0
    · apply hn
      refine ⟨hs, ?_, by linarith⟩
      rw [hl, zero_mul, add_zero] at hz
      linarith
    · apply hq
      rw [hB, Finset.mem_image]
      refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [if_pos hl]
      field_simp
      linarith
  set q0 : ℝ := -v c' / (|v d'| + 1) with hq0
  have hq0pos : 0 < q0 := div_pos (neg_pos.2 hneg) (by positivity)
  obtain ⟨q, hqI, hqB⟩ := (Set.Ioo_infinite hq0pos).exists_not_mem_finset B
  obtain ⟨hq1, hq2⟩ := hqI
  have hMpos : 0 < M q := by
    simp only [hM]
    have h1 : -|v d'| ≤ v d' := neg_abs_le_self _
    have h2 : q * (|v d'| + 1) < -v c' := by
      rw [hq0] at hq2
      rwa [lt_div_iff (by positivity)] at hq2
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (v d')) hq1.le, abs_nonneg (v d')]
  -- the second difference along the diagonal at `y q`
  set Y := y q with hY
  have hcone : ∀ t : ℝ, -M q < t → (Y + diag t : Point 4) a = (Y + diag t : Point 4) b ∧
      (Y + diag t : Point 4) c' < (Y + diag t : Point 4) a ∧
      (Y + diag t : Point 4) d' < (Y + diag t : Point 4) a ∧ 0 < (Y + diag t : Point 4) a := by
    intro t ht
    have e : ∀ i, (Y + diag t : Point 4) i = Y i + t := fun i => by simp only [Pi.add_apply, diag]
    rw [e, e, e, e, hY, ya, yb, yc, yd]
    refine ⟨rfl, by linarith, by linarith, by linarith⟩
  have hzero : ∀ t : ℝ, -M q < t → corr nt k (Y + diag t) = 0 := by
    intro t ht
    obtain ⟨e1, e2, e3, e4⟩ := hcone t ht
    exact hC _ e1 e2 e3 e4
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, nt.s j ≠ 0 → ¬ InFib nt v c' d' j →
      |t * 1| < |lin (fhat nt j) Y| := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hs : nt.s j ≠ 0
    · by_cases hn : InFib nt v c' d' j
      · exact Filter.eventually_of_forall fun t _ h' => absurd hn h'
      · exact (eventually_small 1 (abs_pos.2 (good q hqB j hs hn))).mono
          fun t ht _ _ => ht
    · exact Filter.eventually_of_forall fun t h' => absurd h' hs
  have hltM : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < M q := by
    filter_upwards [Ioo_mem_nhdsWithin_Ioi' hMpos] with t ht
    exact ht.2
  obtain ⟨t, ⟨ht1, ht2⟩, htpos⟩ := ((hsmall.and hltM).and self_mem_nhdsWithin).exists
  have ht : (0 : ℝ) < t := htpos
  have term : ∀ j, nt.W k j * (tauf nt j (Y + diag t) + tauf nt j (Y + diag (-t)) -
      2 * tauf nt j (Y + diag 0)) =
      if InFib nt v c' d' j then nt.W k j * |nt.s j| * t else 0 := by
    intro j
    by_cases hs : nt.s j = 0
    · have hn : ¬ InFib nt v c' d' j := fun h => h.1 hs
      rw [if_neg hn, tauf_zero nt j hs, tauf_zero nt j hs, tauf_zero nt j hs]
      ring
    · rw [tauf_shift nt j hs, tauf_shift nt j hs, tauf_shift nt j hs]
      by_cases hn : InFib nt v c' d' j
      · rw [if_pos hn]
        have hl : lin (fhat nt j) Y = 0 := hfib0 j hn q
        have r1 : relu (0 - t) = 0 := relu_of_nonpos (by linarith)
        have r2 : relu (0 - -t) = t := by rw [sub_neg_eq_add, zero_add]; exact relu_of_nonneg ht.le
        have r3 : relu (0 - 0) = 0 := by rw [sub_zero]; exact relu_of_nonpos le_rfl
        rw [hl, r1, r2, r3]
        ring
      · rw [if_neg hn]
        have hsd := C73.relu_second_diff_zero (α := lin (fhat nt j) Y) (β := t)
          (Or.inl (by simpa using ht1 j hs hn))
        rw [sub_neg_eq_add, sub_zero]
        have e : relu (lin (fhat nt j) Y - t) + relu (lin (fhat nt j) Y + t) -
            2 * relu (lin (fhat nt j) Y) = 0 := by linarith
        linear_combination (nt.W k j * |nt.s j|) * e
  have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => term j
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero] at hsum
  have hL : ∑ j, nt.W k j * (tauf nt j (Y + diag t) + tauf nt j (Y + diag (-t)) -
      2 * tauf nt j (Y + diag 0)) =
      corr nt k (Y + diag t) + corr nt k (Y + diag (-t)) - 2 * corr nt k (Y + diag 0) := by
    unfold corr
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hL, hzero t (by linarith), hzero (-t) (by linarith), hzero 0 (by linarith)] at hsum
  rw [← Finset.sum_mul] at hsum
  have : (∑ j in Finset.univ.filter (InFib nt v c' d'), nt.W k j * |nt.s j|) * t = 0 := by
    linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · exact h0
  · exact absurd h0 ht.ne'

end MaxCaterpillar.Fiber.WipNormal73z2
