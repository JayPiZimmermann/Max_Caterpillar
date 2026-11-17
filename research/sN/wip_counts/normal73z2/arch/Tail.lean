import MaxCaterpillar.Frontier.SecondWidth

/-! # Convexity at a double tie: a positive neuron with zero diagonal slope

For an exact bias-free network `net : ZNet 4 h₁ h₂` the identity `max = net.rest`
(`ZNet.max_plus`) writes the maximum as a function that is affine near a generic point `q`
of the double-tie cone `x_a = x_b > x_c, x_d` plus the terms `d k * relu (Gp k)` of the
second-hidden-layer neurons with zero diagonal slope (`Tp k = 0`) -- provided no
translation-invariant first-hidden-layer row is a nonzero multiple of `e_a - e_b`. The
maximum has a strictly convex crease at `q`, the terms with `d k ≤ 0` are concave there. Hence
some neuron has `Tp k = 0` and `d k > 0` (`exists_pos_zero_tail`), and likewise at `-∞`.

Also: for every coordinate `d` there is a nonzero translation-invariant first-hidden-layer
row that does not involve `x_d` (`exists_zero_sum_row_avoiding`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipNormal73z2.C73

open BigOperators Filter Topology
open MaxCaterpillar.Frontier

variable {N h₁ h₂ : ℕ}

lemma relu_second_diff_zero {α β : ℝ} (h : |β| < |α| ∨ (α = 0 ∧ β = 0)) :
    relu (α + β) + relu (α - β) = 2 * relu α := by
  rcases h with h | ⟨h1, h2⟩
  · rcases lt_or_ge α 0 with ha | ha
    · rw [abs_of_neg ha] at h
      have hb := abs_lt.1 h
      rw [relu_of_nonpos (by linarith), relu_of_nonpos (by linarith), relu_of_nonpos ha.le]
      ring
    · rw [abs_of_nonneg ha] at h
      have hb := abs_lt.1 h
      rw [relu_of_nonneg (by linarith), relu_of_nonneg (by linarith), relu_of_nonneg ha]
      ring
  · rw [h1, h2]
    simp [relu]

lemma le_relu (x : ℝ) : x ≤ relu x := le_max_right _ _

lemma relu_midpoint (x y m : ℝ) (h : x + y = 2 * m) : 2 * relu m ≤ relu x + relu y := by
  have hx := relu_nonneg x
  have hy := relu_nonneg y
  have hx' := le_relu x
  have hy' := le_relu y
  rcases le_total m 0 with hm | hm
  · rw [relu_of_nonpos hm]
    linarith
  · rw [relu_of_nonneg hm]
    linarith

/-- If near `q` in direction `v` all translation-invariant rows keep their sign, and every
neuron with zero diagonal slope has nonpositive output weight, then `rest` is midpoint-concave
at `q` in direction `v`. -/
theorem rest_second_diff_le (nt : ZNet N h₁ h₂) (q v : Point N) (ε : ℝ)
    (hloc : ∀ j, nt.s j = 0 → |ε * lin (nt.A j) v| < |lin (nt.A j) q| ∨
      (lin (nt.A j) q = 0 ∧ ε * lin (nt.A j) v = 0))
    (hneg : ∀ k, nt.Tp k = 0 → nt.d k ≤ 0) :
    nt.rest (q + ε • v) + nt.rest (q - ε • v) ≤ 2 * nt.rest q := by
  have hG : ∀ k, nt.Gp k (q + ε • v) + nt.Gp k (q - ε • v) = 2 * nt.Gp k q := by
    intro k
    unfold ZNet.Gp
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lin_add_right, lin_sub_right, lin_smul_right]
    unfold pick
    split_ifs with h1 h2
    · ring
    · ring
    · have h0 : nt.s j = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
      have := relu_second_diff_zero (hloc j h0)
      linear_combination nt.W k j * this
  unfold ZNet.rest
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk := hG k
  unfold pick
  split_ifs with h1 h2
  · have e : nt.d k * nt.Gp k (q + ε • v) + nt.d k * nt.Gp k (q - ε • v) =
        2 * (nt.d k * nt.Gp k q) := by linear_combination nt.d k * hk
    exact e.le
  · simp
  · have h0 : nt.Tp k = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    have hd := hneg k h0
    have hm := relu_midpoint _ _ _ hk
    have := mul_le_mul_of_nonpos_left hm hd
    linarith

/-! ## The test points -/

/-- The point with coordinates `t, -t, -lam, -1` at `a, b, c, d`. -/
noncomputable def tiePoint (a b c d : Fin 4) (lam t : ℝ) : Point 4 :=
  ((-lam) • unitVec c + (-1 : ℝ) • unitVec d) + t • (unitVec a - unitVec b)

lemma tiePoint_apply (a b c d : Fin 4) (lam t : ℝ) (k : Fin 4) :
    tiePoint a b c d lam t k = (if k = a then t else 0) - (if k = b then t else 0) -
      (if k = c then lam else 0) - (if k = d then 1 else 0) := by
  simp only [tiePoint, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, unitVec_apply]
  split_ifs <;> ring

lemma Maximum_tiePoint (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    Maximum 4 (tiePoint a b c d lam t) = |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    refine Maximum_eq_of _ _ a ?_ fun k => ?_
    · rw [tiePoint_apply]
      simp [hab, hac, had]
    · rw [tiePoint_apply]
      rcases hcov k with rfl | rfl | rfl | rfl
      · simp [hab, hac, had]
      · simp [hab.symm, hbc, hbd]
        linarith
      · simp [hac.symm, hbc.symm, hcd]
        linarith
      · simp [had.symm, hbd.symm, hcd.symm]
        linarith
  · rw [abs_of_nonpos ht]
    refine Maximum_eq_of _ _ b ?_ fun k => ?_
    · rw [tiePoint_apply]
      simp [hab.symm, hbc, hbd]
    · rw [tiePoint_apply]
      rcases hcov k with rfl | rfl | rfl | rfl
      · simp [hab, hac, had]
        linarith
      · simp [hab.symm, hbc, hbd]
      · simp [hac.symm, hbc.symm, hcd]
        linarith
      · simp [had.symm, hbd.symm, hcd.symm]
        linarith

lemma neg_add_smul_eq (q v : Point N) (ε : ℝ) : -(q + ε • v) = -q + ε • (-v) := by
  funext i
  simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma neg_sub_smul_eq (q v : Point N) (ε : ℝ) : -(q - ε • v) = -q - ε • (-v) := by
  funext i
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Positive neurons with zero diagonal slope.** Let `net` be an exact bias-free network for
`max₄` and `a, b, c, d` the four coordinates. Assume that no translation-invariant
first-hidden-layer row is a nonzero multiple of `e_a - e_b` (a translation-invariant row with
zero `c`- and `d`-entries has equal `a`- and `b`-entries). Then some second-hidden-layer neuron
has zero slope along `+1` and positive output weight, and some second-hidden-layer neuron has
zero slope along `-1` and positive output weight. -/
theorem exists_pos_zero_tail (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (hrow : ∀ j, net.s j = 0 → net.A j c = 0 → net.A j d = 0 → net.A j a = net.A j b) :
    (∃ k, net.Tp k = 0 ∧ 0 < net.d k) ∧ (∃ k, net.negIn.Tp k = 0 ∧ 0 < net.d k) := by
  classical
  -- a generic point of the double-tie cone
  let B : Finset ℝ := Finset.univ.image (fun j : Fin h₁ => -net.A j d / net.A j c)
  obtain ⟨lam, hlam, hlamB⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_not_mem_finset B
  have hlam' : (0 : ℝ) < lam := hlam
  have hα : ∀ j, lam * net.A j c + net.A j d = 0 → net.A j c = 0 ∧ net.A j d = 0 := by
    intro j hz
    by_cases hc0 : net.A j c = 0
    · rw [hc0, mul_zero, zero_add] at hz
      exact ⟨hc0, hz⟩
    · exfalso
      apply hlamB
      rw [Finset.mem_image]
      refine ⟨j, Finset.mem_univ j, ?_⟩
      field_simp
      linarith
  set q : Point 4 := (-lam) • unitVec c + (-1 : ℝ) • unitVec d with hq
  set v : Point 4 := unitVec a - unitVec b with hv
  have hlq : ∀ j, lin (net.A j) q = -(lam * net.A j c + net.A j d) := by
    intro j
    rw [hq, lin_add_right, lin_smul_right, lin_smul_right, lin_unitVec, lin_unitVec]
    ring
  have hlv : ∀ j, lin (net.A j) v = net.A j a - net.A j b := by
    intro j
    rw [hv, lin_sub_right, lin_unitVec, lin_unitVec]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, lin (net.A j) q ≠ 0 →
      |ε * lin (net.A j) v| < |lin (net.A j) q| := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hq0 : lin (net.A j) q = 0
    · exact Filter.eventually_of_forall fun ε hne => absurd hq0 hne
    · exact (eventually_small (lin (net.A j) v) (abs_pos.2 hq0)).mono fun ε hε _ => hε
  obtain ⟨ε, hε, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hεpos' : (0 : ℝ) < ε := hεpos
  have hloc : ∀ j, net.s j = 0 → |ε * lin (net.A j) v| < |lin (net.A j) q| ∨
      (lin (net.A j) q = 0 ∧ ε * lin (net.A j) v = 0) := by
    intro j hs
    by_cases hq0 : lin (net.A j) q = 0
    · right
      refine ⟨hq0, ?_⟩
      have hz : lam * net.A j c + net.A j d = 0 := by
        have := hlq j
        linarith
      obtain ⟨h1, h2⟩ := hα j hz
      rw [hlv, hrow j hs h1 h2]
      ring
    · exact Or.inl (hε j hq0)
  -- values of the maximum
  have hM0 : Maximum 4 q = 0 := by
    have := Maximum_tiePoint a b c d hab hac had hbc hbd hcd hcov hlam' 0
    rw [abs_zero] at this
    rw [← this]
    congr 1
    simp [tiePoint, hq]
  have hMp : Maximum 4 (q + ε • v) = ε := by
    have := Maximum_tiePoint a b c d hab hac had hbc hbd hcd hcov hlam' ε
    rw [abs_of_pos hεpos'] at this
    exact this
  have hMm : Maximum 4 (q - ε • v) = ε := by
    have := Maximum_tiePoint a b c d hab hac had hbc hbd hcd hcov hlam' (-ε)
    rw [abs_neg, abs_of_pos hεpos'] at this
    have e : q - ε • v = tiePoint a b c d lam (-ε) := by
      show q - ε • v = q + (-ε) • v
      rw [neg_smul, sub_eq_add_neg]
    rw [e, this]
  constructor
  · by_contra hno
    push_neg at hno
    have hr := (net.max_plus h).2
    have key := rest_second_diff_le net q v ε hloc hno
    rw [← hr, ← hr, ← hr, hM0, hMp, hMm] at key
    linarith
  · by_contra hno
    push_neg at hno
    have hr := (net.max_minus h).2
    have e1 : ∀ j, lin (net.negIn.A j) (-q) = lin (net.A j) q := by
      intro j
      show lin (-net.A j) (-q) = _
      rw [lin_neg_left, lin_neg_right, neg_neg]
    have e2 : ∀ j, lin (net.negIn.A j) (-v) = lin (net.A j) v := by
      intro j
      show lin (-net.A j) (-v) = _
      rw [lin_neg_left, lin_neg_right, neg_neg]
    have hloc' : ∀ j, net.negIn.s j = 0 →
        |ε * lin (net.negIn.A j) (-v)| < |lin (net.negIn.A j) (-q)| ∨
        (lin (net.negIn.A j) (-q) = 0 ∧ ε * lin (net.negIn.A j) (-v) = 0) := by
      intro j hs
      rw [e1, e2]
      apply hloc j
      rw [net.negIn_s] at hs
      linarith
    have key := rest_second_diff_le net.negIn (-q) (-v) ε hloc' hno
    rw [← neg_add_smul_eq, ← neg_sub_smul_eq, ← hr, ← hr, ← hr, hM0, hMp, hMm] at key
    linarith

/-- For every coordinate `d` an exact network has a nonzero translation-invariant
first-hidden-layer row that does not involve `x_d`. -/
theorem exists_zero_sum_row_avoiding (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (d : Fin 4) : ∃ j, net.s j = 0 ∧ net.A j d = 0 ∧ net.A j ≠ 0 := by
  by_contra hno
  push_neg at hno
  set p : Point 4 := (-1 : ℝ) • unitVec d with hpdef
  have hp : ∀ j, lin (net.A j) p = -net.A j d := by
    intro j
    rw [hpdef, lin_smul_right, lin_unitVec]
    ring
  have hG : ∀ k, LocAff (net.Gp k) p := by
    intro k
    show LocAff (fun x => ∑ j, net.W k j *
      pick (net.s j) (lin (net.A j) x) (relu (lin (net.A j) x))) p
    refine LocAff.sum _ fun j _ => LocAff.const_mul ?_ _
    rcases lt_trichotomy (net.s j) 0 with hs | hs | hs
    · exact (locAff_const 0 p).congr fun x => by simp [pick, hs, not_lt.2 hs.le]
    · by_cases hd : net.A j d = 0
      · have hA := hno j hs hd
        exact (locAff_const 0 p).congr fun x => by simp [pick, hs, hA, lin_zero_left, relu]
      · have hl : LocAff (fun x => relu (lin (net.A j) x)) p :=
          (locAff_lin (net.A j) p).reluComp (by rw [hp]; exact neg_ne_zero.2 hd)
        exact hl.congr fun x => by simp [pick, hs]
    · exact (locAff_lin (net.A j) p).congr fun x => by simp [pick, hs]
  have hR : LocOddLin net.rest p := by
    show LocOddLin (fun x => ∑ k, net.d k *
      pick (net.Tp k) (net.Gp k x) (relu (net.Gp k x))) p
    refine LocOddLin.sum _ fun k _ => LocOddLin.const_mul ?_ _
    rcases lt_trichotomy (net.Tp k) 0 with hT | hT | hT
    · exact (locOddLin_const 0 p).congr fun x => by simp [pick, hT, not_lt.2 hT.le]
    · exact (hG k).relu_locOddLin.congr fun x => by simp [pick, hT]
    · exact (hG k).locOddLin.congr fun x => by simp [pick, hT]
  have hM : LocOddLin (Maximum 4) p := hR.congr fun x => ((net.max_plus h).2 x).symm
  have hcard : (Finset.univ.erase d).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ d), Finset.card_univ, Fintype.card_fin]
  refine not_locOddLin_max p (Finset.univ.erase d) hcard.ge ?_ ?_ hM
  · intro i hi
    have hid := Finset.ne_of_mem_erase hi
    rw [hpdef]
    simp [unitVec_apply, hid]
  · intro i hi
    have hid : i = d := by
      by_contra hne
      exact hi (Finset.mem_erase.2 ⟨hne, Finset.mem_univ i⟩)
    rw [hpdef, hid]
    simp [unitVec_apply]

end MaxCaterpillar.Fiber.WipNormal73z2.C73
