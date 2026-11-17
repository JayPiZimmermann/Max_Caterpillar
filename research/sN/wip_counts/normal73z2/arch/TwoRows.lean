import research.sN.wip_counts.normal73z2.arch.FarField

/-! # Two directions of translation-invariant rows: the comparison neuron

`TwoFrame nt p q r s`: every translation-invariant first-hidden-layer row is a multiple
(possibly zero or negative) of `e_p - e_q` or of `e_r - e_s`, for a perfect matching
`{p,q}, {r,s}` of the four inputs.

Under this hypothesis the far-field preactivation of a second-hidden-layer neuron that is
stationary along the diagonal and vanishes at the four triple-tie rays is a multiple of
`max (x_p, x_q) - max (x_r, x_s)` (`Gp_comparator`, `Gp_comparator_neg`); for an exact network
whose only possibly positive stationary neuron is `k0` this gives
`comparator_plus` / `comparator_minus`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipNormal73z2.R1S73

open BigOperators Filter Topology
open MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipNormal73z2.C73

variable {h₁ h₂ : ℕ}

lemma univ_eq4 : ∀ p q r s : Fin 4, p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
    (Finset.univ : Finset (Fin 4)) = {p, q, r, s} := by
  decide

lemma cover4 (p q r s : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) (i : Fin 4) : i = p ∨ i = q ∨ i = r ∨ i = s := by
  have h := Finset.mem_univ i
  rw [univ_eq4 p q r s hpq hpr hps hqr hqs hrs] at h
  simpa using h

lemma sum4 (p q r s : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) (f : Fin 4 → ℝ) : ∑ i, f i = f p + f q + f r + f s := by
  have h1 : p ∉ ({q, r, s} : Finset (Fin 4)) := by simp [hpq, hpr, hps]
  have h2 : q ∉ ({r, s} : Finset (Fin 4)) := by simp [hqr, hqs]
  rw [univ_eq4 p q r s hpq hpr hps hqr hqs hrs, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_pair hrs]
  ring

lemma relu_zero' : relu (0 : ℝ) = 0 := relu_of_nonpos le_rfl

lemma relu_one' : relu (1 : ℝ) = 1 := relu_of_nonneg zero_le_one

lemma relu_neg_one' : relu (-1 : ℝ) = 0 := relu_of_nonpos (by norm_num)

lemma relu_mul_decomp (c u : ℝ) : relu (c * u) = relu u * relu c + relu (-u) * relu (-c) := by
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 c with hc | hc
  · rw [relu_of_nonneg (mul_nonneg hc hu), relu_of_nonneg hu, relu_of_nonneg hc,
      relu_of_nonpos (by linarith : -u ≤ 0), relu_of_nonpos (by linarith : -c ≤ 0)]
    ring
  · have h1 : c * u ≤ 0 := by
      have := mul_nonneg (by linarith : 0 ≤ -c) hu
      linarith
    rw [relu_of_nonpos h1, relu_of_nonneg hu, relu_of_nonpos hc,
      relu_of_nonpos (by linarith : -u ≤ 0), relu_of_nonneg (by linarith : 0 ≤ -c)]
    ring
  · have h1 : c * u ≤ 0 := by
      have := mul_nonneg hc (by linarith : 0 ≤ -u)
      linarith
    rw [relu_of_nonpos h1, relu_of_nonpos hu, relu_of_nonneg hc,
      relu_of_nonneg (by linarith : 0 ≤ -u), relu_of_nonpos (by linarith : -c ≤ 0)]
    ring
  · have h1 : 0 ≤ c * u := by
      have := mul_nonneg (by linarith : 0 ≤ -c) (by linarith : 0 ≤ -u)
      linarith
    rw [relu_of_nonneg h1, relu_of_nonpos hu, relu_of_nonpos hc,
      relu_of_nonneg (by linarith : 0 ≤ -u), relu_of_nonneg (by linarith : 0 ≤ -c)]
    ring

lemma max_eq_add_relu (a b : ℝ) : max a b = b + relu (a - b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, relu_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left h, relu_of_nonneg (by linarith)]
    ring

/-- Every translation-invariant row is a multiple of `e_p - e_q` or of `e_r - e_s`. -/
def TwoFrame (nt : ZNet 4 h₁ h₂) (p q r s : Fin 4) : Prop :=
  ∀ j, nt.s j = 0 → ∃ c : ℝ, (∀ x, lin (nt.A j) x = c * (x p - x q)) ∨
    (∀ x, lin (nt.A j) x = c * (x r - x s))

lemma twoFrame_negIn (nt : ZNet 4 h₁ h₂) (p q r s : Fin 4) (hfr : TwoFrame nt p q r s) :
    TwoFrame nt.negIn p q r s := by
  intro j hs
  rw [nt.negIn_s] at hs
  obtain ⟨c, hc | hc⟩ := hfr j (by linarith)
  · refine ⟨-c, Or.inl fun x => ?_⟩
    show lin (-nt.A j) x = _
    rw [lin_neg_left, hc]
    ring
  · refine ⟨-c, Or.inr fun x => ?_⟩
    show lin (-nt.A j) x = _
    rw [lin_neg_left, hc]
    ring

/-- A translation-invariant row of a two-frame network that vanishes at one coordinate of each
pair is zero. -/
lemma frame_row_zero (nt : ZNet 4 h₁ h₂) (p q r s : Fin 4) (hpq : p ≠ q) (hrs : r ≠ s)
    (hfr : TwoFrame nt p q r s) (j : Fin h₁) (hs : nt.s j = 0)
    (hu : nt.A j p = 0 ∨ nt.A j q = 0) (hv : nt.A j r = 0 ∨ nt.A j s = 0) (i : Fin 4) :
    nt.A j i = 0 := by
  obtain ⟨c, hc | hc⟩ := hfr j hs
  · have hp : nt.A j p = c := by
      rw [← lin_unitVec (nt.A j) p, hc]
      simp [unitVec_apply, hpq.symm]
    have hq : nt.A j q = -c := by
      rw [← lin_unitVec (nt.A j) q, hc]
      simp [unitVec_apply, hpq]
    have hc0 : c = 0 := by
      rcases hu with h | h
      · rw [← hp, h]
      · rw [h] at hq
        linarith
    rw [← lin_unitVec (nt.A j) i, hc, hc0, zero_mul]
  · have hr : nt.A j r = c := by
      rw [← lin_unitVec (nt.A j) r, hc]
      simp [unitVec_apply, hrs.symm]
    have hs' : nt.A j s = -c := by
      rw [← lin_unitVec (nt.A j) s, hc]
      simp [unitVec_apply, hrs]
    have hc0 : c = 0 := by
      rcases hv with h | h
      · rw [← hr, h]
      · rw [h] at hs'
        linarith
    rw [← lin_unitVec (nt.A j) i, hc, hc0, zero_mul]

/-- **Decomposition of a far-field preactivation over a two-frame.** -/
lemma Gp_decomp (nt : ZNet 4 h₁ h₂) (p q r s : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (hfr : TwoFrame nt p q r s)
    (k : Fin h₂) (x : Point 4) :
    nt.Gp k x = relu (x p - x q) * nt.Gp k (unitVec p) +
      relu (-(x p - x q)) * nt.Gp k (-unitVec p) +
      relu (x r - x s) * nt.Gp k (unitVec r) +
      relu (-(x r - x s)) * nt.Gp k (-unitVec r) +
      x q * nt.Gp k (unitVec p + unitVec q) + x s * nt.Gp k (unitVec r + unitVec s) := by
  have U1 : (unitVec p : Point 4) p - (unitVec p : Point 4) q = 1 := by
    simp [unitVec_apply, hpq.symm]
  have U2 : (-unitVec p : Point 4) p - (-unitVec p : Point 4) q = -1 := by
    simp [unitVec_apply, hpq.symm]
  have U3 : (unitVec r : Point 4) p - (unitVec r : Point 4) q = 0 := by
    simp [unitVec_apply, hpr, hqr]
  have U4 : (-unitVec r : Point 4) p - (-unitVec r : Point 4) q = 0 := by
    simp [unitVec_apply, hpr, hqr]
  have U5 : (unitVec p + unitVec q : Point 4) p - (unitVec p + unitVec q : Point 4) q = 0 := by
    simp [unitVec_apply, hpq, hpq.symm]
  have U6 : (unitVec r + unitVec s : Point 4) p - (unitVec r + unitVec s : Point 4) q = 0 := by
    simp [unitVec_apply, hpr, hqr, hps, hqs]
  have V1 : (unitVec p : Point 4) r - (unitVec p : Point 4) s = 0 := by
    simp [unitVec_apply, hpr.symm, hps.symm]
  have V2 : (-unitVec p : Point 4) r - (-unitVec p : Point 4) s = 0 := by
    simp [unitVec_apply, hpr.symm, hps.symm]
  have V3 : (unitVec r : Point 4) r - (unitVec r : Point 4) s = 1 := by
    simp [unitVec_apply, hrs.symm]
  have V4 : (-unitVec r : Point 4) r - (-unitVec r : Point 4) s = -1 := by
    simp [unitVec_apply, hrs.symm]
  have V5 : (unitVec p + unitVec q : Point 4) r - (unitVec p + unitVec q : Point 4) s = 0 := by
    simp [unitVec_apply, hpr.symm, hps.symm, hqr.symm, hqs.symm]
  have V6 : (unitVec r + unitVec s : Point 4) r - (unitVec r + unitVec s : Point 4) s = 0 := by
    simp [unitVec_apply, hrs, hrs.symm]
  unfold ZNet.Gp
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have key : pick (nt.s j) (lin (nt.A j) x) (relu (lin (nt.A j) x)) =
      relu (x p - x q) * pick (nt.s j) (lin (nt.A j) (unitVec p))
        (relu (lin (nt.A j) (unitVec p))) +
      relu (-(x p - x q)) * pick (nt.s j) (lin (nt.A j) (-unitVec p))
        (relu (lin (nt.A j) (-unitVec p))) +
      relu (x r - x s) * pick (nt.s j) (lin (nt.A j) (unitVec r))
        (relu (lin (nt.A j) (unitVec r))) +
      relu (-(x r - x s)) * pick (nt.s j) (lin (nt.A j) (-unitVec r))
        (relu (lin (nt.A j) (-unitVec r))) +
      x q * pick (nt.s j) (lin (nt.A j) (unitVec p + unitVec q))
        (relu (lin (nt.A j) (unitVec p + unitVec q))) +
      x s * pick (nt.s j) (lin (nt.A j) (unitVec r + unitVec s))
        (relu (lin (nt.A j) (unitVec r + unitVec s))) := by
    rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
    · simp only [pick, if_neg (not_lt.2 hs.le), if_pos hs]
      ring
    · simp only [pick, hs, lt_irrefl, if_false]
      obtain ⟨c, hc | hc⟩ := hfr j hs
      · rw [hc x, hc (unitVec p), hc (-unitVec p), hc (unitVec r), hc (-unitVec r),
          hc (unitVec p + unitVec q), hc (unitVec r + unitVec s), U1, U2, U3, U4, U5, U6,
          mul_one, mul_neg_one, mul_zero, relu_zero', relu_mul_decomp c (x p - x q)]
        ring
      · rw [hc x, hc (unitVec p), hc (-unitVec p), hc (unitVec r), hc (-unitVec r),
          hc (unitVec p + unitVec q), hc (unitVec r + unitVec s), V1, V2, V3, V4, V5, V6,
          mul_one, mul_neg_one, mul_zero, relu_zero', relu_mul_decomp c (x r - x s)]
        ring
    · simp only [pick, if_pos hs]
      rw [lin_neg_right, lin_neg_right, lin_add_right, lin_add_right, lin_unitVec, lin_unitVec,
        lin_unitVec, lin_unitVec]
      have hl : lin (nt.A j) x =
          nt.A j p * x p + nt.A j q * x q + nt.A j r * x r + nt.A j s * x s :=
        sum4 p q r s hpq hpr hps hqr hqs hrs fun i => nt.A j i * x i
      have hu := relu_sub_relu_neg (x p - x q)
      have hv := relu_sub_relu_neg (x r - x s)
      rw [hl]
      linear_combination (-(nt.A j p)) * hu + (-(nt.A j r)) * hv
  linear_combination nt.W k j * key

lemma Gp_diag_one (nt : ZNet 4 h₁ h₂) (k : Fin h₂) : nt.Gp k (diag 1) = nt.Tp k := by
  unfold ZNet.Gp ZNet.Tp
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs' : lin (nt.A j) (diag 1) = nt.s j := by
    rw [lin_diag, one_mul]
    rfl
  rw [hs']
  rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
  · simp [pick, hs, not_lt.2 hs.le]
  · simp [pick, hs, relu_zero']
  · simp [pick, hs]

/-- **Comparator form (far field at `+∞`).** A stationary far-field preactivation that vanishes
at the four triple-tie rays `-e_i` is a multiple of `max (x_p, x_q) - max (x_r, x_s)`. -/
theorem Gp_comparator (nt : ZNet 4 h₁ h₂) (p q r s : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (hfr : TwoFrame nt p q r s)
    (k : Fin h₂) (hT : nt.Tp k = 0) (hv : ∀ i, nt.Gp k (-unitVec i) = 0) (x : Point 4) :
    nt.Gp k x = nt.Gp k (unitVec p) * (max (x p) (x q) - max (x r) (x s)) := by
  have D := Gp_decomp nt p q r s hpq hpr hps hqr hqs hrs hfr k
  have hq := D (-unitVec q)
  have c1 : (-unitVec q : Point 4) p - (-unitVec q : Point 4) q = 1 := by
    simp [unitVec_apply, hpq]
  have c2 : (-unitVec q : Point 4) r - (-unitVec q : Point 4) s = 0 := by
    simp [unitVec_apply, hqr.symm, hqs.symm]
  have c3 : (-unitVec q : Point 4) q = -1 := by simp [unitVec_apply]
  have c4 : (-unitVec q : Point 4) s = 0 := by simp [unitVec_apply, hqs.symm]
  rw [c1, c2, c3, c4, hv q, hv p, hv r, relu_one', neg_zero, relu_zero'] at hq
  have hs := D (-unitVec s)
  have b1 : (-unitVec s : Point 4) p - (-unitVec s : Point 4) q = 0 := by
    simp [unitVec_apply, hps, hqs]
  have b2 : (-unitVec s : Point 4) r - (-unitVec s : Point 4) s = 1 := by
    simp [unitVec_apply, hrs]
  have b3 : (-unitVec s : Point 4) q = 0 := by simp [unitVec_apply, hqs]
  have b4 : (-unitVec s : Point 4) s = -1 := by simp [unitVec_apply]
  rw [b1, b2, b3, b4, hv s, hv p, hv r, relu_one', neg_zero, relu_zero'] at hs
  have ho := D (diag 1)
  have a1 : (diag 1 : Point 4) p - (diag 1 : Point 4) q = 0 := by simp [diag]
  have a2 : (diag 1 : Point 4) r - (diag 1 : Point 4) s = 0 := by simp [diag]
  have a3 : (diag 1 : Point 4) q = 1 := rfl
  have a4 : (diag 1 : Point 4) s = 1 := rfl
  rw [a1, a2, a3, a4, Gp_diag_one, hT, hv p, hv r, neg_zero, relu_zero'] at ho
  rw [D x, hv p, hv r, max_eq_add_relu (x p) (x q), max_eq_add_relu (x r) (x s)]
  have e1 : nt.Gp k (unitVec p + unitVec q) = nt.Gp k (unitVec p) := by linarith
  have e2 : nt.Gp k (unitVec r + unitVec s) = -nt.Gp k (unitVec p) := by linarith
  have e3 : nt.Gp k (unitVec r) = -nt.Gp k (unitVec p) := by linarith
  rw [e1, e2, e3]
  ring

/-- **Comparator form (reflected; used for the far field at `-∞`).** A stationary far-field
preactivation that vanishes at the four rays `e_i` is a multiple of
`max (-x_p, -x_q) - max (-x_r, -x_s)`. -/
theorem Gp_comparator_neg (nt : ZNet 4 h₁ h₂) (p q r s : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (hfr : TwoFrame nt p q r s)
    (k : Fin h₂) (hT : nt.Tp k = 0) (hv : ∀ i, nt.Gp k (unitVec i) = 0) (x : Point 4) :
    nt.Gp k x = nt.Gp k (-unitVec p) * (max (-x p) (-x q) - max (-x r) (-x s)) := by
  have D := Gp_decomp nt p q r s hpq hpr hps hqr hqs hrs hfr k
  have hq := D (unitVec q)
  have c1 : (unitVec q : Point 4) p - (unitVec q : Point 4) q = -1 := by
    simp [unitVec_apply, hpq]
  have c2 : (unitVec q : Point 4) r - (unitVec q : Point 4) s = 0 := by
    simp [unitVec_apply, hqr.symm, hqs.symm]
  have c3 : (unitVec q : Point 4) q = 1 := by simp [unitVec_apply]
  have c4 : (unitVec q : Point 4) s = 0 := by simp [unitVec_apply, hqs.symm]
  rw [c1, c2, c3, c4, hv q, hv p, hv r, neg_neg, relu_one', neg_zero, relu_zero',
    relu_neg_one'] at hq
  have hs := D (unitVec s)
  have b1 : (unitVec s : Point 4) p - (unitVec s : Point 4) q = 0 := by
    simp [unitVec_apply, hps, hqs]
  have b2 : (unitVec s : Point 4) r - (unitVec s : Point 4) s = -1 := by
    simp [unitVec_apply, hrs]
  have b3 : (unitVec s : Point 4) q = 0 := by simp [unitVec_apply, hqs]
  have b4 : (unitVec s : Point 4) s = 1 := by simp [unitVec_apply]
  rw [b1, b2, b3, b4, hv s, hv p, hv r, neg_neg, relu_one', neg_zero, relu_zero',
    relu_neg_one'] at hs
  have ho := D (diag 1)
  have a1 : (diag 1 : Point 4) p - (diag 1 : Point 4) q = 0 := by simp [diag]
  have a2 : (diag 1 : Point 4) r - (diag 1 : Point 4) s = 0 := by simp [diag]
  have a3 : (diag 1 : Point 4) q = 1 := rfl
  have a4 : (diag 1 : Point 4) s = 1 := rfl
  rw [a1, a2, a3, a4, Gp_diag_one, hT, hv p, hv r, neg_zero, relu_zero'] at ho
  rw [D x, hv p, hv r, max_eq_add_relu (-x p) (-x q), max_eq_add_relu (-x r) (-x s)]
  have e1 : nt.Gp k (unitVec p + unitVec q) = -nt.Gp k (-unitVec p) := by linarith
  have e2 : nt.Gp k (unitVec r + unitVec s) = nt.Gp k (-unitVec p) := by linarith
  have e3 : nt.Gp k (-unitVec r) = -nt.Gp k (-unitVec p) := by linarith
  have f1 : -x p - -x q = -(x p - x q) := by ring
  have f2 : -x r - -x s = -(x r - x s) := by ring
  rw [e1, e2, e3, f1, f2]
  ring

/-! ## Exact networks -/

lemma freePair_of_frame (nt : ZNet 4 h₁ h₂) (p q r s : Fin 4) (hpq : p ≠ q) (hrs : r ≠ s)
    (hfr : TwoFrame nt p q r s) (a b c d : Fin 4)
    (hu : (c = p ∨ c = q) ∨ (d = p ∨ d = q)) (hv : (c = r ∨ c = s) ∨ (d = r ∨ d = s)) :
    FreePair nt a b c d := by
  intro j hs hc hd
  have hu' : nt.A j p = 0 ∨ nt.A j q = 0 := by
    rcases hu with (h | h) | (h | h)
    · exact Or.inl (h ▸ hc)
    · exact Or.inr (h ▸ hc)
    · exact Or.inl (h ▸ hd)
    · exact Or.inr (h ▸ hd)
  have hv' : nt.A j r = 0 ∨ nt.A j s = 0 := by
    rcases hv with (h | h) | (h | h)
    · exact Or.inl (h ▸ hc)
    · exact Or.inr (h ▸ hc)
    · exact Or.inl (h ▸ hd)
    · exact Or.inr (h ▸ hd)
  rw [frame_row_zero nt p q r s hpq hrs hfr j hs hu' hv' a,
    frame_row_zero nt p q r s hpq hrs hfr j hs hu' hv' b]

lemma wpt_zero (c d : Fin 4) : wpt c d 0 = -unitVec d := by
  funext i
  simp [wpt]

/-- The positive stationary neuron of a two-frame far field vanishes at the four rays
`e • (-e_i)`. -/
theorem gate_zero_vertices (nt : ZNet 4 h₁ h₂) (e : ℝ) (he : e * e = 1)
    (hr : ∀ x, nt.rest (e • x) = Maximum 4 x)
    (p q r s : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (hfr : TwoFrame nt p q r s)
    (k0 : Fin h₂) (hk0 : ∀ k, k ≠ k0 → nt.Tp k = 0 → nt.d k ≤ 0) (i : Fin 4) :
    nt.Gp k0 (e • (-unitVec i)) = 0 := by
  rcases cover4 p q r s hpq hpr hps hqr hqs hrs i with rfl | rfl | rfl | rfl
  · -- `-e_p`: wedge of the pair `{q, s}`, remaining coordinates `r, p`
    have := gate_zero_wedge nt e he hr q s r i hqs hqr hpq.symm hrs.symm hps.symm hpr.symm
      (cover4 q s r i hqs hqr hpq.symm hrs.symm hps.symm hpr.symm)
      (freePair_of_frame nt i q r s hpq hrs hfr q s r i (Or.inr (Or.inl rfl))
        (Or.inl (Or.inl rfl))) k0 hk0 0 le_rfl
    rwa [wpt_zero] at this
  · -- `-e_q`: wedge of the pair `{p, r}`, remaining coordinates `s, q`
    have := gate_zero_wedge nt e he hr p r s i hpr hps hpq hrs hqr.symm hqs.symm
      (cover4 p r s i hpr hps hpq hrs hqr.symm hqs.symm)
      (freePair_of_frame nt p i r s hpq hrs hfr p r s i (Or.inr (Or.inr rfl))
        (Or.inl (Or.inr rfl))) k0 hk0 0 le_rfl
    rwa [wpt_zero] at this
  · -- `-e_r`: wedge of the pair `{q, s}`, remaining coordinates `p, r`
    have := gate_zero_wedge nt e he hr q s p i hqs hpq.symm hqr hps.symm hrs.symm hpr
      (cover4 q s p i hqs hpq.symm hqr hps.symm hrs.symm hpr)
      (freePair_of_frame nt p q i s hpq hrs hfr q s p i (Or.inl (Or.inl rfl))
        (Or.inr (Or.inl rfl))) k0 hk0 0 le_rfl
    rwa [wpt_zero] at this
  · -- `-e_s`: wedge of the pair `{p, r}`, remaining coordinates `q, s`
    have := gate_zero_wedge nt e he hr p r q i hpr hpq hps hqr.symm hrs hqs
      (cover4 p r q i hpr hpq hps hqr.symm hrs hqs)
      (freePair_of_frame nt p q r i hpq hrs hfr p r q i (Or.inl (Or.inr rfl))
        (Or.inr (Or.inr rfl))) k0 hk0 0 le_rfl
    rwa [wpt_zero] at this

/-- **The comparison neuron at `+∞`.** In an exact network whose translation-invariant rows are
multiples of `e_p - e_q`, `e_r - e_s`, a stationary neuron `k0` that is the only stationary
neuron with possibly positive output weight has far-field preactivation
`μ (max (x_p, x_q) - max (x_r, x_s))`, `μ ≠ 0`. -/
theorem comparator_plus (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (p q r s : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (hfr : TwoFrame net p q r s)
    (k0 : Fin h₂) (hT : net.Tp k0 = 0) (hk0 : ∀ k, k ≠ k0 → net.Tp k = 0 → net.d k ≤ 0) :
    ∃ μ : ℝ, μ ≠ 0 ∧ ∀ x, net.Gp k0 x = μ * (max (x p) (x q) - max (x r) (x s)) := by
  have hr := rest_plus net h
  have hv : ∀ i, net.Gp k0 (-unitVec i) = 0 := fun i => by
    have := gate_zero_vertices net 1 (by norm_num) hr p q r s hpq hpr hps hqr hqs hrs hfr
      k0 hk0 i
    rwa [one_smul] at this
  have hform := Gp_comparator net p q r s hpq hpr hps hqr hqs hrs hfr k0 hT hv
  refine ⟨net.Gp k0 (unitVec p), fun hμ => ?_, hform⟩
  refine gate_ne_zero net 1 (by norm_num) hr p r q s hpr hpq hps hqr.symm hrs hqs
    (cover4 p r q s hpr hpq hps hqr.symm hrs hqs)
    (freePair_of_frame net p q r s hpq hrs hfr p r q s (Or.inl (Or.inr rfl))
      (Or.inr (Or.inr rfl))) k0 hk0 fun x => ?_
  rw [hform x, hμ, zero_mul]

/-- **The comparison neuron at `-∞`.** Same statement for the far field along `x - t·1`:
`net.negIn.Gp k0 (-x)` is the intercept of the `k0`-th preactivation as `t → +∞`. -/
theorem comparator_minus (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (p q r s : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (hfr : TwoFrame net p q r s)
    (k0 : Fin h₂) (hT : net.negIn.Tp k0 = 0)
    (hk0 : ∀ k, k ≠ k0 → net.negIn.Tp k = 0 → net.d k ≤ 0) :
    ∃ μ : ℝ, μ ≠ 0 ∧
      ∀ x, net.negIn.Gp k0 (-x) = μ * (max (x p) (x q) - max (x r) (x s)) := by
  have hr := rest_minus net h
  have hfr' := twoFrame_negIn net p q r s hfr
  have hv : ∀ i, net.negIn.Gp k0 (unitVec i) = 0 := fun i => by
    have := gate_zero_vertices net.negIn (-1) (by norm_num) hr p q r s hpq hpr hps hqr hqs hrs
      hfr' k0 hk0 i
    rwa [neg_one_smul, neg_neg] at this
  have hform := Gp_comparator_neg net.negIn p q r s hpq hpr hps hqr hqs hrs hfr' k0 hT hv
  have hform' : ∀ x, net.negIn.Gp k0 (-x) =
      net.negIn.Gp k0 (-unitVec p) * (max (x p) (x q) - max (x r) (x s)) := fun x => by
    rw [hform (-x)]
    simp only [Pi.neg_apply, neg_neg]
  refine ⟨net.negIn.Gp k0 (-unitVec p), fun hμ => ?_, hform'⟩
  refine gate_ne_zero net.negIn (-1) (by norm_num) hr p r q s hpr hpq hps hqr.symm hrs hqs
    (cover4 p r q s hpr hpq hps hqr.symm hrs hqs)
    (freePair_of_frame net.negIn p q r s hpq hrs hfr' p r q s (Or.inl (Or.inr rfl))
      (Or.inr (Or.inr rfl))) k0 hk0 fun x => ?_
  rw [hform x, hμ, zero_mul]

end MaxCaterpillar.Fiber.WipNormal73z2.R1S73
