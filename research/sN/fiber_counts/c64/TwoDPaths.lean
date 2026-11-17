import research.sN.fiber_counts.c64.TwoD

/-! # Explicit segments of three-neuron solutions of the quadrant problem -/
set_option autoImplicit false
noncomputable section
namespace MaxCaterpillar.Fiber.C64
open BigOperators Frontier

/-- The canonical signed solution with one unused neuron. -/
def can3 : Cfg2 3 := (![1, -1, 0], ![-1, 1, 0], ![1, -1, 0])

lemma conn2_scale3 (x0 x1 x2 y0 y1 y2 w0 w1 w2 s0 s1 s2 : ℝ) (h0 : 0 < s0) (h1 : 0 < s1)
    (h2 : 0 < s2) :
    Conn2 (![x0, x1, x2], ![y0, y1, y2], ![w0, w1, w2])
      (![s0 * x0, s1 * x1, s2 * x2], ![s0 * y0, s1 * y1, s2 * y2],
        ![w0 / s0, w1 / s1, w2 / s2]) := by
  have hs : ∀ k : Fin 3, 0 < (![s0, s1, s2] : Fin 3 → ℝ) k := by
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
  have h := conn2_scale ![x0, x1, x2] ![y0, y1, y2] ![w0, w1, w2] ![s0, s1, s2] hs
  have e1 : (fun k => (![s0, s1, s2] : Fin 3 → ℝ) k * (![x0, x1, x2] : Fin 3 → ℝ) k) =
      ![s0 * x0, s1 * x1, s2 * x2] := by
    funext k; fin_cases k <;> rfl
  have e2 : (fun k => (![s0, s1, s2] : Fin 3 → ℝ) k * (![y0, y1, y2] : Fin 3 → ℝ) k) =
      ![s0 * y0, s1 * y1, s2 * y2] := by
    funext k; fin_cases k <;> rfl
  have e3 : (fun k => (![w0, w1, w2] : Fin 3 → ℝ) k / (![s0, s1, s2] : Fin 3 → ℝ) k) =
      ![w0 / s0, w1 / s1, w2 / s2] := by
    funext k; fin_cases k <;> rfl
  rw [e1, e2, e3] at h
  exact h

/-- A neuron with zero output weight can have its row moved to zero. -/
lemma zero_row (x0 x1 x2 y0 y1 y2 w0 w1 : ℝ)
    (hS : ∀ ρ ν : ℝ, 0 ≤ ρ → 0 ≤ ν →
      w0 * relu (x0 * ρ + y0 * ν) + w1 * relu (x1 * ρ + y1 * ν) = ρ - ν) :
    Conn2 (![x0, x1, x2], ![y0, y1, y2], ![w0, w1, 0])
      (![x0, x1, 0], ![y0, y1, 0], ![w0, w1, 0]) := by
  apply conn2_seg3
  intro t _ _ ρ ν hρ hν
  have h := hS ρ ν hρ hν
  have e0 : (x0 + t * (x0 - x0)) * ρ + (y0 + t * (y0 - y0)) * ν = x0 * ρ + y0 * ν := by ring
  have e1 : (x1 + t * (x1 - x1)) * ρ + (y1 + t * (y1 - y1)) * ν = x1 * ρ + y1 * ν := by ring
  rw [e0, e1]
  linear_combination h

/-- A neuron that is inactive on the whole quadrant can have its output weight removed. -/
lemma dead_weight (x0 x1 x2 y0 y1 y2 w0 w1 w2 : ℝ) (hx : x2 ≤ 0) (hy : y2 ≤ 0)
    (hS : ∀ ρ ν : ℝ, 0 ≤ ρ → 0 ≤ ν →
      w0 * relu (x0 * ρ + y0 * ν) + w1 * relu (x1 * ρ + y1 * ν) +
        w2 * relu (x2 * ρ + y2 * ν) = ρ - ν) :
    Conn2 (![x0, x1, x2], ![y0, y1, y2], ![w0, w1, w2])
      (![x0, x1, x2], ![y0, y1, y2], ![w0, w1, 0]) := by
  apply conn2_seg3
  intro t _ _ ρ ν hρ hν
  have h := hS ρ ν hρ hν
  have e0 : (x0 + t * (x0 - x0)) * ρ + (y0 + t * (y0 - y0)) * ν = x0 * ρ + y0 * ν := by ring
  have e1 : (x1 + t * (x1 - x1)) * ρ + (y1 + t * (y1 - y1)) * ν = x1 * ρ + y1 * ν := by ring
  have e2 : (x2 + t * (x2 - x2)) * ρ + (y2 + t * (y2 - y2)) * ν = x2 * ρ + y2 * ν := by ring
  have hz : relu (x2 * ρ + y2 * ν) = 0 :=
    relu_of_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg hx hρ)
      (mul_nonpos_of_nonpos_of_nonneg hy hν))
  rw [e0, e1, e2, hz]
  rw [hz] at h
  linear_combination h

/-- Two neurons with positively proportional rows can be merged. -/
lemma merge_parallel (x0 x2 y0 y2 w0 w1 w2 c : ℝ) (hc : 0 < c)
    (hS : ∀ ρ ν : ℝ, 0 ≤ ρ → 0 ≤ ν →
      w0 * relu (x0 * ρ + y0 * ν) + w1 * relu (c * x0 * ρ + c * y0 * ν) +
        w2 * relu (x2 * ρ + y2 * ν) = ρ - ν) :
    Conn2 (![x0, c * x0, x2], ![y0, c * y0, y2], ![w0, w1, w2])
      (![x0, c * x0, x2], ![y0, c * y0, y2], ![w0 + c * w1, 0, w2]) := by
  apply conn2_seg3
  intro t _ _ ρ ν hρ hν
  have h := hS ρ ν hρ hν
  have e0 : (x0 + t * (x0 - x0)) * ρ + (y0 + t * (y0 - y0)) * ν = x0 * ρ + y0 * ν := by ring
  have e1 : (c * x0 + t * (c * x0 - c * x0)) * ρ + (c * y0 + t * (c * y0 - c * y0)) * ν =
      c * (x0 * ρ + y0 * ν) := by ring
  have e1' : c * x0 * ρ + c * y0 * ν = c * (x0 * ρ + y0 * ν) := by ring
  have e2 : (x2 + t * (x2 - x2)) * ρ + (y2 + t * (y2 - y2)) * ν = x2 * ρ + y2 * ν := by ring
  rw [e1', relu_mul_pos hc] at h
  rw [e0, e1, e2, relu_mul_pos hc]
  linear_combination h

/-- Two neurons with nonnegative rows and output weights of the same sign can be merged. -/
lemma merge_nonneg (x0 x1 x2 y0 y1 y2 w0 w1 w2 r : ℝ) (hx0 : 0 ≤ x0) (hy0 : 0 ≤ y0)
    (hx1 : 0 ≤ x1) (hy1 : 0 ≤ y1) (hr : 0 ≤ r) (hw : w0 * r = w1)
    (hS : ∀ ρ ν : ℝ, 0 ≤ ρ → 0 ≤ ν →
      w0 * relu (x0 * ρ + y0 * ν) + w1 * relu (x1 * ρ + y1 * ν) +
        w2 * relu (x2 * ρ + y2 * ν) = ρ - ν) :
    Conn2 (![x0, x1, x2], ![y0, y1, y2], ![w0, w1, w2])
      (![x0 + r * x1, x1, x2], ![y0 + r * y1, y1, y2], ![w0, 0, w2]) := by
  apply conn2_seg3
  intro t ht _ ρ ν hρ hν
  have h := hS ρ ν hρ hν
  have p0 : 0 ≤ x0 * ρ + y0 * ν := add_nonneg (mul_nonneg hx0 hρ) (mul_nonneg hy0 hν)
  have p1 : 0 ≤ x1 * ρ + y1 * ν := add_nonneg (mul_nonneg hx1 hρ) (mul_nonneg hy1 hν)
  have e0 : (x0 + t * (x0 + r * x1 - x0)) * ρ + (y0 + t * (y0 + r * y1 - y0)) * ν =
      (x0 * ρ + y0 * ν) + t * r * (x1 * ρ + y1 * ν) := by ring
  have e1 : (x1 + t * (x1 - x1)) * ρ + (y1 + t * (y1 - y1)) * ν = x1 * ρ + y1 * ν := by ring
  have e2 : (x2 + t * (x2 - x2)) * ρ + (y2 + t * (y2 - y2)) * ν = x2 * ρ + y2 * ν := by ring
  have p0' : 0 ≤ (x0 * ρ + y0 * ν) + t * r * (x1 * ρ + y1 * ν) :=
    add_nonneg p0 (mul_nonneg (mul_nonneg ht hr) p1)
  rw [relu_of_nonneg p0, relu_of_nonneg p1] at h
  rw [e0, e1, e2, relu_of_nonneg p0', relu_of_nonneg p1]
  linear_combination h + (t * (x1 * ρ + y1 * ν)) * hw

/-- A signed pair absorbs a third neuron with nonnegative row. -/
lemma signed_absorb (x0 x2 y0 y2 w0 w2 c g1 g2 : ℝ) (hc : c < 0) (hx2 : 0 ≤ x2)
    (hy2 : 0 ≤ y2) (hg1 : w0 * g1 = w2 * x2) (hg2 : w0 * g2 = w2 * y2)
    (hS : ∀ ρ ν : ℝ, 0 ≤ ρ → 0 ≤ ν →
      w0 * relu (x0 * ρ + y0 * ν) + (w0 / c) * relu (c * x0 * ρ + c * y0 * ν) +
        w2 * relu (x2 * ρ + y2 * ν) = ρ - ν) :
    Conn2 (![x0, c * x0, x2], ![y0, c * y0, y2], ![w0, w0 / c, w2])
      (![x0 + g1, c * (x0 + g1), x2], ![y0 + g2, c * (y0 + g2), y2], ![w0, w0 / c, 0]) := by
  apply conn2_seg3
  intro t _ _ ρ ν hρ hν
  have h := hS ρ ν hρ hν
  have p2 : 0 ≤ x2 * ρ + y2 * ν := add_nonneg (mul_nonneg hx2 hρ) (mul_nonneg hy2 hν)
  have e0 : (x0 + t * (x0 + g1 - x0)) * ρ + (y0 + t * (y0 + g2 - y0)) * ν =
      (x0 + t * g1) * ρ + (y0 + t * g2) * ν := by ring
  have e1 : (c * x0 + t * (c * (x0 + g1) - c * x0)) * ρ +
      (c * y0 + t * (c * (y0 + g2) - c * y0)) * ν =
      c * ((x0 + t * g1) * ρ + (y0 + t * g2) * ν) := by ring
  have e1' : c * x0 * ρ + c * y0 * ν = c * (x0 * ρ + y0 * ν) := by ring
  have e2 : (x2 + t * (x2 - x2)) * ρ + (y2 + t * (y2 - y2)) * ν = x2 * ρ + y2 * ν := by ring
  have s0 := relu_signed w0 c (x0 * ρ + y0 * ν) hc
  have st := relu_signed w0 c ((x0 + t * g1) * ρ + (y0 + t * g2) * ν) hc
  rw [e1', relu_of_nonneg p2] at h
  rw [e0, e1, e2, relu_of_nonneg p2]
  linear_combination h + st - s0 + (t * ρ) * hg1 + (t * ν) * hg2

/-- From a split representation with an unused neuron to the canonical signed one. -/
lemma split_to_can3 (p1 p2 n1 n2 : ℝ) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hn1 : 0 ≤ n1)
    (hn2 : 0 ≤ n2) (h1 : p1 - n1 = 1) (h2 : p2 - n2 = -1) :
    Conn2 (![p1, n1, 0], ![p2, n2, 0], ![1, -1, 0]) can3 := by
  have sa : Conn2 (![p1, n1, 0], ![p2, n2, 0], ![1, -1, 0])
      (![p1, n1, -n1], ![p2, n2, -n2], ![1, -1, 0]) := by
    apply conn2_seg3
    intro t _ _ ρ ν hρ hν
    have q0 : 0 ≤ p1 * ρ + p2 * ν := add_nonneg (mul_nonneg hp1 hρ) (mul_nonneg hp2 hν)
    have q1 : 0 ≤ n1 * ρ + n2 * ν := add_nonneg (mul_nonneg hn1 hρ) (mul_nonneg hn2 hν)
    have e0 : (p1 + t * (p1 - p1)) * ρ + (p2 + t * (p2 - p2)) * ν = p1 * ρ + p2 * ν := by ring
    have e1 : (n1 + t * (n1 - n1)) * ρ + (n2 + t * (n2 - n2)) * ν = n1 * ρ + n2 * ν := by ring
    rw [e0, e1, relu_of_nonneg q0, relu_of_nonneg q1]
    linear_combination ρ * h1 + ν * h2
  have sb : Conn2 (![p1, n1, -n1], ![p2, n2, -n2], ![1, -1, 0])
      (![p1, n1, -n1], ![p2, n2, -n2], ![1, -1, 1]) := by
    apply conn2_seg3
    intro t _ _ ρ ν hρ hν
    have q0 : 0 ≤ p1 * ρ + p2 * ν := add_nonneg (mul_nonneg hp1 hρ) (mul_nonneg hp2 hν)
    have q1 : 0 ≤ n1 * ρ + n2 * ν := add_nonneg (mul_nonneg hn1 hρ) (mul_nonneg hn2 hν)
    have e0 : (p1 + t * (p1 - p1)) * ρ + (p2 + t * (p2 - p2)) * ν = p1 * ρ + p2 * ν := by ring
    have e1 : (n1 + t * (n1 - n1)) * ρ + (n2 + t * (n2 - n2)) * ν = n1 * ρ + n2 * ν := by ring
    have e2 : (-n1 + t * (-n1 - -n1)) * ρ + (-n2 + t * (-n2 - -n2)) * ν =
        -(n1 * ρ + n2 * ν) := by ring
    rw [e0, e1, e2, relu_of_nonneg q0, relu_of_nonneg q1,
      relu_of_nonpos (neg_nonpos.mpr q1)]
    linear_combination ρ * h1 + ν * h2
  have sc : Conn2 (![p1, n1, -n1], ![p2, n2, -n2], ![1, -1, 1])
      (![0, -1, 1], ![0, 1, -1], ![1, -1, 1]) := by
    apply conn2_seg3
    intro t _ ht1 ρ ν hρ hν
    have q0 : 0 ≤ p1 * ρ + p2 * ν := add_nonneg (mul_nonneg hp1 hρ) (mul_nonneg hp2 hν)
    have e0 : (p1 + t * (0 - p1)) * ρ + (p2 + t * (0 - p2)) * ν =
        (1 - t) * (p1 * ρ + p2 * ν) := by ring
    have e1 : (n1 + t * (-1 - n1)) * ρ + (n2 + t * (1 - n2)) * ν =
        -((-n1 + t * (1 - -n1)) * ρ + (-n2 + t * (-1 - -n2)) * ν) := by ring
    have q0' : 0 ≤ (1 - t) * (p1 * ρ + p2 * ν) := mul_nonneg (by linarith) q0
    have hs := relu_sub_relu_neg ((-n1 + t * (1 - -n1)) * ρ + (-n2 + t * (-1 - -n2)) * ν)
    rw [e0, e1, relu_of_nonneg q0']
    linear_combination hs + (ρ - t * ρ) * h1 + (ν - t * ν) * h2
  have sd : Conn2 (![0, -1, 1], ![0, 1, -1], ![1, -1, 1])
      (![0, -1, 1], ![0, 1, -1], ![0, -1, 1]) := by
    apply conn2_seg3
    intro t _ _ ρ ν _ _
    have e0 : ((0:ℝ) + t * (0 - 0)) * ρ + (0 + t * (0 - 0)) * ν = 0 := by ring
    have e1 : ((-1:ℝ) + t * (-1 - -1)) * ρ + (1 + t * (1 - 1)) * ν = -(ρ - ν) := by ring
    have e2 : ((1:ℝ) + t * (1 - 1)) * ρ + (-1 + t * (-1 - -1)) * ν = ρ - ν := by ring
    have hs := relu_sub_relu_neg (ρ - ν)
    rw [e0, e1, e2, relu_of_nonpos (le_refl (0:ℝ))]
    linear_combination hs
  have se := conn2_reorder (![0, -1, 1] : Fin 3 → ℝ) ![0, 1, -1] ![0, -1, 1] 2 1 0
    (by decide) (by decide) (by decide)
  exact sa.trans (sb.trans (sc.trans (sd.trans se)))

end MaxCaterpillar.Fiber.C64
