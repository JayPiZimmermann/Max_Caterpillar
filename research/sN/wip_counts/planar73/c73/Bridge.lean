import research.sN.wip_counts.planar73.c73.Family
import research.sN.wip_counts.planar73.c73.Scalar

/-! # The seven-row bridge between the signed and the split base reconstruction

At widths (6,3) the fixed-code slice `Fiber.pairedNet g h` has a coefficient gap
(`Fiber.pairedNet_negative_base_coefficient_gap`). With one additional first-hidden-layer
row the two sides are joined by an explicit path of exact networks:

1. switch on the row `x₂` (outgoing weights zero), then give it weight `s ∈ [0,1]` in the
   negative base neuron;
2. rotate the row to `x₂ - u x₃`, `u ∈ [0,1]`, while the positive base neuron loses its
   `relu (-x₃)` term;
3. at `u = 1` the row duplicates the `x₂ - x₃` row; merge the two coefficients;
4. switch the row off again.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73.C73

open BigOperators Frontier MaxCaterpillar.Fiber.Padding

theorem sum6_lit (g0 g1 g2 g3 g4 g5 : ℝ) (x : Point 4) :
    (∑ j, (![g0, g1, g2, g3, g4, g5] : Fin 6 → ℝ) j * pairedFeatures x j) =
      g0 * relu (x 0 - x 1) + g1 * relu (x 2 - x 3) + g2 * relu (x 1) + g3 * relu (-x 1) +
        g4 * relu (x 3) + g5 * relu (-x 3) := by
  rw [Fin.sum_univ_six]
  rfl

theorem lin_lit (r0 r1 r2 r3 : ℝ) (x : Point 4) :
    lin ![r0, r1, r2, r3] x = r0 * x 0 + r1 * x 1 + r2 * x 2 + r3 * x 3 := by
  unfold lin
  rw [Fin.sum_univ_four]
  rfl

/-- With zero seventh coefficients the base identity is the one of widths (6,3). -/
theorem baseExact_of_pairedNet (r : Point 4) {g h : Fin 6 → ℝ}
    (he : ∀ x, (pairedNet g h).eval x = Maximum 4 x) : BaseExact r g h 0 0 := by
  intro x
  have := (pairedNet_exact_iff_base g h).mp he x
  simpa only [zero_mul, add_zero] using this

/-- The signed base rows of `Frontier.maxFourNet`. -/
def gS : Fin 6 → ℝ := ![0, 1, 0, 0, 1, -1]
def hS : Fin 6 → ℝ := ![0, -1, 0, 0, -1, 1]
/-- The positive base row of the split reconstruction. -/
def gP : Fin 6 → ℝ := ![0, 1, 0, 0, 1, 0]
def hP : Fin 6 → ℝ := ![0, 0, 0, 0, 0, 1]

theorem signedSlackNet_zero : signedSlackNet 0 = pairedNet gS hS := by
  unfold signedSlackNet gS hS
  rw [zero_sub]

theorem maxFourNet_eq : maxFourNet = pairedNet gS hS := rfl

theorem hybridNet_one (μ : ℝ) : hybridNet 1 μ = pairedNet gP ![0, 0, 0, 0, μ, 1] := by
  unfold hybridNet gP
  rw [sub_self]

theorem splitNet_zero : splitNet 0 = pairedNet gP hP := by
  unfold splitNet gP hP
  simp only [Pi.zero_apply, add_zero]

theorem exact_signed : ∀ x, (pairedNet gS hS).eval x = Maximum 4 x := by
  rw [← signedSlackNet_zero]
  exact signedSlackNet_eval 0 zero_le_one

theorem exact_hybrid (μ : ℝ) (hμ : μ ≤ 0) :
    ∀ x, (pairedNet gP ![0, 0, 0, 0, μ, 1]).eval x = Maximum 4 x := by
  rw [← hybridNet_one]
  exact hybridNet_eval 1 μ le_rfl hμ

/-! ## The base identities along the path -/

theorem base_seg1 (r : Point 4) : BaseExact r gS hS 0 0 :=
  baseExact_of_pairedNet r exact_signed

theorem base_seg2 (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    BaseExact ![0, 0, 1, 0] gS hS 0 s := by
  intro x
  unfold gS hS
  rw [sum6_lit, sum6_lit]
  exact seg2 s (x 2) (x 3) (lin ![0, 0, 1, 0] x) _ _ (by rw [lin_lit]; ring) (by ring)
    (by ring) h0 h1

theorem base_seg3 (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    BaseExact ![0, 0, 1, -u] ![0, 1, 0, 0, 1, u - 1] hS 0 1 := by
  intro x
  unfold hS
  rw [sum6_lit, sum6_lit]
  exact seg3 u (x 2) (x 3) (lin ![0, 0, 1, -u] x) _ _ (by rw [lin_lit]; ring) (by ring)
    (by ring) h0 h1

theorem base_seg4 (t μ : ℝ) (hμ : μ ≤ 0) :
    BaseExact ![0, 0, 1, -1] gP ![0, -t, 0, 0, μ, 1] 0 t := by
  intro x
  unfold gP
  rw [sum6_lit, sum6_lit]
  exact seg4 t μ (x 2) (x 3) (lin ![0, 0, 1, -1] x) _ _ (by rw [lin_lit]; ring) (by ring)
    (by ring) hμ

theorem base_seg5 (r : Point 4) (μ : ℝ) (hμ : μ ≤ 0) :
    BaseExact r gP ![0, 0, 0, 0, μ, 1] 0 0 :=
  baseExact_of_pairedNet r (exact_hybrid μ hμ)

/-! ## Continuity of literal vectors -/

theorem continuous_vec4 {a b c d : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun t => (![a t, b t, c t, d t] : Fin 4 → ℝ)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

theorem continuous_vec6 {a b c d e f : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (he : Continuous e) (hf : Continuous f) :
    Continuous (fun t => (![a t, b t, c t, d t, e t, f t] : Fin 6 → ℝ)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf

/-! ## The five segments -/

/-- Segment 1: switch on the row `x₂` with zero outgoing weights. -/
theorem joined_seg1 :
    Joined (paired7Fiber 0 gS hS 0 0 (base_seg1 0))
      (paired7Fiber ![0, 0, 1, 0] gS hS 0 0 (base_seg1 _)) := by
  have h := joined_paired7 (fun t => ![0, 0, t, 0]) (fun _ => gS) (fun _ => hS)
    (fun _ => 0) (fun _ => 0)
    (continuous_vec4 continuous_const continuous_const continuous_id continuous_const)
    continuous_const continuous_const continuous_const continuous_const
    (fun t _ _ => base_seg1 _)
  have e : (![0, 0, (0 : ℝ), 0] : Point 4) = 0 := by
    funext i; fin_cases i <;> rfl
  simpa only [e] using h

/-- Segment 2: weight `s ∈ [0,1]` of the row `x₂` in the negative base neuron. -/
theorem joined_seg2 :
    Joined (paired7Fiber ![0, 0, 1, 0] gS hS 0 0 (base_seg1 _))
      (paired7Fiber ![0, 0, 1, 0] gS hS 0 1 (base_seg2 1 zero_le_one le_rfl)) :=
  joined_paired7 (fun _ => ![0, 0, 1, 0]) (fun _ => gS) (fun _ => hS)
    (fun _ => 0) (fun t => t) continuous_const continuous_const continuous_const
    continuous_const continuous_id (fun t h0 h1 => base_seg2 t h0 h1)

/-- Segment 3: rotate the row from `x₂` to `x₂ - x₃`. -/
theorem joined_seg3 :
    Joined (paired7Fiber ![0, 0, 1, -0] ![0, 1, 0, 0, 1, 0 - 1] hS 0 1
        (base_seg3 0 le_rfl zero_le_one))
      (paired7Fiber ![0, 0, 1, -1] ![0, 1, 0, 0, 1, 1 - 1] hS 0 1
        (base_seg3 1 zero_le_one le_rfl)) :=
  joined_paired7 (fun u => ![0, 0, 1, -u]) (fun u => ![0, 1, 0, 0, 1, u - 1]) (fun _ => hS)
    (fun _ => 0) (fun _ => 1)
    (continuous_vec4 continuous_const continuous_const continuous_const continuous_neg)
    (continuous_vec6 continuous_const continuous_const continuous_const continuous_const
      continuous_const (continuous_id.sub continuous_const))
    continuous_const continuous_const continuous_const (fun u h0 h1 => base_seg3 u h0 h1)

/-- Segment 4: merge the duplicate row into the `x₂ - x₃` row (`t` from `1` to `0`) and
slide the `relu x₃` coefficient from `-1` to `0`. -/
theorem joined_seg4 :
    Joined (paired7Fiber ![0, 0, 1, -1] gP ![0, -(1 - 0), 0, 0, 0 - 1, 1] 0 (1 - 0)
        (base_seg4 _ _ (by norm_num)))
      (paired7Fiber ![0, 0, 1, -1] gP ![0, -(1 - 1), 0, 0, 1 - 1, 1] 0 (1 - 1)
        (base_seg4 _ _ (by norm_num))) :=
  joined_paired7 (fun _ => ![0, 0, 1, -1]) (fun _ => gP)
    (fun t => ![0, -(1 - t), 0, 0, t - 1, 1]) (fun _ => 0) (fun t => 1 - t)
    continuous_const continuous_const
    (continuous_vec6 continuous_const (continuous_const.sub continuous_id).neg continuous_const
      continuous_const (continuous_id.sub continuous_const) continuous_const)
    continuous_const (continuous_const.sub continuous_id)
    (fun t _ h1 => base_seg4 _ _ (by linarith))

/-- Segment 5: switch the row off. -/
theorem joined_seg5 :
    Joined (paired7Fiber ![0, 0, 1 - 0, -(1 - 0)] gP ![0, 0, 0, 0, 0, 1] 0 0
        (base_seg5 _ 0 le_rfl))
      (paired7Fiber ![0, 0, 1 - 1, -(1 - 1)] gP ![0, 0, 0, 0, 0, 1] 0 0
        (base_seg5 _ 0 le_rfl)) :=
  joined_paired7 (fun t => ![0, 0, 1 - t, -(1 - t)]) (fun _ => gP)
    (fun _ => ![0, 0, 0, 0, 0, 1]) (fun _ => 0) (fun _ => 0)
    (continuous_vec4 continuous_const continuous_const (continuous_const.sub continuous_id)
      (continuous_const.sub continuous_id).neg)
    continuous_const continuous_const continuous_const continuous_const
    (fun _ _ _ => base_seg5 _ 0 le_rfl)

/-- Two `paired7Fiber` points with equal parameters are equal. -/
theorem paired7Fiber_congr {r r' : Point 4} {g g' h h' : Fin 6 → ℝ} {a a' b b' : ℝ}
    (hr : r = r') (hg : g = g') (hh : h = h') (ha : a = a') (hb : b = b')
    (H : BaseExact r g h a b) (H' : BaseExact r' g' h' a' b') :
    paired7Fiber r g h a b H = paired7Fiber r' g' h' a' b' H' := by
  subst hr hg hh ha hb
  rfl

/-- **The bridge.** The padded signed network and the padded split network are joined by a
path inside the exact fiber of widths (7,3). -/
theorem joined_signed_split_7_3 :
    Joined (paired7Fiber 0 gS hS 0 0 (base_seg1 0))
      (paired7Fiber 0 gP hP 0 0 (baseExact_of_pairedNet 0 (by
        rw [← splitNet_zero]; exact splitNet_eval 0 (fun _ => le_rfl)))) := by
  have e23 : paired7Fiber ![0, 0, 1, 0] gS hS 0 1 (base_seg2 1 zero_le_one le_rfl) =
      paired7Fiber ![0, 0, 1, -0] ![0, 1, 0, 0, 1, 0 - 1] hS 0 1
        (base_seg3 0 le_rfl zero_le_one) :=
    paired7Fiber_congr (by rw [neg_zero]) (by unfold gS; rw [zero_sub]) rfl rfl rfl _ _
  have e34 : paired7Fiber ![0, 0, 1, -1] ![0, 1, 0, 0, 1, 1 - 1] hS 0 1
        (base_seg3 1 zero_le_one le_rfl) =
      paired7Fiber ![0, 0, 1, -1] gP ![0, -(1 - 0), 0, 0, 0 - 1, 1] 0 (1 - 0)
        (base_seg4 _ _ (by norm_num)) :=
    paired7Fiber_congr rfl (by unfold gP; rw [sub_self])
      (by unfold hS; rw [sub_zero, zero_sub]) rfl (by rw [sub_zero]) _ _
  have e45 : paired7Fiber ![0, 0, 1, -1] gP ![0, -(1 - 1), 0, 0, 1 - 1, 1] 0 (1 - 1)
        (base_seg4 _ _ (by norm_num)) =
      paired7Fiber ![0, 0, 1 - 0, -(1 - 0)] gP ![0, 0, 0, 0, 0, 1] 0 0
        (base_seg5 _ 0 le_rfl) :=
    paired7Fiber_congr (by rw [sub_zero]) rfl (by rw [sub_self, neg_zero]) rfl
      (by rw [sub_self]) _ _
  have e5 : paired7Fiber ![0, 0, 1 - 1, -(1 - 1)] gP ![0, 0, 0, 0, 0, 1] 0 0
        (base_seg5 _ 0 le_rfl) =
      paired7Fiber 0 gP hP 0 0 (baseExact_of_pairedNet 0 (by
        rw [← splitNet_zero]; exact splitNet_eval 0 (fun _ => le_rfl))) :=
    paired7Fiber_congr (by
      rw [sub_self, neg_zero]; funext i; fin_cases i <;> rfl) rfl rfl rfl rfl _ _
  have j1 := joined_seg1
  have j2 := joined_seg2
  have j3 := joined_seg3
  have j4 := joined_seg4
  have j5 := joined_seg5
  rw [e23] at j2
  rw [e34] at j3
  rw [e45] at j4
  rw [e5] at j5
  exact (((j1.trans j2).trans j3).trans j4).trans j5

end MaxCaterpillar.Fiber.WipPlanar73.C73
