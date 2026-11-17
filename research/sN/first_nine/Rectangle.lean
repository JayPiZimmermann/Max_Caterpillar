import MaxCaterpillar.Frontier.StarCertificate.CreasePositive
import research.sN.first_nine.Defs

/-!
# The rectangle obstruction for the bowtie first hidden layer

This file proves `BowtieRectangle`: no function of the form "linear in the six bowtie
features `σ(u), σ(v), σ(s), σ(t), σ(u - v), σ(s - t)` plus a finite signed sum of ReLUs of
linear forms in those features" equals `max(0, u, v, s, t)` on all of `ℝ⁴`.

## Outline

We only use four open corner regions of `(u, v, s, t)`-space, each parametrized by the
strictly positive cone `g 0, g 1, g 2, g 3 > 0` ("gap coordinates"):

* first block, corner `P₁`: `u = g 0`, `v = g 0 + g 1`, so
  `σ(u) = g 0`, `σ(v) = g 0 + g 1`, `σ(u - v) = 0`;
* first block, corner `Q₁`: `u = g 0`, `v = - g 1`, so
  `σ(u) = g 0`, `σ(v) = 0`, `σ(u - v) = g 0 + g 1`;
* second block, corner `P₂`: `s = g 2`, `t = g 2 + g 3`, so
  `σ(s) = g 2`, `σ(t) = g 2 + g 3`, `σ(s - t) = 0`;
* second block, corner `Q₂`: `s = g 2`, `t = - g 3`, so
  `σ(s) = g 2`, `σ(t) = 0`, `σ(s - t) = g 2 + g 3`.

On each of the four products every second-hidden-layer preactivation is a linear form
`A * g 0 + X * (g 0 + g 1) + D * g 2 + Y * (g 2 + g 3)`, where `A, D` are the coefficients of
the shared features `σ(u), σ(s)` and `X, Y` are the coefficients of `σ(v)` or `σ(u - v)`,
respectively of `σ(t)` or `σ(s - t)`.  The target is, respectively,

* `P₁ × P₂`: `(g 2 + g 3) + σ((g 0 + g 1) - (g 2 + g 3))`,
* `P₁ × Q₂`: `g 2 + σ((g 0 + g 1) - g 2)`,
* `Q₁ × P₂`: `(g 2 + g 3) + σ(g 0 - (g 2 + g 3))`,
* `Q₁ × Q₂`: `g 2 + σ(g 0 - g 2)`.

The *selected class* consists of the forms with `A ≠ 0` and `D = -A`.  The `cornerScore` of
such a form is `|A| * score (X / A) (Y / A)` with `score x y = [0 ≤ x] - [1 ≤ y]`, and the
corner score of every other form is zero.

* `score_balance`: if a finite signed sum of ReLUs of such forms is affine on the positive
  cone, its total corner score vanishes.  Forms of the selected class with the same
  normalized pair `(x, y)` are exactly the nonzero multiples of one form; when that form
  changes sign on the cone its class has total signed amplitude zero by
  `positive_gap_parallel_crease_cancel`, and when it has a fixed sign the score vanishes.
* `corner_balance`: hence on each corner the total corner score of the network equals the
  corner score of the target crease, which is `0, 0, 0, 1` on the four corners.
* The alternating sum of the four corner scores of one unit vanishes (`score_rectangle`),
  because the selected class does not depend on the corner and the score is a function of
  `x` plus a function of `y`.  Summing gives `0 = 1`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Frontier.FirstNine

open BigOperators
open MaxCaterpillar.Frontier.StarCertificate

/-! All auxiliary declarations live in the namespace `Rectangle`, so that they cannot clash
with the other files of the `FirstNine` development; only `bowtieRectangle` is exported. -/
namespace Rectangle

/-! ## The score -/

/-- The curvature score of a normalized parameter pair. -/
noncomputable def score (x y : ℝ) : ℝ :=
  (if 0 ≤ x then 1 else 0) - (if 1 ≤ y then 1 else 0)

lemma score_fixed_positive {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) : score x y = 0 := by
  simp [score, hx, hy]

lemma score_fixed_negative {x y : ℝ} (hx : x ≤ -1) (hy : y ≤ 0) : score x y = 0 := by
  have hx' : ¬ 0 ≤ x := by linarith
  have hy' : ¬ 1 ≤ y := by linarith
  simp [score, hx', hy']

/-- The score is a function of `x` plus a function of `y`. -/
lemma score_rectangle (a c b d : ℝ) :
    score a b - score a d - score c b + score c d = 0 := by
  unfold score
  ring

lemma score_zero_zero : score 0 0 = 1 := by norm_num [score]

/-! ## Linear forms on a corner in gap coordinates -/

/-- The coefficient vector, in gap coordinates `g`, of the linear form
`A * g 0 + X * (g 0 + g 1) + D * g 2 + Y * (g 2 + g 3)`. -/
def gapVec (A X D Y : ℝ) : Point 4 := ![A + X, X, D + Y, Y]

lemma lin_gapVec (A X D Y : ℝ) (g : Point 4) :
    lin (gapVec A X D Y) g = A * g 0 + X * (g 0 + g 1) + D * g 2 + Y * (g 2 + g 3) := by
  have e0 : gapVec A X D Y 0 = A + X := rfl
  have e1 : gapVec A X D Y 1 = X := rfl
  have e2 : gapVec A X D Y 2 = D + Y := rfl
  have e3 : gapVec A X D Y 3 = Y := rfl
  unfold lin
  rw [Fin.sum_univ_four, e0, e1, e2, e3]
  ring

/-- A form is a multiple of the normalized form with parameters `(x, y)` exactly when its
shared coefficients are opposite and its two other coefficients are the corresponding
multiples of `x` and `y`. -/
lemma gapVec_eq_smul_iff (A X D Y a x y : ℝ) :
    gapVec A X D Y = a • gapVec 1 x (-1) y ↔ A = a ∧ X = a * x ∧ D = -a ∧ Y = a * y := by
  constructor
  · intro h
    have h0 : A + X = a * (1 + x) := congrFun h 0
    have h1 : X = a * x := congrFun h 1
    have h2 : D + Y = a * (-1 + y) := congrFun h 2
    have h3 : Y = a * y := congrFun h 3
    refine ⟨by linarith, h1, by linarith, h3⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    funext j
    fin_cases j
    · show A + A * x = A * (1 + x)
      ring
    · show A * x = A * x
      rfl
    · show -A + A * y = A * (-1 + y)
      ring
    · show A * y = A * y
      rfl

/-- The corner score of the form `A * g 0 + X * (g 0 + g 1) + D * g 2 + Y * (g 2 + g 3)`:
forms outside the selected class `A ≠ 0`, `D = -A` have score zero. -/
noncomputable def cornerScore (A X D Y : ℝ) : ℝ :=
  if A ≠ 0 ∧ D = -A then |A| * score (X / A) (Y / A) else 0

/-! ## The score of a finite ReLU sum that is affine on a corner -/

/-- If a finite signed sum of ReLUs of linear forms agrees with an affine function on the
positive cone of gap coordinates, then its total corner score vanishes. -/
theorem score_balance {ι : Type} [Fintype ι] (c A X D Y : ι → ℝ) (l : Point 4) (β : ℝ)
    (h : ∀ g : Point 4, (∀ j, 0 < g j) →
      lin l g + β = ∑ i, c i * relu (lin (gapVec (A i) (X i) (D i) (Y i)) g)) :
    ∑ i, c i * cornerScore (A i) (X i) (D i) (Y i) = 0 := by
  classical
  -- the selected class and its normalized parameters
  obtain ⟨Sel, hSel⟩ : ∃ Sel : Finset ι, ∀ i, i ∈ Sel ↔ (A i ≠ 0 ∧ D i = -A i) :=
    ⟨Finset.univ.filter fun i => A i ≠ 0 ∧ D i = -A i, fun i => by simp⟩
  obtain ⟨par, hpar⟩ : ∃ par : ι → ℝ × ℝ, ∀ i, par i = (X i / A i, Y i / A i) :=
    ⟨fun i => (X i / A i, Y i / A i), fun _ => rfl⟩
  have h1 : ∑ i, c i * cornerScore (A i) (X i) (D i) (Y i) =
      ∑ i in Sel, c i * |A i| * score (par i).1 (par i).2 := by
    have hfilter : Sel = Finset.univ.filter fun i => A i ≠ 0 ∧ D i = -A i := by
      ext i
      simp [hSel]
    rw [hfilter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold cornerScore
    rw [hpar]
    split_ifs
    · ring
    · ring
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := par) (t := Sel.image par)
    (fun i hi => Finset.mem_image_of_mem par hi)]
  refine Finset.sum_eq_zero ?_
  rintro ⟨x, y⟩ -
  have h2 : ∑ i in Sel.filter (fun i => par i = (x, y)),
        c i * |A i| * score (par i).1 (par i).2 =
      (∑ i in Sel.filter (fun i => par i = (x, y)), c i * |A i|) * score x y := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [h2]
  by_cases hfix : (0 ≤ x ∧ 1 ≤ y) ∨ (x ≤ -1 ∧ y ≤ 0)
  · -- the normalized form has a fixed sign on the corner: the score vanishes
    rcases hfix with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [score_fixed_positive hx hy, mul_zero]
    · rw [score_fixed_negative hx hy, mul_zero]
  · -- the normalized form changes sign on the corner: its class cancels
    have hneg : ∃ a, gapVec 1 x (-1) y a < 0 := by
      by_cases hx : x < 0
      · exact ⟨1, hx⟩
      · refine ⟨2, ?_⟩
        have hy : y < 1 := by
          by_contra hy
          exact hfix (Or.inl ⟨not_lt.mp hx, not_lt.mp hy⟩)
        show -1 + y < 0
        linarith
    have hpos : ∃ a, 0 < gapVec 1 x (-1) y a := by
      by_cases hx : -1 < x
      · refine ⟨0, ?_⟩
        show 0 < 1 + x
        linarith
      · refine ⟨3, ?_⟩
        have hy : 0 < y := by
          by_contra hy
          exact hfix (Or.inr ⟨not_lt.mp hx, not_lt.mp hy⟩)
        exact hy
    obtain ⟨J, hJ⟩ : ∃ J : Finset ι, ∀ i, i ∈ J ↔
        gapVec (A i) (X i) (D i) (Y i) = A i • gapVec 1 x (-1) y :=
      ⟨Finset.univ.filter fun i =>
        gapVec (A i) (X i) (D i) (Y i) = A i • gapVec 1 x (-1) y, fun i => by simp⟩
    have hbal : ∑ i in J, c i * |A i| = 0 :=
      positive_gap_parallel_crease_cancel
        (fun i => gapVec (A i) (X i) (D i) (Y i)) c l β h (gapVec 1 x (-1) y) hneg hpos J A
        (fun i hi => (hJ i).mp hi)
        (by
          rintro i hi ⟨a, ha⟩
          obtain ⟨rfl, -, -, -⟩ := (gapVec_eq_smul_iff _ _ _ _ _ _ _).mp ha
          exact hi ((hJ i).mpr ha))
    have h3 : ∑ i in Sel.filter (fun i => par i = (x, y)), c i * |A i| =
        ∑ i in J, c i * |A i| := by
      refine Finset.sum_subset ?_ ?_
      · intro i hi
        obtain ⟨hiS, hip⟩ := Finset.mem_filter.mp hi
        obtain ⟨hA, hD⟩ := (hSel i).mp hiS
        rw [hpar] at hip
        have hx : X i / A i = x := congrArg Prod.fst hip
        have hy : Y i / A i = y := congrArg Prod.snd hip
        refine (hJ i).mpr ((gapVec_eq_smul_iff _ _ _ _ _ _ _).mpr ⟨rfl, ?_, hD, ?_⟩)
        · rw [← hx, mul_div_cancel' _ hA]
        · rw [← hy, mul_div_cancel' _ hA]
      · intro i hi hni
        by_cases hA : A i = 0
        · rw [hA, abs_zero, mul_zero]
        · exfalso
          apply hni
          obtain ⟨-, hX, hD, hY⟩ := (gapVec_eq_smul_iff _ _ _ _ _ _ _).mp ((hJ i).mp hi)
          refine Finset.mem_filter.mpr ⟨(hSel i).mpr ⟨hA, hD⟩, ?_⟩
          rw [hpar, hX, hY, mul_div_cancel_left _ hA, mul_div_cancel_left _ hA]
    rw [h3, hbal, zero_mul]

/-- On a corner, the total corner score of a finite ReLU sum that differs from a single
ReLU crease by a linear function equals the corner score of that crease. -/
theorem corner_balance {κ : Type} [Fintype κ] (d A X D Y : κ → ℝ) (p0 p1 p2 p3 : ℝ)
    (AT XT DT YT : ℝ)
    (h : ∀ g0 g1 g2 g3 : ℝ, 0 < g0 → 0 < g1 → 0 < g2 → 0 < g3 →
      relu (AT * g0 + XT * (g0 + g1) + DT * g2 + YT * (g2 + g3)) =
        (p0 * g0 + p1 * g1 + p2 * g2 + p3 * g3) +
          ∑ k, d k * relu (A k * g0 + X k * (g0 + g1) + D k * g2 + Y k * (g2 + g3))) :
    ∑ k, d k * cornerScore (A k) (X k) (D k) (Y k) = cornerScore AT XT DT YT := by
  have hb := score_balance (ι := Option κ)
    (fun o => o.elim (-1) d) (fun o => o.elim AT A) (fun o => o.elim XT X)
    (fun o => o.elim DT D) (fun o => o.elim YT Y) ![-p0, -p1, -p2, -p3] 0 ?_
  · rw [Fintype.sum_option] at hb
    simp only [Option.elim] at hb
    linarith
  · intro g hg
    rw [Fintype.sum_option]
    simp only [Option.elim, lin_gapVec]
    rw [h (g 0) (g 1) (g 2) (g 3) (hg 0) (hg 1) (hg 2) (hg 3)]
    have e0 : (![-p0, -p1, -p2, -p3] : Point 4) 0 = -p0 := rfl
    have e1 : (![-p0, -p1, -p2, -p3] : Point 4) 1 = -p1 := rfl
    have e2 : (![-p0, -p1, -p2, -p3] : Point 4) 2 = -p2 := rfl
    have e3 : (![-p0, -p1, -p2, -p3] : Point 4) 3 = -p3 := rfl
    unfold lin
    rw [Fin.sum_univ_four, e0, e1, e2, e3]
    ring

/-! ## The four corners -/

/-- The hypothetical representation, with the six features written out. -/
lemma feat_expand {κ : Type} [Fintype κ] (c : Fin 6 → ℝ) (d : κ → ℝ) (W : κ → Fin 6 → ℝ)
    (h : ∀ u v s t : ℝ, max 0 (max (max u v) (max s t)) =
        (∑ j, c j * bowtieFeat u v s t j) +
          ∑ k, d k * relu (∑ j, W k j * bowtieFeat u v s t j))
    (u v s t : ℝ) :
    max 0 (max (max u v) (max s t)) =
      (c 0 * relu u + c 1 * relu v + c 2 * relu s + c 3 * relu t +
          c 4 * relu (u - v) + c 5 * relu (s - t)) +
        ∑ k, d k * relu (W k 0 * relu u + W k 1 * relu v + W k 2 * relu s + W k 3 * relu t +
          W k 4 * relu (u - v) + W k 5 * relu (s - t)) := by
  have e0 : bowtieFeat u v s t 0 = relu u := rfl
  have e1 : bowtieFeat u v s t 1 = relu v := rfl
  have e2 : bowtieFeat u v s t 2 = relu s := rfl
  have e3 : bowtieFeat u v s t 3 = relu t := rfl
  have e4 : bowtieFeat u v s t 4 = relu (u - v) := rfl
  have e5 : bowtieFeat u v s t 5 = relu (s - t) := rfl
  have hh := h u v s t
  simp only [Fin.sum_univ_six, e0, e1, e2, e3, e4, e5] at hh
  exact hh

/-- The maximum of two numbers, the second one nonnegative, as a linear function plus a
ReLU crease. -/
lemma max_zero_max (a b : ℝ) (hb : 0 ≤ b) : max 0 (max a b) = b + relu (a - b) := by
  unfold relu
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, max_eq_right hb, max_eq_left (by linarith : a - b ≤ 0), add_zero]
  · rw [max_eq_left hab, max_eq_right (by linarith : (0 : ℝ) ≤ a),
      max_eq_right (by linarith : (0 : ℝ) ≤ a - b)]
    ring

end Rectangle

open Rectangle in
/-- **Rectangle obstruction.** No function of the form "linear in the six bowtie features
plus a finite signed sum of ReLUs of linear forms in those features" equals
`max(0, u, v, s, t)` for all real `u, v, s, t`. -/
theorem bowtieRectangle : BowtieRectangle := by
  intro κ _ c d W h
  have E := feat_expand c d W h
  -- corner `P₁ × P₂`: `u = g0`, `v = g0 + g1`, `s = g2`, `t = g2 + g3`
  have h11 : ∑ k, d k * cornerScore (W k 0) (W k 1) (W k 2) (W k 3) =
      cornerScore 0 1 0 (-1) := by
    refine corner_balance d _ _ _ _ (c 0 + c 1) (c 1) (c 2 + c 3 - 1) (c 3 - 1)
      0 1 0 (-1) ?_
    intro g0 g1 g2 g3 h0 h1 h2 h3
    have e := E g0 (g0 + g1) g2 (g2 + g3)
    rw [relu_of_nonneg h0.le, relu_of_nonneg (by linarith : (0 : ℝ) ≤ g0 + g1),
      relu_of_nonneg h2.le, relu_of_nonneg (by linarith : (0 : ℝ) ≤ g2 + g3),
      relu_of_nonpos (by linarith : g0 - (g0 + g1) ≤ 0),
      relu_of_nonpos (by linarith : g2 - (g2 + g3) ≤ 0),
      max_eq_right (by linarith : g0 ≤ g0 + g1), max_eq_right (by linarith : g2 ≤ g2 + g3),
      max_zero_max _ _ (by linarith : (0 : ℝ) ≤ g2 + g3)] at e
    have e1 : (0 : ℝ) * g0 + 1 * (g0 + g1) + 0 * g2 + -1 * (g2 + g3) =
        g0 + g1 - (g2 + g3) := by ring
    have e2 : ∀ k, W k 0 * g0 + W k 1 * (g0 + g1) + W k 2 * g2 + W k 3 * (g2 + g3) +
        W k 4 * 0 + W k 5 * 0 =
        W k 0 * g0 + W k 1 * (g0 + g1) + W k 2 * g2 + W k 3 * (g2 + g3) := fun k => by ring
    simp only [e2] at e
    rw [e1]
    linarith
  -- corner `P₁ × Q₂`: `u = g0`, `v = g0 + g1`, `s = g2`, `t = -g3`
  have h12 : ∑ k, d k * cornerScore (W k 0) (W k 1) (W k 2) (W k 5) =
      cornerScore 0 1 (-1) 0 := by
    refine corner_balance d _ _ _ _ (c 0 + c 1) (c 1) (c 2 + c 5 - 1) (c 5)
      0 1 (-1) 0 ?_
    intro g0 g1 g2 g3 h0 h1 h2 h3
    have e := E g0 (g0 + g1) g2 (-g3)
    rw [relu_of_nonneg h0.le, relu_of_nonneg (by linarith : (0 : ℝ) ≤ g0 + g1),
      relu_of_nonneg h2.le, relu_of_nonpos (by linarith : -g3 ≤ 0),
      relu_of_nonpos (by linarith : g0 - (g0 + g1) ≤ 0),
      relu_of_nonneg (by linarith : (0 : ℝ) ≤ g2 - -g3),
      max_eq_right (by linarith : g0 ≤ g0 + g1), max_eq_left (by linarith : -g3 ≤ g2),
      max_zero_max _ _ h2.le] at e
    have e1 : (0 : ℝ) * g0 + 1 * (g0 + g1) + -1 * g2 + 0 * (g2 + g3) =
        g0 + g1 - g2 := by ring
    have e2 : ∀ k, W k 0 * g0 + W k 1 * (g0 + g1) + W k 2 * g2 + W k 3 * 0 +
        W k 4 * 0 + W k 5 * (g2 - -g3) =
        W k 0 * g0 + W k 1 * (g0 + g1) + W k 2 * g2 + W k 5 * (g2 + g3) := fun k => by ring
    simp only [e2] at e
    rw [e1]
    linarith
  -- corner `Q₁ × P₂`: `u = g0`, `v = -g1`, `s = g2`, `t = g2 + g3`
  have h21 : ∑ k, d k * cornerScore (W k 0) (W k 4) (W k 2) (W k 3) =
      cornerScore 1 0 0 (-1) := by
    refine corner_balance d _ _ _ _ (c 0 + c 4) (c 4) (c 2 + c 3 - 1) (c 3 - 1)
      1 0 0 (-1) ?_
    intro g0 g1 g2 g3 h0 h1 h2 h3
    have e := E g0 (-g1) g2 (g2 + g3)
    rw [relu_of_nonneg h0.le, relu_of_nonpos (by linarith : -g1 ≤ 0),
      relu_of_nonneg h2.le, relu_of_nonneg (by linarith : (0 : ℝ) ≤ g2 + g3),
      relu_of_nonneg (by linarith : (0 : ℝ) ≤ g0 - -g1),
      relu_of_nonpos (by linarith : g2 - (g2 + g3) ≤ 0),
      max_eq_left (by linarith : -g1 ≤ g0), max_eq_right (by linarith : g2 ≤ g2 + g3),
      max_zero_max _ _ (by linarith : (0 : ℝ) ≤ g2 + g3)] at e
    have e1 : (1 : ℝ) * g0 + 0 * (g0 + g1) + 0 * g2 + -1 * (g2 + g3) =
        g0 - (g2 + g3) := by ring
    have e2 : ∀ k, W k 0 * g0 + W k 1 * 0 + W k 2 * g2 + W k 3 * (g2 + g3) +
        W k 4 * (g0 - -g1) + W k 5 * 0 =
        W k 0 * g0 + W k 4 * (g0 + g1) + W k 2 * g2 + W k 3 * (g2 + g3) := fun k => by ring
    simp only [e2] at e
    rw [e1]
    linarith
  -- corner `Q₁ × Q₂`: `u = g0`, `v = -g1`, `s = g2`, `t = -g3`
  have h22 : ∑ k, d k * cornerScore (W k 0) (W k 4) (W k 2) (W k 5) =
      cornerScore 1 0 (-1) 0 := by
    refine corner_balance d _ _ _ _ (c 0 + c 4) (c 4) (c 2 + c 5 - 1) (c 5)
      1 0 (-1) 0 ?_
    intro g0 g1 g2 g3 h0 h1 h2 h3
    have e := E g0 (-g1) g2 (-g3)
    rw [relu_of_nonneg h0.le, relu_of_nonpos (by linarith : -g1 ≤ 0),
      relu_of_nonneg h2.le, relu_of_nonpos (by linarith : -g3 ≤ 0),
      relu_of_nonneg (by linarith : (0 : ℝ) ≤ g0 - -g1),
      relu_of_nonneg (by linarith : (0 : ℝ) ≤ g2 - -g3),
      max_eq_left (by linarith : -g1 ≤ g0), max_eq_left (by linarith : -g3 ≤ g2),
      max_zero_max _ _ h2.le] at e
    have e1 : (1 : ℝ) * g0 + 0 * (g0 + g1) + -1 * g2 + 0 * (g2 + g3) = g0 - g2 := by ring
    have e2 : ∀ k, W k 0 * g0 + W k 1 * 0 + W k 2 * g2 + W k 3 * 0 +
        W k 4 * (g0 - -g1) + W k 5 * (g2 - -g3) =
        W k 0 * g0 + W k 4 * (g0 + g1) + W k 2 * g2 + W k 5 * (g2 + g3) := fun k => by ring
    simp only [e2] at e
    rw [e1]
    linarith
  -- the corner scores of the four target creases
  have v11 : cornerScore 0 1 0 (-1) = 0 := by simp [cornerScore]
  have v12 : cornerScore 0 1 (-1) 0 = 0 := by simp [cornerScore]
  have v21 : cornerScore 1 0 0 (-1) = 0 := by norm_num [cornerScore]
  have v22 : cornerScore 1 0 (-1) 0 = 1 := by norm_num [cornerScore, score]
  -- the rectangle identity for every unit
  have hrect : ∀ k,
      cornerScore (W k 0) (W k 1) (W k 2) (W k 3) -
        cornerScore (W k 0) (W k 1) (W k 2) (W k 5) -
        cornerScore (W k 0) (W k 4) (W k 2) (W k 3) +
        cornerScore (W k 0) (W k 4) (W k 2) (W k 5) = 0 := by
    intro k
    unfold cornerScore
    split_ifs
    · linear_combination |W k 0| *
        score_rectangle (W k 1 / W k 0) (W k 4 / W k 0) (W k 3 / W k 0) (W k 5 / W k 0)
    · ring
  have hsum : ∑ k, d k *
      (cornerScore (W k 0) (W k 1) (W k 2) (W k 3) -
        cornerScore (W k 0) (W k 1) (W k 2) (W k 5) -
        cornerScore (W k 0) (W k 4) (W k 2) (W k 3) +
        cornerScore (W k 0) (W k 4) (W k 2) (W k 5)) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [hrect k, mul_zero]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  rw [h11, h12, h21, h22, v11, v12, v21, v22] at hsum
  norm_num at hsum

#print axioms bowtieRectangle

end MaxCaterpillar.Frontier.FirstNine
