import research.sN.wip_counts.relay73.F2Zero
import research.sN.wip_counts.z4.Overlap
import research.sN.wip_counts.normal73z2.arch.Strata
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Convex.Topology

/-! # relay73 / Facets: the facets of `K+` (step `a2_facets`, route F1 of `z4/NOTES.md`)

Classes: `fhat_j = -A_j / s_j` for every row `j` with `s_j ≠ 0` (coordinate sum `-1`); the row
`j` switches along `y + t·1` at `t = fhat_j·y`. `K+ = {y : fhat_j·y ≤ 0 for every class}`.

* `hull_overlap` (any first width): the convex hulls of the classes of positive-sum rows and of
  negative-sum rows meet. Proof: `WipZ4.breakpoints_overlap` plus Hahn–Banach separation
  (`geometric_hahn_banach_compact_closed`).
* `z4_collinear`: at `z = 4` the nonzero-sum rows are `a, b` (same sign) and `k` (opposite
  sign), and `fhat_k ∈ [fhat_a, fhat_b]`: `fhat_P ∈ [fhat_N1, fhat_N2]` in the stratum
  `(1,4,2)`, `fhat_N ∈ [fhat_P1, fhat_P2]` in `(2,4,1)`.
* `z3_crossing`: at `z = 3` (stratum `(2,3,2)`) the segments `[fhat_P1, fhat_P2]` and
  `[fhat_N1, fhat_N2]` meet.
* `collinear_facets` (`SegFacets`): if every class lies on `[u_a, u_b]` (`u_a, u_b` classes), then
  `K+ = {u_a·y ≤ 0, u_b·y ≤ 0}`; `OnFacet u_a y ↔ u_a·y = 0 ∧ (u_b = u_a ∨ u_b·y < 0)`, i.e. at
  every point of the relatively open facet of the extreme class `u_a` exactly the rows of class
  `u_a` vanish and all other nonzero-sum rows are strictly negative (same for `u_b`); in
  `R^4/1`-coordinates `OnFacet u_a (x + (u_a·x)1) ↔ u_b = u_a ∨ u_b·x < u_a·x` (an open
  half-space); a class with a facet point is `u_a` or `u_b`; and the explicit test points
  `facetPt u_a u_b`, `facetPt u_b u_a` lie on the two facets.
* `crossing_facets` (`CrossFacets`): with crossing segments `[a1,a2] ∩ [b1,b2] ≠ ∅` and
  `fhat_b1, fhat_b2 ≠ fhat_a1`, `OnFacet (fhat a1) y ↔ fhat_a1·y = 0 ∧ fhat_b1·y < 0 ∧
  fhat_b2·y < 0` (the inequality of the partner `a2` is redundant); if `fhat_a1, fhat_b1, fhat_b2`
  are affinely independent (positive Gram determinant), the explicit point `crossPt` lies on it.
* Tests: `ex4` (`z = 4`, stratum `(2,4,1)`, middle class `= -e₃` = an extreme class) and `exo w`
  (`z = 3`, collinear classes `-e₁`, `u_w`).
* Receipt: `facets34`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipRelay73

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2

variable {h₁ : ℕ}

/-! ## Linear-form helpers -/

lemma lin_comm4 (a b : Point 4) : lin a b = lin b a := by
  unfold lin
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma lin_sub_left4 (a b x : Point 4) : lin (a - b) x = lin a x - lin b x := by
  simp only [lin, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma lin_self_pos4 {w : Point 4} (hw : w ≠ 0) : 0 < lin w w := by
  unfold lin
  rw [Fin.sum_univ_four]
  by_contra hc
  push_neg at hc
  have q0 := mul_self_nonneg (w 0)
  have q1 := mul_self_nonneg (w 1)
  have q2 := mul_self_nonneg (w 2)
  have q3 := mul_self_nonneg (w 3)
  have e0 : w 0 = 0 := mul_self_eq_zero.1 (by linarith)
  have e1 : w 1 = 0 := mul_self_eq_zero.1 (by linarith)
  have e2 : w 2 = 0 := mul_self_eq_zero.1 (by linarith)
  have e3 : w 3 = 0 := mul_self_eq_zero.1 (by linarith)
  apply hw
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3

/-- A convex combination of two negative numbers is negative. -/
lemma convex_neg {α β A B : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α + β = 1) (hA : A < 0)
    (hB : B < 0) : α * A + β * B < 0 := by
  have hb : β = 1 - α := by linarith
  subst hb
  rcases le_total A B with h | h
  · nlinarith [mul_nonneg hα (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg hβ (sub_nonneg.2 h)]

/-- A convex combination of two nonpositive numbers is nonpositive. -/
lemma convex_nonpos {α β A B : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : A ≤ 0) (hB : B ≤ 0) :
    α * A + β * B ≤ 0 := by
  nlinarith [mul_nonneg hα (neg_nonneg.2 hA), mul_nonneg hβ (neg_nonneg.2 hB)]

lemma lin_convex (a b y : Point 4) (α β : ℝ) :
    lin (α • a + β • b) y = α * lin a y + β * lin b y := by
  rw [lin_add_left, lin_smul_left, lin_smul_left]

/-- Every continuous linear functional on `Point 4` is a linear form `lin c`. -/
lemma clm_eq_lin (f : Point 4 →L[ℝ] ℝ) (v : Point 4) :
    f v = lin (fun i => f (fun j => if i = j then 1 else 0)) v := by
  have e := (f : Point 4 →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ v
  simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at e
  rw [e]
  unfold lin
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-! ## The convex hulls of the two class families meet -/

/-- Classes of positive-sum rows. -/
def posClasses (nt : ZNet 4 h₁ 3) : Set (Point 4) := {v | ∃ j, 0 < nt.s j ∧ fhat nt j = v}

/-- Classes of negative-sum rows. -/
def negClasses (nt : ZNet 4 h₁ 3) : Set (Point 4) := {v | ∃ j, nt.s j < 0 ∧ fhat nt j = v}

lemma posClasses_finite (nt : ZNet 4 h₁ 3) : (posClasses nt).Finite := by
  refine (Set.finite_range (fhat nt)).subset ?_
  rintro v ⟨j, -, rfl⟩
  exact ⟨j, rfl⟩

lemma negClasses_finite (nt : ZNet 4 h₁ 3) : (negClasses nt).Finite := by
  refine (Set.finite_range (fhat nt)).subset ?_
  rintro v ⟨j, -, rfl⟩
  exact ⟨j, rfl⟩

/-- **The class hulls overlap** (any first width). For an exact bias-free network the convex
hull of the classes of positive-sum rows meets the convex hull of the classes of negative-sum
rows. (Otherwise a separating functional `x` gives `fhat_p·x > fhat_q·x` for all positive `p`
and negative `q`, against `WipZ4.breakpoints_overlap` at `x`.) -/
theorem hull_overlap (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) :
    ∃ q, q ∈ convexHull ℝ (posClasses nt) ∧ q ∈ convexHull ℝ (negClasses nt) := by
  by_contra hne
  push_neg at hne
  have hdisj : Disjoint (convexHull ℝ (posClasses nt)) (convexHull ℝ (negClasses nt)) :=
    Set.disjoint_left.2 (by intro q hp hn; exact hne q hp hn)
  obtain ⟨f, u, v, hu, huv, hv⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ (posClasses nt)) (posClasses_finite nt).isCompact_convexHull
    (convex_convexHull ℝ (negClasses nt)) (negClasses_finite nt).isCompact_convexHull.isClosed
    hdisj
  obtain ⟨p, q, hp, hq, hle⟩ :=
    WipZ4.breakpoints_overlap nt h (-(fun i => f (fun j => if i = j then 1 else 0)))
  rw [← lin_fhat nt p, ← lin_fhat nt q, lin_neg_right, lin_neg_right, lin_comm4 (fhat nt p),
    lin_comm4 (fhat nt q), ← clm_eq_lin, ← clm_eq_lin] at hle
  have h1 := hu (fhat nt p) (subset_convexHull ℝ _ ⟨p, hp, rfl⟩)
  have h2 := hv (fhat nt q) (subset_convexHull ℝ _ ⟨q, hq, rfl⟩)
  linarith

/-! ## Collinear classes: the facets of `K+` -/

/-- The explicit facet test point `(u - v) + (u·(u - v))·1`: for classes `u ≠ v` (coordinate
sums `-1`) it satisfies `u·y = 0` and `v·y = -|u - v|² < 0`. -/
noncomputable def facetPt (u v : Point 4) : Point 4 := (u - v) + diag (lin u (u - v))

lemma lin_lift (w u x : Point 4) (hw : ∑ i, w i = -1) :
    lin w (x + diag (lin u x)) = lin w x - lin u x := by
  rw [lin_add_right, lin_diag, hw]
  ring

lemma lin_lift_self (u x : Point 4) (hu : ∑ i, u i = -1) : lin u (x + diag (lin u x)) = 0 := by
  rw [lin_lift u u x hu, sub_self]

lemma lin_facetPt_left (u v : Point 4) (hu : ∑ i, u i = -1) : lin u (facetPt u v) = 0 :=
  lin_lift_self u (u - v) hu

lemma lin_facetPt_right (u v : Point 4) (hv : ∑ i, v i = -1) :
    lin v (facetPt u v) = -lin (u - v) (u - v) := by
  unfold facetPt
  rw [lin_lift v u (u - v) hv, lin_sub_left4]
  ring

lemma lin_facetPt_neg {u v : Point 4} (hv : ∑ i, v i = -1) (huv : v ≠ u) :
    lin v (facetPt u v) < 0 := by
  rw [lin_facetPt_right u v hv]
  have : u - v ≠ 0 := sub_ne_zero.2 (Ne.symm huv)
  linarith [lin_self_pos4 this]

/-- **The facet description for collinear classes.** `u_a, u_b` are classes and every class lies
on the segment `[u_a, u_b]`. Then:
1. `K+ = {u_a·y ≤ 0, u_b·y ≤ 0}`;
2. the open facet of `u_a`: `OnFacet u_a y ↔ u_a·y = 0 ∧ (u_b = u_a ∨ u_b·y < 0)`;
3. the same for `u_b`;
4. in `R^4/1` coordinates, the facet of `u_a` is the open half-space `u_b·x < u_a·x`:
   `OnFacet u_a (x + (u_a·x)1) ↔ u_b = u_a ∨ u_b·x < u_a·x`;
5. the same for `u_b`;
6. only the extreme classes have facets: a class `u` with a point `OnFacet u y` is `u_a` or `u_b`;
7. explicit test points: `facetPt u_a u_b` lies on the facet of `u_a`, `facetPt u_b u_a` on
   that of `u_b`. -/
def SegFacets (nt : ZNet 4 h₁ 3) (ua ub : Point 4) : Prop :=
  (∀ y, (∀ j, nt.s j ≠ 0 → lin (fhat nt j) y ≤ 0) ↔ lin ua y ≤ 0 ∧ lin ub y ≤ 0) ∧
  (∀ y, OnFacet nt ua y ↔ lin ua y = 0 ∧ (ub = ua ∨ lin ub y < 0)) ∧
  (∀ y, OnFacet nt ub y ↔ lin ub y = 0 ∧ (ua = ub ∨ lin ua y < 0)) ∧
  (∀ x, OnFacet nt ua (x + diag (lin ua x)) ↔ ub = ua ∨ lin ub x < lin ua x) ∧
  (∀ x, OnFacet nt ub (x + diag (lin ub x)) ↔ ua = ub ∨ lin ua x < lin ub x) ∧
  (∀ u y, OnFacet nt u y → (∃ j, nt.s j ≠ 0 ∧ fhat nt j = u) → u = ua ∨ u = ub) ∧
  OnFacet nt ua (facetPt ua ub) ∧ OnFacet nt ub (facetPt ub ua)

/-- The facet of the left endpoint of the class segment. -/
lemma seg_facet_left (nt : ZNet 4 h₁ 3) {a b : Fin h₁} (hb : nt.s b ≠ 0)
    (hseg : ∀ j, nt.s j ≠ 0 → fhat nt j ∈ segment ℝ (fhat nt a) (fhat nt b)) (y : Point 4) :
    OnFacet nt (fhat nt a) y ↔
      lin (fhat nt a) y = 0 ∧ (fhat nt b = fhat nt a ∨ lin (fhat nt b) y < 0) := by
  constructor
  · intro hf
    exact ⟨hf.1, hf.2 b hb⟩
  · rintro ⟨h0, hb'⟩
    refine ⟨h0, fun j hj => ?_⟩
    obtain ⟨α, β, -, hβ, hab, he⟩ := hseg j hj
    rcases hb' with e | hneg
    · left
      rw [← he, e, ← add_smul, hab, one_smul]
    · rcases eq_or_lt_of_le hβ with h0' | hpos
      · left
        rw [← he, ← h0', zero_smul, add_zero, show α = 1 by linarith, one_smul]
      · right
        rw [← he, lin_convex, h0, mul_zero, zero_add]
        exact mul_neg_of_pos_of_neg hpos hneg

/-- **Collinear facets** (any first width). -/
theorem collinear_facets (nt : ZNet 4 h₁ 3) {a b : Fin h₁} (ha : nt.s a ≠ 0) (hb : nt.s b ≠ 0)
    (hseg : ∀ j, nt.s j ≠ 0 → fhat nt j ∈ segment ℝ (fhat nt a) (fhat nt b)) :
    SegFacets nt (fhat nt a) (fhat nt b) := by
  unfold SegFacets
  have hseg' : ∀ j, nt.s j ≠ 0 → fhat nt j ∈ segment ℝ (fhat nt b) (fhat nt a) := fun j hj => by
    rw [segment_symm]; exact hseg j hj
  have hL := seg_facet_left nt hb hseg
  have hR := seg_facet_left nt ha hseg'
  have sa := sum_fhat nt a ha
  have sb := sum_fhat nt b hb
  refine ⟨fun y => ⟨fun hK => ⟨hK a ha, hK b hb⟩, fun ⟨h1, h2⟩ j hj => ?_⟩, hL, hR,
    fun x => ?_, fun x => ?_, ?_, ?_, ?_⟩
  · obtain ⟨α, β, hα, hβ, -, he⟩ := hseg j hj
    rw [← he, lin_convex]
    exact convex_nonpos hα hβ h1 h2
  · rw [hL, lin_lift_self _ _ sa, lin_lift _ _ _ sb, sub_neg]
    exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · rw [hR, lin_lift_self _ _ sb, lin_lift _ _ _ sa, sub_neg]
    exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · rintro u y hf ⟨j, hj, rfl⟩
    obtain ⟨α, β, hα, hβ, hab, he⟩ := hseg j hj
    rcases hf.2 a ha with ea | la
    · exact Or.inl ea.symm
    rcases hf.2 b hb with eb | lb
    · exact Or.inr eb.symm
    exfalso
    have h0 := hf.1
    rw [← he, lin_convex] at h0
    linarith [convex_neg hα hβ hab la lb]
  · rw [hL]
    refine ⟨lin_facetPt_left _ _ sa, ?_⟩
    by_cases e : fhat nt b = fhat nt a
    · exact Or.inl e
    · exact Or.inr (lin_facetPt_neg sb e)
  · rw [hR]
    refine ⟨lin_facetPt_left _ _ sb, ?_⟩
    by_cases e : fhat nt a = fhat nt b
    · exact Or.inl e
    · exact Or.inr (lin_facetPt_neg sa e)

/-! ## Crossing class segments -/

/-- Gram determinant of two vectors. -/
noncomputable def gram4 (α β : Point 4) : ℝ := lin α α * lin β β - lin α β ^ 2

/-- With `α = b₁ - u`, `β = b₂ - u`: `x = -((|β|² - α·β) α + (|α|² - α·β) β)`, so that
`α·x = β·x = -gram4 α β`. -/
noncomputable def crossX (u b1 b2 : Point 4) : Point 4 :=
  -((lin (b2 - u) (b2 - u) - lin (b1 - u) (b2 - u)) • (b1 - u) +
    (lin (b1 - u) (b1 - u) - lin (b1 - u) (b2 - u)) • (b2 - u))

/-- The explicit test point of a crossing facet: `crossX u b1 b2 + (u·crossX u b1 b2)·1`. -/
noncomputable def crossPt (u b1 b2 : Point 4) : Point 4 :=
  crossX u b1 b2 + diag (lin u (crossX u b1 b2))

lemma crossX_lin (u b1 b2 : Point 4) :
    lin (b1 - u) (crossX u b1 b2) = -gram4 (b1 - u) (b2 - u) ∧
      lin (b2 - u) (crossX u b1 b2) = -gram4 (b1 - u) (b2 - u) := by
  unfold crossX gram4
  constructor
  · rw [lin_neg_right, lin_add_right, lin_smul_right, lin_smul_right]
    ring
  · rw [lin_neg_right, lin_add_right, lin_smul_right, lin_smul_right,
      lin_comm4 (b2 - u) (b1 - u)]
    ring

lemma crossPt_lin (u b1 b2 : Point 4) (hu : ∑ i, u i = -1) (h1 : ∑ i, b1 i = -1)
    (h2 : ∑ i, b2 i = -1) :
    lin u (crossPt u b1 b2) = 0 ∧ lin b1 (crossPt u b1 b2) = -gram4 (b1 - u) (b2 - u) ∧
      lin b2 (crossPt u b1 b2) = -gram4 (b1 - u) (b2 - u) := by
  refine ⟨lin_lift_self _ _ hu, ?_, ?_⟩
  · show lin b1 (crossX u b1 b2 + diag (lin u (crossX u b1 b2))) = _
    rw [lin_lift _ _ _ h1, ← lin_sub_left4 b1 u, (crossX_lin u b1 b2).1]
  · show lin b2 (crossX u b1 b2 + diag (lin u (crossX u b1 b2))) = _
    rw [lin_lift _ _ _ h2, ← lin_sub_left4 b2 u, (crossX_lin u b1 b2).2]

/-- **The facet of an endpoint of crossing class segments.** Rows `a1, a2, b1, b2` carry all
nonzero-sum rows, `[fhat a1, fhat a2]` meets `[fhat b1, fhat b2]`, and `fhat b1, fhat b2 ≠
fhat a1`. Then the open facet of `fhat a1` is `{fhat a1·y = 0, fhat b1·y < 0, fhat b2·y < 0}`
(the partner class `fhat a2` is automatically negative there), and if `fhat a1, fhat b1,
fhat b2` are affinely independent (`gram4 > 0`), `crossPt` lies on it. -/
def CrossFacets (nt : ZNet 4 h₁ 3) (a1 b1 b2 : Fin h₁) : Prop :=
  fhat nt b1 ≠ fhat nt a1 → fhat nt b2 ≠ fhat nt a1 →
    (∀ y, OnFacet nt (fhat nt a1) y ↔
      lin (fhat nt a1) y = 0 ∧ lin (fhat nt b1) y < 0 ∧ lin (fhat nt b2) y < 0) ∧
    (0 < gram4 (fhat nt b1 - fhat nt a1) (fhat nt b2 - fhat nt a1) →
      OnFacet nt (fhat nt a1) (crossPt (fhat nt a1) (fhat nt b1) (fhat nt b2)))

/-- **Crossing facets** (any first width). -/
theorem crossing_facets (nt : ZNet 4 h₁ 3) {a1 a2 b1 b2 : Fin h₁} (ha1 : nt.s a1 ≠ 0)
    (hb1 : nt.s b1 ≠ 0) (hb2 : nt.s b2 ≠ 0)
    (hcov : ∀ j, nt.s j ≠ 0 → j = a1 ∨ j = a2 ∨ j = b1 ∨ j = b2)
    (hq : ∃ q, q ∈ segment ℝ (fhat nt a1) (fhat nt a2) ∧
      q ∈ segment ℝ (fhat nt b1) (fhat nt b2)) :
    CrossFacets nt a1 b1 b2 := by
  unfold CrossFacets
  intro n1 n2
  have key : ∀ y, OnFacet nt (fhat nt a1) y ↔
      lin (fhat nt a1) y = 0 ∧ lin (fhat nt b1) y < 0 ∧ lin (fhat nt b2) y < 0 := by
    intro y
    constructor
    · intro hf
      exact ⟨hf.1, (hf.2 b1 hb1).resolve_left n1, (hf.2 b2 hb2).resolve_left n2⟩
    · rintro ⟨h0, l1, l2⟩
      refine ⟨h0, fun j hj => ?_⟩
      rcases hcov j hj with e | e | e | e <;> rw [e]
      · exact Or.inl rfl
      · right
        obtain ⟨q, ⟨α, β, -, hβ, -, hqa⟩, ⟨γ, δ, hγ, hδ, hgd, hqb⟩⟩ := hq
        have e1 : lin q y = β * lin (fhat nt a2) y := by
          rw [← hqa, lin_convex, h0, mul_zero, zero_add]
        have e2 : lin q y < 0 := by
          rw [← hqb, lin_convex]
          exact convex_neg hγ hδ hgd l1 l2
        by_contra hc
        push_neg at hc
        have := mul_nonneg hβ hc
        linarith
      · exact Or.inr l1
      · exact Or.inr l2
  refine ⟨key, fun hg => ?_⟩
  obtain ⟨e0, e1, e2⟩ := crossPt_lin (fhat nt a1) (fhat nt b1) (fhat nt b2) (sum_fhat nt a1 ha1)
    (sum_fhat nt b1 hb1) (sum_fhat nt b2 hb2)
  rw [key]
  exact ⟨e0, by rw [e1]; linarith, by rw [e2]; linarith⟩

/-! ## The strata `z = 4` and `z = 3` -/

lemma filter_mem_iff {p : Fin 7 → Prop} {_ : DecidablePred p} {S : Finset (Fin 7)}
    (h : Finset.univ.filter p = S) (j : Fin 7) : p j ↔ j ∈ S := by
  rw [← h]
  simp

lemma sign_cover (net : ExactFiber 4 7 3) {P M : Finset (Fin 7)}
    (hP : (Finset.univ.filter fun j : Fin 7 => 0 < ∑ i, net.val.W₁ j i) = P)
    (hM : (Finset.univ.filter fun j : Fin 7 => (∑ i, net.val.W₁ j i) < 0) = M) (j : Fin 7)
    (hj : net.val.toZ.s j ≠ 0) : j ∈ P ∨ j ∈ M := by
  rcases lt_or_gt_of_ne hj with h | h
  · exact Or.inr ((filter_mem_iff hM j).1 h)
  · exact Or.inl ((filter_mem_iff hP j).1 h)

/-- The stratum data at `z = 4`: `(p, n) = (1, 2)` or `(2, 1)`. -/
lemma z4_strata (net : ExactFiber 4 7 3)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 4) :
    ((Finset.univ.filter fun j : Fin 7 => 0 < ∑ i, net.val.W₁ j i).card = 1 ∧
      (Finset.univ.filter fun j : Fin 7 => (∑ i, net.val.W₁ j i) < 0).card = 2) ∨
    ((Finset.univ.filter fun j : Fin 7 => 0 < ∑ i, net.val.W₁ j i).card = 2 ∧
      (Finset.univ.filter fun j : Fin 7 => (∑ i, net.val.W₁ j i) < 0).card = 1) := by
  obtain ⟨p, z, n, rfl, rfl, rfl, hc⟩ := C74.max4_seven_rows_strata net.val net.property
  rw [hz] at hc
  rcases hc with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩ | ⟨-, h, -⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact absurd h (by decide)

/-- The stratum data at `z = 3`: `(p, n) = (2, 2)`. -/
lemma z3_strata (net : ExactFiber 4 7 3)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3) :
    (Finset.univ.filter fun j : Fin 7 => 0 < ∑ i, net.val.W₁ j i).card = 2 ∧
      (Finset.univ.filter fun j : Fin 7 => (∑ i, net.val.W₁ j i) < 0).card = 2 := by
  obtain ⟨p, z, n, rfl, rfl, rfl, hc⟩ := C74.max4_seven_rows_strata net.val net.property
  rw [hz] at hc
  rcases hc with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h1, -, h2⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨h1, h2⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

lemma classes_single (nt : ZNet 4 7 3) {p : Fin 7 → Prop} (k : Fin 7)
    (hk : ∀ j, p j ↔ j = k) :
    {v | ∃ j, p j ∧ fhat nt j = v} = {fhat nt k} := by
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [(hk j).1 hj]
  · rintro rfl
    exact ⟨k, (hk k).2 rfl, rfl⟩

lemma classes_pair (nt : ZNet 4 7 3) {p : Fin 7 → Prop} (a b : Fin 7)
    (hk : ∀ j, p j ↔ j = a ∨ j = b) :
    {v | ∃ j, p j ∧ fhat nt j = v} = {fhat nt a, fhat nt b} := by
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases (hk j).1 hj with e | e
    · exact Or.inl (by rw [e])
    · exact Or.inr (by rw [e])
  · rintro (rfl | rfl)
    · exact ⟨a, (hk a).2 (Or.inl rfl), rfl⟩
    · exact ⟨b, (hk b).2 (Or.inr rfl), rfl⟩

lemma iff_single {p : Fin 7 → Prop} {_ : DecidablePred p} {k : Fin 7}
    (h : Finset.univ.filter p = {k}) (j : Fin 7) : p j ↔ j = k := by
  rw [filter_mem_iff h j, Finset.mem_singleton]

lemma iff_pair {p : Fin 7 → Prop} {_ : DecidablePred p} {a b : Fin 7}
    (h : Finset.univ.filter p = {a, b}) (j : Fin 7) : p j ↔ j = a ∨ j = b := by
  rw [filter_mem_iff h j, Finset.mem_insert, Finset.mem_singleton]

/-- **Collinear classes at `z = 4`.** The nonzero-sum rows are `a, b` (of one sign) and `k` (of
the other sign), and `fhat_k ∈ [fhat_a, fhat_b]`. -/
theorem z4_collinear (net : ExactFiber 4 7 3)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 4) :
    ∃ a b k : Fin 7, a ≠ b ∧ a ≠ k ∧ b ≠ k ∧
      ((0 < net.val.toZ.s a ∧ 0 < net.val.toZ.s b ∧ net.val.toZ.s k < 0) ∨
        (net.val.toZ.s a < 0 ∧ net.val.toZ.s b < 0 ∧ 0 < net.val.toZ.s k)) ∧
      (∀ j, net.val.toZ.s j ≠ 0 → j = a ∨ j = b ∨ j = k) ∧
      fhat net.val.toZ k ∈ segment ℝ (fhat net.val.toZ a) (fhat net.val.toZ b) := by
  have hzn : ∀ x, net.val.toZ.eval x = Maximum 4 x := net.val.toZ_eval_of_max net.property
  obtain ⟨q, hqP, hqN⟩ := hull_overlap net.val.toZ hzn
  rcases z4_strata net hz with ⟨hp, hn⟩ | ⟨hp, hn⟩
  · obtain ⟨k, hk⟩ := Finset.card_eq_one.1 hp
    obtain ⟨a, b, hab, hn'⟩ := Finset.card_eq_two.1 hn
    have ik := iff_single hk
    have iab := iff_pair hn'
    have hP : posClasses net.val.toZ = {fhat net.val.toZ k} := classes_single _ k ik
    have hN : negClasses net.val.toZ = {fhat net.val.toZ a, fhat net.val.toZ b} :=
      classes_pair _ a b iab
    rw [hP, convexHull_singleton, Set.mem_singleton_iff] at hqP
    rw [hN, convexHull_pair, hqP] at hqN
    have sa : net.val.toZ.s a < 0 := (iab a).2 (Or.inl rfl)
    have sb : net.val.toZ.s b < 0 := (iab b).2 (Or.inr rfl)
    have sk : 0 < net.val.toZ.s k := (ik k).2 rfl
    refine ⟨a, b, k, hab, fun e => ?_, fun e => ?_, Or.inr ⟨sa, sb, sk⟩, fun j hj => ?_, hqN⟩
    · rw [e] at sa; linarith
    · rw [e] at sb; linarith
    · rcases lt_or_gt_of_ne hj with h | h
      · rcases (iab j).1 h with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr ((ik j).1 h))
  · obtain ⟨k, hk⟩ := Finset.card_eq_one.1 hn
    obtain ⟨a, b, hab, hp'⟩ := Finset.card_eq_two.1 hp
    have ik := iff_single hk
    have iab := iff_pair hp'
    have hP : posClasses net.val.toZ = {fhat net.val.toZ a, fhat net.val.toZ b} :=
      classes_pair _ a b iab
    have hN : negClasses net.val.toZ = {fhat net.val.toZ k} := classes_single _ k ik
    rw [hN, convexHull_singleton, Set.mem_singleton_iff] at hqN
    rw [hP, convexHull_pair, hqN] at hqP
    have sa : 0 < net.val.toZ.s a := (iab a).2 (Or.inl rfl)
    have sb : 0 < net.val.toZ.s b := (iab b).2 (Or.inr rfl)
    have sk : net.val.toZ.s k < 0 := (ik k).2 rfl
    refine ⟨a, b, k, hab, fun e => ?_, fun e => ?_, Or.inl ⟨sa, sb, sk⟩, fun j hj => ?_, hqP⟩
    · rw [e] at sa; linarith
    · rw [e] at sb; linarith
    · rcases lt_or_gt_of_ne hj with h | h
      · exact Or.inr (Or.inr ((ik j).1 h))
      · rcases (iab j).1 h with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)

/-- **Crossing class segments at `z = 3`.** The nonzero-sum rows are `p1, p2` (positive sum) and
`n1, n2` (negative sum), and `[fhat_p1, fhat_p2] ∩ [fhat_n1, fhat_n2] ≠ ∅`. -/
theorem z3_crossing (net : ExactFiber 4 7 3)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3) :
    ∃ p1 p2 n1 n2 : Fin 7, p1 ≠ p2 ∧ n1 ≠ n2 ∧
      0 < net.val.toZ.s p1 ∧ 0 < net.val.toZ.s p2 ∧
      net.val.toZ.s n1 < 0 ∧ net.val.toZ.s n2 < 0 ∧
      (∀ j, net.val.toZ.s j ≠ 0 → j = p1 ∨ j = p2 ∨ j = n1 ∨ j = n2) ∧
      ∃ q, q ∈ segment ℝ (fhat net.val.toZ p1) (fhat net.val.toZ p2) ∧
        q ∈ segment ℝ (fhat net.val.toZ n1) (fhat net.val.toZ n2) := by
  have hzn : ∀ x, net.val.toZ.eval x = Maximum 4 x := net.val.toZ_eval_of_max net.property
  obtain ⟨q, hqP, hqN⟩ := hull_overlap net.val.toZ hzn
  obtain ⟨hp, hn⟩ := z3_strata net hz
  obtain ⟨p1, p2, hp12, hp'⟩ := Finset.card_eq_two.1 hp
  obtain ⟨n1, n2, hn12, hn'⟩ := Finset.card_eq_two.1 hn
  have ip := iff_pair hp'
  have iN := iff_pair hn'
  have hP : posClasses net.val.toZ = {fhat net.val.toZ p1, fhat net.val.toZ p2} :=
    classes_pair _ p1 p2 ip
  have hN : negClasses net.val.toZ = {fhat net.val.toZ n1, fhat net.val.toZ n2} :=
    classes_pair _ n1 n2 iN
  rw [hP, convexHull_pair] at hqP
  rw [hN, convexHull_pair] at hqN
  refine ⟨p1, p2, n1, n2, hp12, hn12, (ip p1).2 (Or.inl rfl), (ip p2).2 (Or.inr rfl),
    (iN n1).2 (Or.inl rfl), (iN n2).2 (Or.inr rfl), fun j hj => ?_, q, hqP, hqN⟩
  rcases lt_or_gt_of_ne hj with h | h
  · rcases (iN j).1 h with e | e
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
  · rcases (ip j).1 h with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)

/-- **F1 at `z = 4`**: collinear classes with the facet description of the two extreme classes
`fhat_a`, `fhat_b` (`SegFacets`). -/
theorem z4_facets (net : ExactFiber 4 7 3)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 4) :
    ∃ a b k : Fin 7, a ≠ b ∧ a ≠ k ∧ b ≠ k ∧
      ((0 < net.val.toZ.s a ∧ 0 < net.val.toZ.s b ∧ net.val.toZ.s k < 0) ∨
        (net.val.toZ.s a < 0 ∧ net.val.toZ.s b < 0 ∧ 0 < net.val.toZ.s k)) ∧
      (∀ j, net.val.toZ.s j ≠ 0 → j = a ∨ j = b ∨ j = k) ∧
      fhat net.val.toZ k ∈ segment ℝ (fhat net.val.toZ a) (fhat net.val.toZ b) ∧
      SegFacets net.val.toZ (fhat net.val.toZ a) (fhat net.val.toZ b) := by
  obtain ⟨a, b, k, hab, hak, hbk, hsg, hcov, hk⟩ := z4_collinear net hz
  have ha : net.val.toZ.s a ≠ 0 := by
    rcases hsg with ⟨h, -, -⟩ | ⟨h, -, -⟩
    · exact h.ne'
    · exact h.ne
  have hb : net.val.toZ.s b ≠ 0 := by
    rcases hsg with ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact h.ne'
    · exact h.ne
  refine ⟨a, b, k, hab, hak, hbk, hsg, hcov, hk, collinear_facets net.val.toZ ha hb ?_⟩
  intro j hj
  rcases hcov j hj with e | e | e <;> rw [e]
  · exact left_mem_segment ℝ _ _
  · exact right_mem_segment ℝ _ _
  · exact hk

/-- **F1 at `z = 3`**: crossing class segments, and the facet description of each endpoint
class (`CrossFacets`) whenever the two classes of the other segment differ from it. -/
theorem z3_facets (net : ExactFiber 4 7 3)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3) :
    ∃ p1 p2 n1 n2 : Fin 7, p1 ≠ p2 ∧ n1 ≠ n2 ∧
      0 < net.val.toZ.s p1 ∧ 0 < net.val.toZ.s p2 ∧
      net.val.toZ.s n1 < 0 ∧ net.val.toZ.s n2 < 0 ∧
      (∀ j, net.val.toZ.s j ≠ 0 → j = p1 ∨ j = p2 ∨ j = n1 ∨ j = n2) ∧
      (∃ q, q ∈ segment ℝ (fhat net.val.toZ p1) (fhat net.val.toZ p2) ∧
        q ∈ segment ℝ (fhat net.val.toZ n1) (fhat net.val.toZ n2)) ∧
      CrossFacets net.val.toZ p1 n1 n2 ∧ CrossFacets net.val.toZ p2 n1 n2 ∧
      CrossFacets net.val.toZ n1 p1 p2 ∧ CrossFacets net.val.toZ n2 p1 p2 := by
  obtain ⟨p1, p2, n1, n2, hp, hn, s1, s2, s3, s4, hcov, q, hqp, hqn⟩ := z3_crossing net hz
  have hqp' : q ∈ segment ℝ (fhat net.val.toZ p2) (fhat net.val.toZ p1) := by
    rw [segment_symm]; exact hqp
  have hqn' : q ∈ segment ℝ (fhat net.val.toZ n2) (fhat net.val.toZ n1) := by
    rw [segment_symm]; exact hqn
  refine ⟨p1, p2, n1, n2, hp, hn, s1, s2, s3, s4, hcov, ⟨q, hqp, hqn⟩, ?_, ?_, ?_, ?_⟩
  · exact crossing_facets net.val.toZ s1.ne' s3.ne s4.ne hcov ⟨q, hqp, hqn⟩
  · refine crossing_facets net.val.toZ (a2 := p1) s2.ne' s3.ne s4.ne (fun j hj => ?_)
      ⟨q, hqp', hqn⟩
    rcases hcov j hj with e | e | e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
  · refine crossing_facets net.val.toZ (a2 := n2) s3.ne s1.ne' s2.ne' (fun j hj => ?_)
      ⟨q, hqn, hqp⟩
    rcases hcov j hj with e | e | e | e
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · refine crossing_facets net.val.toZ (a2 := n1) s4.ne s1.ne' s2.ne' (fun j hj => ?_)
      ⟨q, hqn', hqp⟩
    rcases hcov j hj with e | e | e | e
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
    · exact Or.inr (Or.inl e)
    · exact Or.inl e

/-! ## Test: `ex4` (`z = 4`, stratum `(2,4,1)`) -/

lemma facetPt_apply (u v : Point 4) (i : Fin 4) : facetPt u v i = u i - v i + lin u (u - v) :=
  rfl

lemma ex4_s : ex4.toZ.s 4 = 1 ∧ ex4.toZ.s 5 = -1 ∧ ex4.toZ.s 6 = 1 :=
  ⟨ex4_sums.2.2.2.2.1, ex4_sums.2.2.2.2.2.1, ex4_sums.2.2.2.2.2.2⟩

lemma ex4_s_zero : ex4.toZ.s 0 = 0 ∧ ex4.toZ.s 1 = 0 ∧ ex4.toZ.s 2 = 0 ∧ ex4.toZ.s 3 = 0 :=
  ⟨ex4_sums.1, ex4_sums.2.1, ex4_sums.2.2.1, ex4_sums.2.2.2.1⟩

lemma ex4_fhat4 : fhat ex4.toZ 4 = ![0, 0, 0, -1] := by
  funext i
  unfold fhat
  rw [ex4_s.1, div_one]
  fin_cases i
  · show -(0 : ℝ) = 0
    norm_num
  · show -(0 : ℝ) = 0
    norm_num
  · show -(0 : ℝ) = 0
    norm_num
  · rfl

lemma ex4_fhat6 : fhat ex4.toZ 6 = ![-1, 0, 0, 0] := by
  funext i
  unfold fhat
  rw [ex4_s.2.2, div_one]
  fin_cases i
  · rfl
  · show -(0 : ℝ) = 0
    norm_num
  · show -(0 : ℝ) = 0
    norm_num
  · show -(0 : ℝ) = 0
    norm_num

lemma ex4_lin4 (y : Point 4) : lin (fhat ex4.toZ 4) y = -y 3 := by
  rw [ex4_fhat4]
  unfold lin
  rw [Fin.sum_univ_four]
  show (0 : ℝ) * y 0 + 0 * y 1 + 0 * y 2 + -1 * y 3 = -y 3
  ring

lemma ex4_lin6 (y : Point 4) : lin (fhat ex4.toZ 6) y = -y 0 := by
  rw [ex4_fhat6]
  unfold lin
  rw [Fin.sum_univ_four]
  show (-1 : ℝ) * y 0 + 0 * y 1 + 0 * y 2 + 0 * y 3 = -y 0
  ring

lemma ex4_fhat54 : fhat ex4.toZ 5 = fhat ex4.toZ 4 := by
  rw [ex4_fhat4]
  funext i
  unfold fhat
  rw [ex4_s.2.1]
  fin_cases i
  · show -(0 : ℝ) / -1 = 0
    norm_num
  · show -(0 : ℝ) / -1 = 0
    norm_num
  · show -(0 : ℝ) / -1 = 0
    norm_num
  · show -(-1 : ℝ) / -1 = -1
    norm_num

lemma ex4_fhat64 : fhat ex4.toZ 6 ≠ fhat ex4.toZ 4 := by
  intro he
  have h := congrFun he 0
  rw [ex4_fhat4, ex4_fhat6] at h
  have h' : (-1 : ℝ) = 0 := h
  norm_num at h'

lemma ex4_seg : ∀ j, ex4.toZ.s j ≠ 0 →
    fhat ex4.toZ j ∈ segment ℝ (fhat ex4.toZ 4) (fhat ex4.toZ 6) := by
  obtain ⟨z0, z1, z2, z3⟩ := ex4_s_zero
  intro j hj
  fin_cases j
  · exact absurd z0 hj
  · exact absurd z1 hj
  · exact absurd z2 hj
  · exact absurd z3 hj
  · exact left_mem_segment ℝ _ _
  · show fhat ex4.toZ 5 ∈ _
    rw [ex4_fhat54]
    exact left_mem_segment ℝ _ _
  · exact right_mem_segment ℝ _ _

/-- **Test on `ex4`** (`z = 4`, stratum `(2,4,1)`: positive rows `x₃`, `x₀`, negative row `-x₃`;
the middle class `-e₃` of the negative row coincides with the extreme class of `x₃`).
`K+ = {y₀ ≥ 0, y₃ ≥ 0}`; the facet of `-e₃` is `{y₃ = 0, y₀ > 0}`, the facet of `-e₀` is
`{y₀ = 0, y₃ > 0}`; the test points `facetPt` are `(2,1,1,0)` and `(0,1,1,2)`. -/
theorem ex4_facets :
    (∀ y : Point 4, (∀ j, ex4.toZ.s j ≠ 0 → lin (fhat ex4.toZ j) y ≤ 0) ↔ 0 ≤ y 0 ∧ 0 ≤ y 3) ∧
    (∀ y : Point 4, OnFacet ex4.toZ (fhat ex4.toZ 4) y ↔ y 3 = 0 ∧ 0 < y 0) ∧
    (∀ y : Point 4, OnFacet ex4.toZ (fhat ex4.toZ 6) y ↔ y 0 = 0 ∧ 0 < y 3) ∧
    facetPt (fhat ex4.toZ 4) (fhat ex4.toZ 6) = ![2, 1, 1, 0] ∧
    facetPt (fhat ex4.toZ 6) (fhat ex4.toZ 4) = ![0, 1, 1, 2] ∧
    OnFacet ex4.toZ (fhat ex4.toZ 4) ![2, 1, 1, 0] ∧
    OnFacet ex4.toZ (fhat ex4.toZ 6) ![0, 1, 1, 2] := by
  have hS := collinear_facets ex4.toZ (a := 4) (b := 6) (by rw [ex4_s.1]; norm_num)
    (by rw [ex4_s.2.2]; norm_num) ex4_seg
  unfold SegFacets at hS
  obtain ⟨hK, hA, hB, -, -, -, tA, tB⟩ := hS
  have n46 := ex4_fhat64
  have n64 : fhat ex4.toZ 4 ≠ fhat ex4.toZ 6 := fun e => n46 e.symm
  have pK : ∀ y : Point 4, (∀ j, ex4.toZ.s j ≠ 0 → lin (fhat ex4.toZ j) y ≤ 0) ↔
      0 ≤ y 0 ∧ 0 ≤ y 3 := by
    intro y
    refine (hK y).trans ?_
    rw [ex4_lin4, ex4_lin6]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h0, h1⟩
      exact ⟨by linarith, by linarith⟩
  have pA : ∀ y : Point 4, OnFacet ex4.toZ (fhat ex4.toZ 4) y ↔ y 3 = 0 ∧ 0 < y 0 := by
    intro y
    refine (hA y).trans ?_
    rw [ex4_lin4, ex4_lin6]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨by linarith, h1.elim (fun h => absurd h n46) (fun h => by linarith)⟩
    · rintro ⟨h0, h1⟩
      exact ⟨by linarith, Or.inr (by linarith)⟩
  have pB : ∀ y : Point 4, OnFacet ex4.toZ (fhat ex4.toZ 6) y ↔ y 0 = 0 ∧ 0 < y 3 := by
    intro y
    refine (hB y).trans ?_
    rw [ex4_lin4, ex4_lin6]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨by linarith, h1.elim (fun h => absurd h n64) (fun h => by linarith)⟩
    · rintro ⟨h0, h1⟩
      exact ⟨by linarith, Or.inr (by linarith)⟩
  have lA : lin (fhat ex4.toZ 4) (fhat ex4.toZ 4 - fhat ex4.toZ 6) = 1 := by
    rw [ex4_lin4, ex4_fhat4, ex4_fhat6]
    show -((-1 : ℝ) - 0) = 1
    norm_num
  have lB : lin (fhat ex4.toZ 6) (fhat ex4.toZ 6 - fhat ex4.toZ 4) = 1 := by
    rw [ex4_lin6, ex4_fhat4, ex4_fhat6]
    show -((-1 : ℝ) - 0) = 1
    norm_num
  have fA : facetPt (fhat ex4.toZ 4) (fhat ex4.toZ 6) = ![2, 1, 1, 0] := by
    funext i
    rw [facetPt_apply, lA, ex4_fhat4, ex4_fhat6]
    fin_cases i
    · show (0 : ℝ) - (-1) + 1 = 2
      norm_num
    · show (0 : ℝ) - 0 + 1 = 1
      norm_num
    · show (0 : ℝ) - 0 + 1 = 1
      norm_num
    · show (-1 : ℝ) - 0 + 1 = 0
      norm_num
  have fB : facetPt (fhat ex4.toZ 6) (fhat ex4.toZ 4) = ![0, 1, 1, 2] := by
    funext i
    rw [facetPt_apply, lB, ex4_fhat4, ex4_fhat6]
    fin_cases i
    · show (-1 : ℝ) - 0 + 1 = 0
      norm_num
    · show (0 : ℝ) - 0 + 1 = 1
      norm_num
    · show (0 : ℝ) - 0 + 1 = 1
      norm_num
    · show (0 : ℝ) - (-1) + 1 = 2
      norm_num
  rw [fA] at tA
  rw [fB] at tB
  exact ⟨pK, pA, pB, fA, fB, tA, tB⟩

/-! ## Test: `exo w` (`z = 3`, collinear classes) -/

lemma exo_lin3 (w : ℝ) (y : Point 4) : lin (fhat (exo w).toZ 3) y = -y 1 := by
  rw [lin_fhat, show (exo w).toZ.s 3 = 1 from (exo_sums w).2.2.2.1, div_one]
  show -(∑ i, (exo w).W₁ 3 i * y i) = -y 1
  rw [Fin.sum_univ_four]
  show -((0 : ℝ) * y 0 + 1 * y 1 + 0 * y 2 + 0 * y 3) = -y 1
  ring

lemma exo_fhat43 (w : ℝ) : fhat (exo w).toZ 4 = fhat (exo w).toZ 3 := by
  funext i
  unfold fhat
  rw [show (exo w).toZ.s 3 = 1 from (exo_sums w).2.2.2.1,
    show (exo w).toZ.s 4 = -1 from (exo_sums w).2.2.2.2.1]
  fin_cases i
  · show -(0 : ℝ) / -1 = -(0 : ℝ) / 1
    norm_num
  · show -(-1 : ℝ) / -1 = -(1 : ℝ) / 1
    norm_num
  · show -(0 : ℝ) / -1 = -(0 : ℝ) / 1
    norm_num
  · show -(0 : ℝ) / -1 = -(0 : ℝ) / 1
    norm_num

lemma exo_fhat35 (w : ℝ) : fhat (exo w).toZ 3 ≠ exoU w := by
  intro he
  have h := congrFun he 1
  unfold fhat at h
  rw [show (exo w).toZ.s 3 = 1 from (exo_sums w).2.2.2.1] at h
  have h' : -(1 : ℝ) / 1 = 0 := h
  norm_num at h'

lemma exo_seg (w : ℝ) : ∀ j, (exo w).toZ.s j ≠ 0 →
    fhat (exo w).toZ j ∈ segment ℝ (fhat (exo w).toZ 5) (fhat (exo w).toZ 3) := by
  obtain ⟨z0, z1, z2, -, -, -, -⟩ := exo_sums w
  intro j hj
  fin_cases j
  · exact absurd z0 hj
  · exact absurd z1 hj
  · exact absurd z2 hj
  · exact right_mem_segment ℝ _ _
  · show fhat (exo w).toZ 4 ∈ _
    rw [exo_fhat43]
    exact right_mem_segment ℝ _ _
  · exact left_mem_segment ℝ _ _
  · show fhat (exo w).toZ 6 ∈ _
    rw [exo_fhat6, ← exo_fhat5 w]
    exact left_mem_segment ℝ _ _

/-- **Test on `exo w`** (`z = 3`; classes `-e₁` (rows `x₁`, `-x₁`) and
`u_w = (0, 0, -w, -(1-w))` (rows `±(w x₂ + (1-w) x₃)`), so the two class segments coincide and
`collinear_facets` applies). The facet of `u_w` is `{u_w·y = 0, y₁ > 0}` and contains the
point `exoY w = (0, 1, 1-w, -w)` of `F2Zero`; the facet of `-e₁` is `{y₁ = 0, u_w·y < 0}`; the
explicit points `facetPt` lie on the two facets. -/
theorem exo_facets (w : ℝ) :
    (∀ y : Point 4, OnFacet (exo w).toZ (exoU w) y ↔ lin (exoU w) y = 0 ∧ 0 < y 1) ∧
    (∀ y : Point 4, OnFacet (exo w).toZ (fhat (exo w).toZ 3) y ↔
      y 1 = 0 ∧ lin (exoU w) y < 0) ∧
    OnFacet (exo w).toZ (exoU w) (exoY w) ∧
    OnFacet (exo w).toZ (exoU w) (facetPt (exoU w) (fhat (exo w).toZ 3)) ∧
    OnFacet (exo w).toZ (fhat (exo w).toZ 3) (facetPt (fhat (exo w).toZ 3) (exoU w)) := by
  have h5 : (exo w).toZ.s 5 ≠ 0 := by
    rw [show (exo w).toZ.s 5 = 1 from (exo_sums w).2.2.2.2.2.1]; norm_num
  have h3 : (exo w).toZ.s 3 ≠ 0 := by
    rw [show (exo w).toZ.s 3 = 1 from (exo_sums w).2.2.2.1]; norm_num
  have hS := collinear_facets (exo w).toZ h5 h3 (exo_seg w)
  unfold SegFacets at hS
  obtain ⟨-, hA, hB, -, -, -, tA, tB⟩ := hS
  rw [exo_fhat5] at hA hB tA tB
  have n35 := exo_fhat35 w
  have n53 : exoU w ≠ fhat (exo w).toZ 3 := fun e => n35 e.symm
  have pA : ∀ y : Point 4, OnFacet (exo w).toZ (exoU w) y ↔ lin (exoU w) y = 0 ∧ 0 < y 1 := by
    intro y
    refine (hA y).trans ?_
    rw [exo_lin3]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0, h1.elim (fun h => absurd h n35) (fun h => by linarith)⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h0, Or.inr (by linarith)⟩
  have pB : ∀ y : Point 4, OnFacet (exo w).toZ (fhat (exo w).toZ 3) y ↔
      y 1 = 0 ∧ lin (exoU w) y < 0 := by
    intro y
    refine (hB y).trans ?_
    rw [exo_lin3]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨by linarith, h1.elim (fun h => absurd h n53) id⟩
    · rintro ⟨h0, h1⟩
      exact ⟨by linarith, Or.inr h1⟩
  refine ⟨pA, pB, (pA _).2 ⟨(exo_onFacet w).1, ?_⟩, tA, tB⟩
  show (0 : ℝ) < 1
  norm_num

/-! ## Receipt -/

/-- **Step `a2_facets` receipt (route F1).**
1. `z = 4`: the nonzero-sum rows are `a, b` (one sign) and `k` (the other sign), the classes are
   collinear with `fhat_k ∈ [fhat_a, fhat_b]`, and `SegFacets` holds for the extreme classes
   `fhat_a`, `fhat_b`: `K+` is cut out by the two extreme classes, at every point of the open
   facet of an extreme class exactly that class vanishes and every other class is strictly
   negative (the facet is `{u_a·y = 0, u_b·y < 0}`, an open half-space in `R^4/1`), only the
   extreme classes have facets, and `facetPt` gives explicit facet points.
2. `z = 3`: the nonzero-sum rows are `p1, p2` (positive) and `n1, n2` (negative), the class
   segments `[fhat_p1, fhat_p2]`, `[fhat_n1, fhat_n2]` cross, and `CrossFacets` holds at all four
   endpoints.
3. `collinear_facets` in general (any network `ZNet 4 7 3`, no exactness needed).
4. Tests: `ex4` (`z = 4`) and `exo w` (`z = 3`, collinear). -/
theorem facets34 :
    (∀ net : ExactFiber 4 7 3,
      (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 4 →
      ∃ a b k : Fin 7, a ≠ b ∧ a ≠ k ∧ b ≠ k ∧
        ((0 < net.val.toZ.s a ∧ 0 < net.val.toZ.s b ∧ net.val.toZ.s k < 0) ∨
          (net.val.toZ.s a < 0 ∧ net.val.toZ.s b < 0 ∧ 0 < net.val.toZ.s k)) ∧
        (∀ j, net.val.toZ.s j ≠ 0 → j = a ∨ j = b ∨ j = k) ∧
        fhat net.val.toZ k ∈ segment ℝ (fhat net.val.toZ a) (fhat net.val.toZ b) ∧
        SegFacets net.val.toZ (fhat net.val.toZ a) (fhat net.val.toZ b)) ∧
    (∀ net : ExactFiber 4 7 3,
      (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3 →
      ∃ p1 p2 n1 n2 : Fin 7, p1 ≠ p2 ∧ n1 ≠ n2 ∧
        0 < net.val.toZ.s p1 ∧ 0 < net.val.toZ.s p2 ∧
        net.val.toZ.s n1 < 0 ∧ net.val.toZ.s n2 < 0 ∧
        (∀ j, net.val.toZ.s j ≠ 0 → j = p1 ∨ j = p2 ∨ j = n1 ∨ j = n2) ∧
        (∃ q, q ∈ segment ℝ (fhat net.val.toZ p1) (fhat net.val.toZ p2) ∧
          q ∈ segment ℝ (fhat net.val.toZ n1) (fhat net.val.toZ n2)) ∧
        CrossFacets net.val.toZ p1 n1 n2 ∧ CrossFacets net.val.toZ p2 n1 n2 ∧
        CrossFacets net.val.toZ n1 p1 p2 ∧ CrossFacets net.val.toZ n2 p1 p2) ∧
    (∀ (nt : ZNet 4 7 3) (a b : Fin 7), nt.s a ≠ 0 → nt.s b ≠ 0 →
      (∀ j, nt.s j ≠ 0 → fhat nt j ∈ segment ℝ (fhat nt a) (fhat nt b)) →
      SegFacets nt (fhat nt a) (fhat nt b)) ∧
    ((∀ y : Point 4, OnFacet ex4.toZ (fhat ex4.toZ 4) y ↔ y 3 = 0 ∧ 0 < y 0) ∧
      (∀ y : Point 4, OnFacet ex4.toZ (fhat ex4.toZ 6) y ↔ y 0 = 0 ∧ 0 < y 3) ∧
      OnFacet ex4.toZ (fhat ex4.toZ 4) ![2, 1, 1, 0] ∧
      OnFacet ex4.toZ (fhat ex4.toZ 6) ![0, 1, 1, 2]) ∧
    (∀ w : ℝ,
      (∀ y : Point 4, OnFacet (exo w).toZ (exoU w) y ↔ lin (exoU w) y = 0 ∧ 0 < y 1) ∧
      (∀ y : Point 4, OnFacet (exo w).toZ (fhat (exo w).toZ 3) y ↔
        y 1 = 0 ∧ lin (exoU w) y < 0) ∧
      OnFacet (exo w).toZ (exoU w) (exoY w)) := by
  obtain ⟨-, eA, eB, -, -, tA, tB⟩ := ex4_facets
  exact ⟨z4_facets, z3_facets, fun nt a b ha hb hs => collinear_facets nt ha hb hs,
    ⟨eA, eB, tA, tB⟩, fun w => ⟨(exo_facets w).1, (exo_facets w).2.1, (exo_facets w).2.2.1⟩⟩

end MaxCaterpillar.Fiber.WipRelay73

#print axioms MaxCaterpillar.Fiber.WipRelay73.facets34
#print axioms MaxCaterpillar.Fiber.WipRelay73.hull_overlap
#print axioms MaxCaterpillar.Fiber.WipRelay73.z4_facets
#print axioms MaxCaterpillar.Fiber.WipRelay73.z3_facets
#print axioms MaxCaterpillar.Fiber.WipRelay73.collinear_facets
#print axioms MaxCaterpillar.Fiber.WipRelay73.crossing_facets
