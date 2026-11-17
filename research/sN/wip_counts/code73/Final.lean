import research.sN.wip_counts.code73.Moves
import research.sN.wip_counts.code73.Classify

/-! # Code moves: every `P7Form` network reaches an identity-code network

* `rdata_AA` : both base neurons always active: a convex path to the canonical split base
  (seventh row unused), a move of the seventh row to `-x3`, a convex path to a base that uses
  the code linearly, then `rdata_lin1`.
* `rdata_merge` : a seventh row proportional to a code row is merged into the code pair.
* `rdata_all` : every invertible code.
* `codeMoveToId` : the target statement.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipCode73

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber BigOperators

/-! ## Linearity of base preactivations in the coefficients -/

lemma bf_cmb (U : Code) (r : Point 4) (g g' : Fin 7 → ℝ) (t : ℝ) (x : Point 4) :
    bf U r (fun j => (1 - t) * g j + t * g' j) x = (1 - t) * bf U r g x + t * bf U r g' x := by
  unfold bf
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

lemma bf_r_irrel (U : Code) (r r' : Point 4) (g : Fin 7 → ℝ) (hg : g 6 = 0) (x : Point 4) :
    bf U r g x = bf U r' g x := by
  rw [bf_expand, bf_expand, hg, zero_mul, zero_mul]

lemma cmb_zero (g g' : Fin 7 → ℝ) : (fun j => (1 - (0 : ℝ)) * g j + 0 * g' j) = g := by
  funext j
  ring

lemma cmb_one (g g' : Fin 7 → ℝ) : (fun j => (1 - (1 : ℝ)) * g j + 1 * g' j) = g' := by
  funext j
  ring

lemma continuous_cmb (g g' : Fin 7 → ℝ) :
    Continuous (fun t : ℝ => (fun j => (1 - t) * g j + t * g' j)) :=
  continuous_pi fun j => ((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)

/-! ## Always-active bases -/

/-- Both base neurons active wherever they matter, with difference equal to the target. -/
def AA (U : Code) (r : Point 4) (g h : Fin 7 → ℝ) : Prop :=
  (∀ x, bf U r g x - bf U r h x = max (x 2) (x 3)) ∧
    (∀ x, 0 < max (x 2) (x 3) → 0 ≤ bf U r h x) ∧ (∀ x, max (x 2) (x 3) < 0 → 0 ≤ bf U r g x)

lemma baseId_of_AA {U : Code} {r : Point 4} {g h : Fin 7 → ℝ} (hA : AA U r g h) :
    BaseId U r g h := by
  intro x
  obtain ⟨hD, hH, hG⟩ := hA
  have hd := hD x
  rcases lt_trichotomy (max (x 2) (x 3)) 0 with hm | hm | hm
  · have hg := hG x hm
    rw [relu_of_nonneg hg, relu_of_nonneg (by linarith)]
    exact hd
  · have e : bf U r g x = bf U r h x := by linarith
    rw [e, hm, sub_self]
  · have hh := hH x hm
    rw [relu_of_nonneg (by linarith), relu_of_nonneg hh]
    exact hd

lemma AA_of {U : Code} {r : Point 4} {g h : Fin 7 → ℝ} (hb : BaseId U r g h)
    (hD : ∀ x, bf U r g x - bf U r h x = max (x 2) (x 3)) : AA U r g h := by
  refine ⟨hD, fun x hm => ?_, fun x hm => ?_⟩
  · by_contra hneg
    push_neg at hneg
    have e := hb x
    have d := hD x
    rw [relu_of_nonpos hneg.le, sub_zero] at e
    rcases le_total (bf U r g x) 0 with hg | hg
    · rw [relu_of_nonpos hg] at e
      linarith
    · rw [relu_of_nonneg hg] at e
      linarith
  · by_contra hneg
    push_neg at hneg
    have e := hb x
    have d := hD x
    rw [relu_of_nonpos hneg.le, zero_sub] at e
    rcases le_total (bf U r h x) 0 with hh | hh
    · rw [relu_of_nonpos hh] at e
      linarith
    · rw [relu_of_nonneg hh] at e
      linarith

lemma AA_cmb {U : Code} {r : Point 4} {g h g' h' : Fin 7 → ℝ} (hA : AA U r g h)
    (hA' : AA U r g' h') {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    AA U r (fun j => (1 - t) * g j + t * g' j) (fun j => (1 - t) * h j + t * h' j) := by
  obtain ⟨d, p, q⟩ := hA
  obtain ⟨d', p', q'⟩ := hA'
  refine ⟨fun x => ?_, fun x hm => ?_, fun x hm => ?_⟩
  · rw [bf_cmb, bf_cmb]
    have := d x
    have := d' x
    linear_combination (1 - t) * d x + t * d' x
  · rw [bf_cmb]
    exact add_nonneg (mul_nonneg (by linarith) (p x hm)) (mul_nonneg ht0 (p' x hm))
  · rw [bf_cmb]
    exact add_nonneg (mul_nonneg (by linarith) (q x hm)) (mul_nonneg ht0 (q' x hm))

/-- A convex path between always-active bases over one code and seventh row. -/
lemma rdata_conv {U : Code} {r : Point 4} {g h g' h' : Fin 7 → ℝ} (hdet : cdet U ≠ 0)
    (hD : ∀ x, bf U r g x - bf U r h x = max (x 2) (x 3)) (hA' : AA U r g' h')
    (H : RData U r g' h') : RData U r g h := by
  intro α β hd hb
  have hA : AA U r g h := AA_of hb hD
  refine rdata_path (fun _ => U) (fun _ => r) (fun t => fun j => (1 - t) * g j + t * g' j)
    (fun t => fun j => (1 - t) * h j + t * h' j) continuous_const continuous_const
    (continuous_cmb g g') (continuous_cmb h h') (fun _ _ _ => hdet) rfl rfl (cmb_zero g g')
    (cmb_zero h h') rfl rfl (cmb_one g g') (cmb_one h h')
    (fun _ t ht0 ht1 => baseId_of_AA (AA_cmb hA hA' ht0 ht1)) H α β hd hb

/-- Move an unused seventh row. -/
lemma rdata_row {U : Code} {r r' : Point 4} {g h : Fin 7 → ℝ} (hdet : cdet U ≠ 0)
    (hg : g 6 = 0) (hh : h 6 = 0) (H : RData U r' g h) : RData U r g h := by
  refine rdata_path (fun _ => U) (fun t => fun i => (1 - t) * r i + t * r' i) (fun _ => g)
    (fun _ => h) continuous_const
    (continuous_pi fun i => ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))
    continuous_const continuous_const (fun _ _ _ => hdet) rfl ?_ rfl rfl rfl ?_ rfl rfl ?_ H
  · funext i
    ring
  · funext i
    ring
  · intro hb t _ _ x
    rw [bf_r_irrel U _ r g hg, bf_r_irrel U _ r h hh]
    exact hb x

/-- The `x3`-coefficients of an invertible code. -/
noncomputable def bet0 (U : Code) : ℝ := -U 1 0 / cdet U

noncomputable def bet1 (U : Code) : ℝ := U 0 0 / cdet U

lemma bet_cl {U : Code} (hdet : cdet U ≠ 0) (x : Point 4) :
    bet0 U * cl U 0 x + bet1 U * cl U 1 x = x 3 := by
  unfold bet0 bet1 cl
  field_simp
  unfold cdet
  ring

lemma max_eq (x : Point 4) : max (x 2) (x 3) = relu (x 2 - x 3) + x 3 := by
  rw [add_comm]
  exact (add_relu_sub' (x 3) (x 2)).symm

/-- Canonical split base, seventh row unused. -/
noncomputable def gS (U : Code) : Fin 7 → ℝ :=
  ![0, 1, relu (bet0 U), relu (-bet0 U), relu (bet1 U), relu (-bet1 U), 0]

noncomputable def hS (U : Code) : Fin 7 → ℝ :=
  ![0, 0, relu (-bet0 U), relu (bet0 U), relu (-bet1 U), relu (bet1 U), 0]

lemma relu_pair (b c : ℝ) : relu b * relu c + relu (-b) * relu (-c) -
    (relu (-b) * relu c + relu b * relu (-c)) = b * c := by
  have e1 := relu_sub_relu_neg b
  have e2 := relu_sub_relu_neg c
  linear_combination (relu c - relu (-c)) * e1 + b * e2

lemma AA_S {U : Code} (hdet : cdet U ≠ 0) (r : Point 4) : AA U r (gS U) (hS U) := by
  have hS0 : ∀ x, 0 ≤ bf U r (hS U) x := by
    intro x
    rw [bf_expand]
    show 0 ≤ 0 * relu (x 0 - x 1) + 0 * relu (x 2 - x 3) + relu (-bet0 U) * relu (cl U 0 x) +
      relu (bet0 U) * relu (-cl U 0 x) + relu (-bet1 U) * relu (cl U 1 x) +
      relu (bet1 U) * relu (-cl U 1 x) + 0 * relu (lin r x)
    have t1 := mul_nonneg (relu_nonneg (-bet0 U)) (relu_nonneg (cl U 0 x))
    have t2 := mul_nonneg (relu_nonneg (bet0 U)) (relu_nonneg (-cl U 0 x))
    have t3 := mul_nonneg (relu_nonneg (-bet1 U)) (relu_nonneg (cl U 1 x))
    have t4 := mul_nonneg (relu_nonneg (bet1 U)) (relu_nonneg (-cl U 1 x))
    linarith
  have hG0 : ∀ x, 0 ≤ bf U r (gS U) x := by
    intro x
    rw [bf_expand]
    show 0 ≤ 0 * relu (x 0 - x 1) + 1 * relu (x 2 - x 3) + relu (bet0 U) * relu (cl U 0 x) +
      relu (-bet0 U) * relu (-cl U 0 x) + relu (bet1 U) * relu (cl U 1 x) +
      relu (-bet1 U) * relu (-cl U 1 x) + 0 * relu (lin r x)
    have t0 := relu_nonneg (x 2 - x 3)
    have t1 := mul_nonneg (relu_nonneg (bet0 U)) (relu_nonneg (cl U 0 x))
    have t2 := mul_nonneg (relu_nonneg (-bet0 U)) (relu_nonneg (-cl U 0 x))
    have t3 := mul_nonneg (relu_nonneg (bet1 U)) (relu_nonneg (cl U 1 x))
    have t4 := mul_nonneg (relu_nonneg (-bet1 U)) (relu_nonneg (-cl U 1 x))
    linarith
  have hD : ∀ x, bf U r (gS U) x - bf U r (hS U) x = max (x 2) (x 3) := by
    intro x
    rw [bf_expand, bf_expand, max_eq]
    show 0 * relu (x 0 - x 1) + 1 * relu (x 2 - x 3) + relu (bet0 U) * relu (cl U 0 x) +
      relu (-bet0 U) * relu (-cl U 0 x) + relu (bet1 U) * relu (cl U 1 x) +
      relu (-bet1 U) * relu (-cl U 1 x) + 0 * relu (lin r x) -
      (0 * relu (x 0 - x 1) + 0 * relu (x 2 - x 3) + relu (-bet0 U) * relu (cl U 0 x) +
      relu (bet0 U) * relu (-cl U 0 x) + relu (-bet1 U) * relu (cl U 1 x) +
      relu (bet1 U) * relu (-cl U 1 x) + 0 * relu (lin r x)) = relu (x 2 - x 3) + x 3
    have p0 := relu_pair (bet0 U) (cl U 0 x)
    have p1 := relu_pair (bet1 U) (cl U 1 x)
    have hb := bet_cl hdet x
    linear_combination p0 + p1 + hb
  exact ⟨hD, fun x _ => hS0 x, fun x _ => hG0 x⟩

/-- Split base using the seventh row `-x3`; the code is used linearly. -/
def rS : Point 4 := ![0, 0, 0, -1]

noncomputable def gR (U : Code) : Fin 7 → ℝ := ![0, 1, bet0 U, -bet0 U, bet1 U, -bet1 U, 1]

def hR : Fin 7 → ℝ := ![0, 0, 0, 0, 0, 0, 1]

lemma AA_R {U : Code} (hdet : cdet U ≠ 0) : AA U rS (gR U) hR := by
  have hl : ∀ x : Point 4, lin rS x = -x 3 := by
    intro x
    rw [lin4]
    show 0 * x 0 + 0 * x 1 + 0 * x 2 + -1 * x 3 = -x 3
    ring
  have hg : ∀ x, bf U rS (gR U) x = relu (x 2 - x 3) + x 3 + relu (-x 3) := by
    intro x
    rw [bf_expand, hl]
    show 0 * relu (x 0 - x 1) + 1 * relu (x 2 - x 3) + bet0 U * relu (cl U 0 x) +
      -bet0 U * relu (-cl U 0 x) + bet1 U * relu (cl U 1 x) + -bet1 U * relu (-cl U 1 x) +
      1 * relu (-x 3) = _
    have e0 := relu_sub_relu_neg (cl U 0 x)
    have e1 := relu_sub_relu_neg (cl U 1 x)
    have hb := bet_cl hdet x
    linear_combination bet0 U * e0 + bet1 U * e1 + hb
  have hh : ∀ x, bf U rS hR x = relu (-x 3) := by
    intro x
    rw [bf_expand, hl]
    show 0 * relu (x 0 - x 1) + 0 * relu (x 2 - x 3) + 0 * relu (cl U 0 x) +
      0 * relu (-cl U 0 x) + 0 * relu (cl U 1 x) + 0 * relu (-cl U 1 x) + 1 * relu (-x 3) = _
    ring
  refine ⟨fun x => ?_, fun x _ => ?_, fun x _ => ?_⟩
  · rw [hg, hh, max_eq]
    ring
  · rw [hh]
    exact relu_nonneg _
  · rw [hg]
    have := relu_sub_relu_neg (x 3)
    have := relu_nonneg (x 3)
    have := relu_nonneg (x 2 - x 3)
    linarith

/-- **Always-active bases reach the identity code.** -/
theorem rdata_AA {U : Code} {r : Point 4} {g h : Fin 7 → ℝ} (hdet : cdet U ≠ 0)
    (hU0 : U 0 0 ≠ 0) (hD : ∀ x, bf U r g x - bf U r h x = max (x 2) (x 3)) :
    RData U r g h := by
  apply rdata_conv hdet hD (AA_S hdet r)
  apply rdata_row (r' := rS) hdet rfl rfl
  apply rdata_conv hdet (AA_S hdet rS).1 (AA_R hdet)
  exact rdata_lin1 hdet hU0 rS (gR U) hR (by show bet1 U + -bet1 U = 0; ring)
    (by show (0 : ℝ) + 0 = 0; ring)

/-! ## A seventh row proportional to a code row -/

/-- The standard basis vector of `Fin 7 → ℝ`. -/
def bas (j i : Fin 7) : ℝ := if i = j then 1 else 0

lemma sum_single (f : Fin 7 → ℝ) (j : Fin 7) (c : ℝ) :
    (∑ i, c * bas j i * f i) = c * f j := by
  rw [Finset.sum_eq_single j]
  · simp [bas]
  · intro b _ hb
    simp [bas, hb]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

lemma bf_upd (U : Code) (r : Point 4) (g : Fin 7 → ℝ) (j : Fin 7) (c d : ℝ) (x : Point 4) :
    bf U r (fun i => g i + c * bas j i - d * bas 6 i) x =
      bf U r g x + c * relu (pre1 U r x j) - d * relu (pre1 U r x 6) := by
  unfold bf
  rw [← sum_single (fun i => relu (pre1 U r x i)) j c,
    ← sum_single (fun i => relu (pre1 U r x i)) 6 d, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

/-- **Merge a seventh row proportional to a code feature into that feature.** -/
theorem rdata_merge {U : Code} {r : Point 4} {g h : Fin 7 → ℝ} (hdet : cdet U ≠ 0) (j : Fin 7)
    (hj6 : j ≠ 6) (hj0 : j ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hlin : ∀ x, lin r x = κ * pre1 U r x j)
    (H : ∀ g' h' : Fin 7 → ℝ, g' 0 = g 0 → h' 0 = h 0 → RData U 0 g' h') : RData U r g h := by
  let mv : (Fin 7 → ℝ) → ℝ → Fin 7 → ℝ := fun v t =>
    fun i => v i + (t * v 6 * κ) * bas j i - (t * v 6) * bas 6 i
  have hmv : ∀ v, Continuous (mv v) := fun v =>
    continuous_pi fun i => ((continuous_const.add (((continuous_id.mul continuous_const).mul
      continuous_const).mul continuous_const)).sub
      ((continuous_id.mul continuous_const).mul continuous_const))
  have hbf : ∀ v t x, bf U r (mv v t) x = bf U r v x := by
    intro v t x
    show bf U r (fun i => v i + (t * v 6 * κ) * bas j i -
      (t * v 6) * bas 6 i) x = _
    rw [bf_upd]
    have e6 : relu (pre1 U r x 6) = κ * relu (pre1 U r x j) := by
      show relu (lin r x) = _
      rw [hlin, relu_mul_pos hκ]
    rw [e6]
    ring
  have em0 : ∀ v, mv v 0 = v := by
    intro v
    funext i
    show v i + (0 * v 6 * κ) * bas j i - (0 * v 6) * bas 6 i = v i
    ring
  have h6 : ∀ v, mv v 1 6 = 0 := by
    intro v
    show v 6 + (1 * v 6 * κ) * bas j 6 - (1 * v 6) * bas 6 6 = 0
    have e1 : bas j 6 = 0 := if_neg (Ne.symm hj6)
    have e2 : bas 6 6 = 1 := if_pos rfl
    rw [e1, e2]
    ring
  have h0 : ∀ v, mv v 1 0 = v 0 := by
    intro v
    show v 0 + (1 * v 6 * κ) * bas j 0 - (1 * v 6) * bas 6 0 = v 0
    have e1 : bas j 0 = 0 := if_neg (Ne.symm hj0)
    have e2 : bas 6 0 = 0 := if_neg (by decide)
    rw [e1, e2]
    ring
  refine rdata_path (fun _ => U) (fun _ => r) (mv g) (mv h) continuous_const continuous_const
    (hmv g) (hmv h) (fun _ _ _ => hdet) rfl rfl (em0 g) (em0 h) rfl rfl rfl rfl ?_
    (rdata_row hdet (h6 g) (h6 h) (H _ _ (h0 g) (h0 h)))
  intro hb t _ _ x
  rw [hbf g t x, hbf h t x]
  exact hb x

/-! ## Assembly over codes without the `x3` line -/

/-- **Classification over a code without `x3`.** -/
theorem classify {U : Code} {r : Point 4} {g h : Fin 7 → ℝ} (hb : BaseId U r g h)
    (hg0 : g 0 = 0) (hh0 : h 0 = 0) (hr0 : r 0 = 0) (hU0 : U 0 0 ≠ 0) (hU1 : U 1 0 ≠ 0)
    (hdet : cdet U ≠ 0)
    (hgen : r 1 = 0 ∨ ((r 2 ≠ 0 ∨ r 3 * U 0 0 - r 1 * U 0 1 ≠ 0) ∧
      (r 2 ≠ 0 ∨ r 3 * U 1 0 - r 1 * U 1 1 ≠ 0))) :
    (g 2 + g 3 = 0 ∧ h 2 + h 3 = 0) ∨ ∀ x, bf U r g x - bf U r h x = max (x 2) (x 3) := by
  have hgen0 : r 1 = 0 ∨ r 2 ≠ 0 ∨ r 3 * U 0 0 - r 1 * U 0 1 ≠ 0 := by
    rcases hgen with h' | ⟨h', _⟩
    · exact Or.inl h'
    · exact Or.inr h'
  have hgen1 : r 1 = 0 ∨ r 2 ≠ 0 ∨ r 3 * U 1 0 - r 1 * U 1 1 ≠ 0 := by
    rcases hgen with h' | ⟨_, h'⟩
    · exact Or.inl h'
    · exact Or.inr h'
  have hc0 := kinkEq0 hb hg0 hh0 hr0 hU0 hdet hgen0
  have hc1 : g 4 + g 5 = h 4 + h 5 := by
    have hbs := baseId_pSw hdet hb
    have hdet' : cdet (swp U) ≠ 0 := by rw [cdet_swp]; exact neg_ne_zero.mpr hdet
    exact kinkEq0 hbs hg0 hh0 hr0 hU1 hdet' hgen1
  have e6 : r 1 ≠ 0 → g 6 = h 6 := fun hr1 =>
    kinkEq6 hb hg0 hh0 hr0 hr1 hU0 hU1 (hgen.resolve_left hr1).1 (hgen.resolve_left hr1).2
  by_cases hz : g 2 + g 3 = 0
  · left
    exact ⟨hz, by linarith⟩
  · right
    exact allActive hb hg0 hh0 hr0 hU0 hdet hgen0 hc0 hc1 e6 hz


theorem rdata_class {U : Code} {r : Point 4} {g h : Fin 7 → ℝ} (hdet : cdet U ≠ 0)
    (hU0 : U 0 0 ≠ 0) (hU1 : U 1 0 ≠ 0) (hg0 : g 0 = 0) (hh0 : h 0 = 0) (hr0 : r 0 = 0)
    (hgen : r 1 = 0 ∨ ((r 2 ≠ 0 ∨ r 3 * U 0 0 - r 1 * U 0 1 ≠ 0) ∧
      (r 2 ≠ 0 ∨ r 3 * U 1 0 - r 1 * U 1 1 ≠ 0))) :
    RData U r g h := by
  intro α β hd hb
  rcases classify hb hg0 hh0 hr0 hU0 hU1 hdet hgen with ⟨l0, l0'⟩ | hD
  · have hdet' : cdet (swp U) ≠ 0 := by rw [cdet_swp]; exact neg_ne_zero.mpr hdet
    exact rdata_pSw hdet (rdata_lin1 hdet' hU1 r _ _ l0 l0') α β hd hb
  · exact rdata_AA hdet hU0 hD α β hd hb

lemma lin_prop {U : Code} {r : Point 4} (k : Fin 2) (hr0 : r 0 = 0) (hr2 : r 2 = 0)
    (hk : r 3 * U k 0 - r 1 * U k 1 = 0) (hUk : U k 0 ≠ 0) (x : Point 4) :
    lin r x = (r 1 / U k 0) * cl U k x := by
  rw [lin4, hr0, hr2]
  unfold cl
  rw [div_mul_eq_mul_div, eq_div_iff hUk]
  linear_combination x 3 * hk

theorem rdata_free0 {U : Code} {r : Point 4} {g h : Fin 7 → ℝ} (hdet : cdet U ≠ 0)
    (hU0 : U 0 0 ≠ 0) (hU1 : U 1 0 ≠ 0) (hg0 : g 0 = 0) (hh0 : h 0 = 0) (hr0 : r 0 = 0) :
    RData U r g h := by
  by_cases hgen : r 1 = 0 ∨ ((r 2 ≠ 0 ∨ r 3 * U 0 0 - r 1 * U 0 1 ≠ 0) ∧
      (r 2 ≠ 0 ∨ r 3 * U 1 0 - r 1 * U 1 1 ≠ 0))
  · exact rdata_class hdet hU0 hU1 hg0 hh0 hr0 hgen
  have hr1 : r 1 ≠ 0 := fun e => hgen (Or.inl e)
  have Hz : ∀ g' h' : Fin 7 → ℝ, g' 0 = g 0 → h' 0 = h 0 → RData U 0 g' h' :=
    fun g' h' e1 e2 => rdata_class hdet hU0 hU1 (e1.trans hg0) (e2.trans hh0) rfl (Or.inl rfl)
  -- the seventh row is proportional to a code row
  have hk : ∃ k : Fin 2, U k 0 ≠ 0 ∧ r 2 = 0 ∧ r 3 * U k 0 - r 1 * U k 1 = 0 := by
    by_contra hc
    push_neg at hc
    apply hgen
    right
    constructor
    · by_cases h2 : r 2 = 0
      · exact Or.inr (hc 0 hU0 h2)
      · exact Or.inl h2
    · by_cases h2 : r 2 = 0
      · exact Or.inr (hc 1 hU1 h2)
      · exact Or.inl h2
  obtain ⟨k, hUk, hr2, hkk⟩ := hk
  have hk01 : k = 0 ∨ k = 1 := by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hk01 with rfl | rfl
  · have hl := lin_prop 0 hr0 hr2 hkk hUk
    have hκ : r 1 / U 0 0 ≠ 0 := div_ne_zero hr1 hUk
    rcases lt_or_gt_of_ne hκ with hneg | hpos
    · refine rdata_merge hdet 3 (by decide) (by decide) (κ := -(r 1 / U 0 0)) (by linarith)
        (fun x => ?_) Hz
      rw [hl x]
      show _ = -(r 1 / U 0 0) * -cl U 0 x
      ring
    · exact rdata_merge hdet 2 (by decide) (by decide) hpos (fun x => hl x) Hz
  · have hl := lin_prop 1 hr0 hr2 hkk hUk
    have hκ : r 1 / U 1 0 ≠ 0 := div_ne_zero hr1 hUk
    rcases lt_or_gt_of_ne hκ with hneg | hpos
    · refine rdata_merge hdet 5 (by decide) (by decide) (κ := -(r 1 / U 1 0)) (by linarith)
        (fun x => ?_) Hz
      rw [hl x]
      show _ = -(r 1 / U 1 0) * -cl U 1 x
      ring
    · exact rdata_merge hdet 4 (by decide) (by decide) hpos (fun x => hl x) Hz

/-- Codes without the `x3` line: first make the base ignore `x0`. -/
theorem rdata_free {U : Code} (hdet : cdet U ≠ 0) (hU0 : U 0 0 ≠ 0) (hU1 : U 1 0 ≠ 0)
    (r : Point 4) (g h : Fin 7 → ℝ) : RData U r g h := by
  apply rdata_map hdet (l := 0) (l' := 1) (μ := 0) (ν := 1) le_rfl one_pos one_pos
  rw [mU_one]
  exact rdata_free0 hdet hU0 hU1 (by simp [mG]) (by simp [mG]) (by simp [mR])

theorem rdata_all {U : Code} (hdet : cdet U ≠ 0) (r : Point 4) (g h : Fin 7 → ℝ) :
    RData U r g h := by
  by_cases h10 : U 1 0 = 0
  · exact rdata_U10 hdet h10 r g h
  by_cases h00 : U 0 0 = 0
  · exact rdata_U00 hdet h00 r g h
  exact rdata_free hdet h00 h10 r g h

/-! ## The target -/

theorem codeMoveToId (net : ExactFiber 4 7 3) (h : P7Form net.val) :
    (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
        ConnectedComponents.mk (quotientMk ref73) ∨
      ∃ net' : ExactFiber 4 7 3, P7FormId net'.val ∧
        (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
          ConnectedComponents.mk (quotientMk net') := by
  right
  obtain ⟨hz, hw, U, α, β, hdet, d1, d2, h0, h1, h2, h3, h4, h5, hc⟩ := h
  have hd : Dual U α β := ⟨d1, d2⟩
  have heq : net.val = p7 U α β (net.val.W₁ 6) (net.val.W₂ 0) (net.val.W₂ 1) := by
    apply net_ext
    · funext j
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · rfl
    · exact hz.1
    · funext k
      fin_cases k
      · rfl
      · rfl
      · exact hc
    · exact hz.2.1
    · exact hw
    · exact hz.2.2
  have hb : BaseId U (net.val.W₁ 6) (net.val.W₂ 0) (net.val.W₂ 1) :=
    baseId_of_exact hd (fun x => by rw [← heq]; exact net.property x)
  have e : net = P U α β _ _ _ hd hb := Subtype.ext heq
  obtain ⟨n', hn', hq⟩ := rdata_all hdet _ _ _ α β hd hb
  refine ⟨n', hn', ?_⟩
  rw [e]
  exact hq

end MaxCaterpillar.Fiber.WipCode73
