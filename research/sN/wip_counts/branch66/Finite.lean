import Mathlib.Algebra.BigOperators.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Finite classification of the two junction flows of a mixed residual identity

A level point is `p = (mx₁, mx₂, mx₆) : ℝ × ℝ × ℝ`; its third ray value is
`x3 p = mx₂ + mx₆ - mx₁`. `E` is a finite set of level points with nonzero weights `c p`.
The hypotheses `L1`, `L2`, `L6` are the class conditions of a mixed residual identity on the
sectors `S1`, `S2`, `S6` (target classes `(1, 1+t)`, `(1+t, t)`, `(-t, 1)`), restricted to classes
whose points have `mx₁ > 0` or `mx₂ > 0`.

`junction_classification`: if `E` has at most four points, the weights form one of two patterns,

* chart A: `1` at `(1, 1+t, -t)`, `-1` at `(m, 1+t, m-1-t)`, `1` at `(m, 1+t, m-1)`, with `m ≤ 0`;
* chart B: `1` at `(1, 1+t, 0)`, `1` at `(1, v, -t)`, `-1` at `(1, v, 0)`, with `v ≤ 0`.

Consumer: `Reduce.lean` (the neuron-level dichotomy at second width six).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipBranch66

open BigOperators

abbrev Pt := ℝ × ℝ × ℝ

/-- The third ray value of a level point. -/
def x3 (p : Pt) : ℝ := p.2.1 + p.2.2 - p.1

structure Junction (t : ℝ) (E : Finset Pt) (c : Pt → ℝ) : Prop where
  ht : 0 < t
  hc : ∀ p ∈ E, c p ≠ 0
  hcard : E.card ≤ 4
  L1 : ∀ u v : ℝ, (0 < u ∨ 0 < v) →
    (∑ p in E.filter (fun p : Pt => p.1 = u ∧ p.2.1 = v), c p) =
      if u = 1 ∧ v = 1 + t then 1 else 0
  L2 : ∀ u v : ℝ, 0 < u →
    (∑ p in E.filter (fun p : Pt => p.2.1 = u ∧ x3 p = v), c p) =
      if u = 1 + t ∧ v = t then 1 else 0
  L6 : ∀ u v : ℝ, 0 < v →
    (∑ p in E.filter (fun p : Pt => p.2.2 = u ∧ p.1 = v), c p) =
      if u = -t ∧ v = 1 then 1 else 0

variable {E : Finset Pt} {c : Pt → ℝ}

/-! ## Finset helpers -/

theorem five_false (hE : E.card ≤ 4) {a b d e f : Pt} (ha : a ∈ E) (hb : b ∈ E) (hd : d ∈ E)
    (he : e ∈ E) (hf : f ∈ E) (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    False := by
  have hsub : ({a, b, d, e, f} : Finset Pt) ⊆ E := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have h5 : ({a, b, d, e, f} : Finset Pt).card = 5 := by
    rw [Finset.card_insert_of_not_mem (by simp [hab, had, hae, haf]),
      Finset.card_insert_of_not_mem (by simp [hbd, hbe, hbf]),
      Finset.card_insert_of_not_mem (by simp [hde, hdf]),
      Finset.card_insert_of_not_mem (by simp [hef]), Finset.card_singleton]
  have hle := Finset.card_le_of_subset hsub
  rw [h5] at hle
  have := hle.trans hE
  norm_num at this

theorem sum_one (P : Pt → Prop) [DecidablePred P] {p : Pt} (hp : p ∈ E) (hP : P p)
    (h : ∀ q ∈ E, P q → q = p) : (∑ q in E.filter P, c q) = c p := by
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_filter.mpr ⟨hp, hP⟩)]
  intro q hq hne
  exact absurd (h q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2) hne

theorem sum_two (P : Pt → Prop) [DecidablePred P] {p q : Pt} (hp : p ∈ E) (hq : q ∈ E)
    (hpq : p ≠ q) (hPp : P p) (hPq : P q) (h : ∀ r ∈ E, P r → r = p ∨ r = q) :
    (∑ r in E.filter P, c r) = c p + c q := by
  have hfil : E.filter P = {p, q} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hPr⟩
      exact h r hr hPr
    · rintro (rfl | rfl)
      · exact ⟨hp, hPp⟩
      · exact ⟨hq, hPq⟩
  rw [hfil, Finset.sum_pair hpq]

theorem sum_zero (P : Pt → Prop) [DecidablePred P] (h : ∀ r ∈ E, ¬ P r) :
    (∑ r in E.filter P, c r) = 0 := by
  apply Finset.sum_eq_zero
  intro r hr
  exact absurd (Finset.mem_filter.mp hr).2 (h r (Finset.mem_filter.mp hr).1)

theorem ex_ne_zero (P : Pt → Prop) [DecidablePred P] (h : (∑ r in E.filter P, c r) ≠ 0) :
    ∃ r ∈ E, P r := by
  obtain ⟨r, hr, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨r, (Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2⟩

theorem ex_other (P : Pt → Prop) [DecidablePred P] {p : Pt} (hp : p ∈ E) (hP : P p)
    (h : (∑ r in E.filter P, c r) ≠ c p) : ∃ r ∈ E, P r ∧ r ≠ p := by
  by_contra hne
  push_neg at hne
  exact h (sum_one P hp hP hne)

/-- Three known distinct points outside a class leave room for at most one member. -/
theorem excl3 (hE : E.card ≤ 4) {k₁ k₂ k₃ : Pt} (h₁ : k₁ ∈ E) (h₂ : k₂ ∈ E) (h₃ : k₃ ∈ E)
    (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃) (P : Pt → Prop)
    (hn₁ : ¬ P k₁) (hn₂ : ¬ P k₂) (hn₃ : ¬ P k₃) {s : Pt} (hs : s ∈ E) (hPs : P s) :
    ∀ q ∈ E, P q → q = s := by
  intro q hq hPq
  by_contra hqs
  have ne_of (k : Pt) (hk : ¬ P k) (r : Pt) (hr : P r) : k ≠ r := fun e => hk (e ▸ hr)
  exact five_false hE h₁ h₂ h₃ hs hq h12 h13 (ne_of _ hn₁ _ hPs) (ne_of _ hn₁ _ hPq)
    h23 (ne_of _ hn₂ _ hPs) (ne_of _ hn₂ _ hPq) (ne_of _ hn₃ _ hPs) (ne_of _ hn₃ _ hPq)
    (fun e => hqs e.symm)

/-- The sum over a class whose only member is `s`, all three known points being outside. -/
theorem sum_excl3 (hE : E.card ≤ 4) {k₁ k₂ k₃ : Pt} (h₁ : k₁ ∈ E) (h₂ : k₂ ∈ E) (h₃ : k₃ ∈ E)
    (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃) (P : Pt → Prop) [DecidablePred P]
    (hn₁ : ¬ P k₁) (hn₂ : ¬ P k₂) (hn₃ : ¬ P k₃) {s : Pt} (hs : s ∈ E) (hPs : P s) :
    (∑ q in E.filter P, c q) = c s :=
  sum_one P hs hPs (excl3 hE h₁ h₂ h₃ h12 h13 h23 P hn₁ hn₂ hn₃ hs hPs)

theorem mk_eq {p : Pt} {a b d : ℝ} (h1 : p.1 = a) (h2 : p.2.1 = b) (h3 : p.2.2 = d) :
    p = (a, b, d) :=
  Prod.ext h1 (Prod.ext h2 h3)

theorem ne1 {p q : Pt} (h : p.1 ≠ q.1) : p ≠ q := fun e => h (by rw [e])
theorem ne2 {p q : Pt} (h : p.2.1 ≠ q.2.1) : p ≠ q := fun e => h (by rw [e])
theorem ne3 {p q : Pt} (h : p.2.2 ≠ q.2.2) : p ≠ q := fun e => h (by rw [e])
theorem neX {p q : Pt} (h : x3 p ≠ x3 q) : p ≠ q := fun e => h (by rw [e])

@[simp] theorem x3_mk (a b d : ℝ) : x3 (a, b, d) = b + d - a := rfl

/-! ## The weight at the chart-A carrier point is one -/

theorem la_weight {t : ℝ} (h : Junction t E c) (hLA : ((1 : ℝ), 1 + t, -t) ∈ E) :
    c ((1 : ℝ), 1 + t, -t) = 1 := by
  have ht := h.ht
  by_contra hx
  -- a second point on the `S6` carrier class
  have h6 := h.L6 (-t) 1 one_pos
  rw [if_pos ⟨rfl, rfl⟩] at h6
  obtain ⟨pa, hpa, ⟨hpa3, hpa1⟩, hpane⟩ :=
    ex_other (c := c) (fun p : Pt => p.2.2 = -t ∧ p.1 = 1) hLA ⟨rfl, rfl⟩
      (by rw [h6]; exact fun e => hx e.symm)
  have hpa2 : pa.2.1 ≠ 1 + t := fun e => hpane (mk_eq hpa1 e hpa3)
  -- a second point on the `S1` carrier class
  have h1 := h.L1 1 (1 + t) (Or.inl one_pos)
  rw [if_pos ⟨rfl, rfl⟩] at h1
  obtain ⟨pb, hpb, ⟨hpb1, hpb2⟩, hpbne⟩ :=
    ex_other (c := c) (fun p : Pt => p.1 = 1 ∧ p.2.1 = 1 + t) hLA ⟨rfl, rfl⟩
      (by rw [h1]; exact fun e => hx e.symm)
  -- a second point on the `S2` class `(1+t, 0)`
  have h2 := h.L2 (1 + t) 0 (by linarith)
  rw [if_neg (fun e => by linarith [e.2])] at h2
  obtain ⟨pc, hpc, ⟨hpc2, hpcx⟩, hpcne⟩ :=
    ex_other (c := c) (fun p : Pt => p.2.1 = 1 + t ∧ x3 p = 0) hLA ⟨rfl, by simp⟩
      (by rw [h2]; exact Ne.symm (h.hc _ hLA))
  have hpc1 : pc.1 ≠ 1 := by
    intro e
    apply hpcne
    apply mk_eq e hpc2
    simp only [x3] at hpcx
    linarith
  -- the class `(1, mx₂ pa)` of `S1` contains only `pa`
  have h1a := h.L1 1 pa.2.1 (Or.inl one_pos)
  rw [if_neg (fun e => hpa2 e.2)] at h1a
  have hsum : (∑ p in E.filter (fun p : Pt => p.1 = 1 ∧ p.2.1 = pa.2.1), c p) = c pa := by
    apply sum_one _ hpa ⟨hpa1, rfl⟩
    rintro q hq ⟨hq1, hq2⟩
    by_contra hqa
    exact five_false h.hcard hLA hpa hpb hpc hq (Ne.symm hpane) (Ne.symm hpbne)
      (Ne.symm hpcne) (ne2 (by rw [hq2]; exact fun e => hpa2 e.symm))
      (ne2 (by rw [hpb2]; exact hpa2)) (ne1 (by rw [hpa1]; exact fun e => hpc1 e.symm))
      (fun e => hqa e.symm) (ne1 (by rw [hpb1]; exact fun e => hpc1 e.symm))
      (ne2 (by rw [hpb2, hq2]; exact fun e => hpa2 e.symm))
      (ne1 (by rw [hq1]; exact hpc1))
  rw [hsum] at h1a
  exact h.hc pa hpa h1a

/-! ## Chart A -/

theorem partA {t : ℝ} (h : Junction t E c) (hLA : ((1 : ℝ), 1 + t, -t) ∈ E)
    (hx : c ((1 : ℝ), 1 + t, -t) = 1) :
    ∃ m : ℝ, m ≤ 0 ∧ c (m, 1 + t, m - 1 - t) = -1 ∧ c (m, 1 + t, m - 1) = 1 := by
  have ht := h.ht
  have hE := h.hcard
  set LA : Pt := ((1 : ℝ), 1 + t, -t) with hLAdef
  -- the partner `P` of the carrier in the `S2` class `(1+t, 0)`
  have h20 := h.L2 (1 + t) 0 (by linarith)
  rw [if_neg (fun e => by linarith [e.2])] at h20
  obtain ⟨P, hP, ⟨hP2, hPx⟩, hPne⟩ :=
    ex_other (c := c) (fun p : Pt => p.2.1 = 1 + t ∧ x3 p = 0) hLA ⟨rfl, by simp⟩
      (by rw [h20, hx]; norm_num)
  have hPeq : ∃ m : ℝ, m ≠ 1 ∧ P = (m, 1 + t, m - 1 - t) := by
    refine ⟨P.1, ?_, mk_eq rfl hP2 (by simp only [x3] at hPx; linarith)⟩
    intro e
    apply hPne
    exact mk_eq e hP2 (by simp only [x3] at hPx; linarith)
  obtain ⟨m, hm1, rfl⟩ := hPeq
  set P : Pt := (m, 1 + t, m - 1 - t) with hPdef
  have hLAP : LA ≠ P := ne1 (show (1 : ℝ) ≠ m from fun e => hm1 e.symm)
  -- the partner `Q` in the `S1` class `(m, 1+t)`
  have h1m := h.L1 m (1 + t) (Or.inr (by linarith))
  rw [if_neg (fun e => hm1 e.1)] at h1m
  obtain ⟨Q, hQ, ⟨hQ1, hQ2⟩, hQne⟩ :=
    ex_other (c := c) (fun p : Pt => p.1 = m ∧ p.2.1 = 1 + t) hP ⟨rfl, rfl⟩
      (by rw [h1m]; exact Ne.symm (h.hc _ hP))
  have hQ3 : Q.2.2 ≠ m - 1 - t := fun e => hQne (mk_eq hQ1 hQ2 e)
  have hLAQ : LA ≠ Q := ne1 (by rw [hQ1]; exact fun e => hm1 e.symm)
  -- `Q` sits on the `S2` carrier class
  have hQt : Q.2.2 = m - 1 := by
    by_contra hQt
    have hxQ : x3 Q = 1 + t + Q.2.2 - m := by simp only [x3, hQ1, hQ2]
    have hyt : x3 Q ≠ t := by rw [hxQ]; intro e; apply hQt; linarith
    have hy0 : x3 Q ≠ 0 := by rw [hxQ]; intro e; apply hQ3; linarith
    have h2y := h.L2 (1 + t) (x3 Q) (by linarith)
    rw [if_neg (fun e => hyt e.2)] at h2y
    obtain ⟨R, hR, ⟨hR2, hRx⟩, hRne⟩ :=
      ex_other (c := c) (fun p : Pt => p.2.1 = 1 + t ∧ x3 p = x3 Q) hQ ⟨hQ2, rfl⟩
        (by rw [h2y]; exact Ne.symm (h.hc _ hQ))
    have h2t := h.L2 (1 + t) t (by linarith)
    rw [if_pos ⟨rfl, rfl⟩] at h2t
    have hzero : (∑ p in E.filter (fun p : Pt => p.2.1 = 1 + t ∧ x3 p = t), c p) = 0 := by
      apply sum_zero
      rintro S hS ⟨_, hSx⟩
      have hxLA : x3 LA = 0 := by simp [hLAdef]
      have hxP : x3 P = 0 := by simp [hPdef]
      exact five_false hE hLA hP hQ hR hS hLAP hLAQ
        (neX (by rw [hxLA, hRx]; exact Ne.symm hy0))
        (neX (by rw [hxLA, hSx]; exact ne_of_lt ht))
        (Ne.symm hQne) (neX (by rw [hxP, hRx]; exact Ne.symm hy0))
        (neX (by rw [hxP, hSx]; exact ne_of_lt ht))
        (Ne.symm hRne) (neX (by rw [hSx]; exact hyt))
        (neX (by rw [hRx, hSx]; exact hyt))
    rw [hzero] at h2t
    norm_num at h2t
  have hQeq : Q = (m, 1 + t, m - 1) := mk_eq hQ1 hQ2 hQt
  subst hQeq
  set Q : Pt := (m, 1 + t, m - 1) with hQdef
  have hPQ : P ≠ Q := Ne.symm hQne
  -- weight of `P`
  have hcP : c P = -1 := by
    have hsum : (∑ p in E.filter (fun p : Pt => p.2.1 = 1 + t ∧ x3 p = 0), c p) =
        c LA + c P := by
      apply sum_two _ hLA hP hLAP ⟨rfl, by simp [hLAdef]⟩ ⟨rfl, by simp [hPdef]⟩
      rintro S hS ⟨hS2, hSx⟩
      by_contra hne
      push_neg at hne
      have hS3 : S.2.2 = S.1 - 1 - t := by simp only [x3, hS2] at hSx; linarith
      have hS1a : S.1 ≠ 1 := fun e => hne.1 (mk_eq e hS2 (by rw [hS3, e]; ring))
      have hS1m : S.1 ≠ m := fun e => hne.2 (mk_eq e hS2 (by rw [hS3, e]))
      have h1S := h.L1 S.1 (1 + t) (Or.inr (by linarith))
      rw [if_neg (fun e => hS1a e.1)] at h1S
      rw [sum_excl3 hE hLA hP hQ hLAP hLAQ hPQ (fun p : Pt => p.1 = S.1 ∧ p.2.1 = 1 + t)
        (fun e => hS1a e.1.symm) (fun e => hS1m e.1.symm) (fun e => hS1m e.1.symm) hS
        ⟨rfl, hS2⟩] at h1S
      exact h.hc S hS h1S
    rw [hsum, hx] at h20
    linarith
  -- weight of `Q`
  have hcQ : c Q = 1 := by
    have hsum : (∑ p in E.filter (fun p : Pt => p.1 = m ∧ p.2.1 = 1 + t), c p) =
        c P + c Q := by
      apply sum_two _ hP hQ hPQ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      rintro S hS ⟨hS1, hS2⟩
      by_contra hne
      push_neg at hne
      have hxS : x3 S = 1 + t + S.2.2 - m := by simp only [x3, hS1, hS2]
      have hS0 : x3 S ≠ 0 := by
        rw [hxS]; intro e; exact hne.1 (mk_eq hS1 hS2 (by linarith))
      have hSt : x3 S ≠ t := by
        rw [hxS]; intro e; exact hne.2 (mk_eq hS1 hS2 (by linarith))
      have h2S := h.L2 (1 + t) (x3 S) (by linarith)
      rw [if_neg (fun e => hSt e.2)] at h2S
      rw [sum_excl3 hE hLA hP hQ hLAP hLAQ hPQ (fun p : Pt => p.2.1 = 1 + t ∧ x3 p = x3 S)
        (fun e => hS0 (by rw [← e.2]; simp [hLAdef]))
        (fun e => hS0 (by rw [← e.2]; simp [hPdef]))
        (fun e => hSt (by rw [← e.2]; simp [hQdef]; ring)) hS ⟨hS2, rfl⟩] at h2S
      exact h.hc S hS h2S
    rw [hsum, hcP] at h1m
    linarith
  -- `m ≤ 0`
  refine ⟨m, ?_, hcP, hcQ⟩
  by_contra hm0
  push_neg at hm0
  have h6P := h.L6 (m - 1 - t) m hm0
  rw [if_neg (fun e => hm1 e.2)] at h6P
  obtain ⟨R, hR, ⟨hR3, hR1⟩, hRne⟩ :=
    ex_other (c := c) (fun p : Pt => p.2.2 = m - 1 - t ∧ p.1 = m) hP ⟨rfl, rfl⟩
      (by rw [h6P, hcP]; norm_num)
  have h6Q := h.L6 (m - 1) m hm0
  rw [if_neg (fun e => hm1 e.2)] at h6Q
  obtain ⟨R', hR', ⟨hR'3, hR'1⟩, hR'ne⟩ :=
    ex_other (c := c) (fun p : Pt => p.2.2 = m - 1 ∧ p.1 = m) hQ ⟨rfl, rfl⟩
      (by rw [h6Q, hcQ]; norm_num)
  have hm1' : (1 : ℝ) ≠ m := fun e => hm1 e.symm
  have htt : m - 1 - t ≠ m - 1 := by intro e; linarith
  exact five_false hE hLA hP hQ hR hR' hLAP hLAQ (ne1 (by rw [hR1]; exact hm1'))
    (ne1 (by rw [hR'1]; exact hm1')) hPQ (Ne.symm hRne)
    (ne3 (by rw [hR'3]; exact htt)) (ne3 (by rw [hR3]; exact Ne.symm htt))
    (Ne.symm hR'ne) (ne3 (by rw [hR3, hR'3]; exact htt))

/-! ## Chart B -/

theorem partB {t : ℝ} (h : Junction t E c) (hLA : ((1 : ℝ), 1 + t, -t) ∉ E) :
    ∃ v : ℝ, v ≤ 0 ∧ c ((1 : ℝ), 1 + t, 0) = 1 ∧ c ((1 : ℝ), v, -t) = 1 ∧
      c ((1 : ℝ), v, 0) = -1 := by
  have ht := h.ht
  have hE := h.hcard
  -- `X` on the `S6` carrier class
  have h6 := h.L6 (-t) 1 one_pos
  rw [if_pos ⟨rfl, rfl⟩] at h6
  obtain ⟨X, hX, hX3, hX1⟩ :=
    ex_ne_zero (c := c) (fun p : Pt => p.2.2 = -t ∧ p.1 = 1) (by rw [h6]; norm_num)
  have hX2 : X.2.1 ≠ 1 + t := by
    intro e
    apply hLA
    rw [← mk_eq hX1 e hX3]
    exact hX
  obtain ⟨v, hv, rfl⟩ : ∃ v : ℝ, v ≠ 1 + t ∧ X = ((1 : ℝ), v, -t) :=
    ⟨X.2.1, hX2, mk_eq hX1 rfl hX3⟩
  set X : Pt := ((1 : ℝ), v, -t) with hXdef
  -- `Y` in the `S1` class `(1, v)`
  have h1v := h.L1 1 v (Or.inl one_pos)
  rw [if_neg (fun e => hv e.2)] at h1v
  obtain ⟨Y, hY, ⟨hY1, hY2⟩, hYne⟩ :=
    ex_other (c := c) (fun p : Pt => p.1 = 1 ∧ p.2.1 = v) hX ⟨rfl, rfl⟩
      (by rw [h1v]; exact Ne.symm (h.hc _ hX))
  have hY3 : Y.2.2 ≠ -t := fun e => hYne (mk_eq hY1 hY2 e)
  -- `Z` on the `S1` carrier class
  have h1 := h.L1 1 (1 + t) (Or.inl one_pos)
  rw [if_pos ⟨rfl, rfl⟩] at h1
  obtain ⟨Z, hZ, hZ1, hZ2⟩ :=
    ex_ne_zero (c := c) (fun p : Pt => p.1 = 1 ∧ p.2.1 = 1 + t) (by rw [h1]; norm_num)
  have hZ3 : Z.2.2 ≠ -t := by
    intro e
    apply hLA
    rw [← mk_eq hZ1 hZ2 e]
    exact hZ
  have hXY : X ≠ Y := Ne.symm hYne
  have hXZ : X ≠ Z := ne2 (by rw [hZ2]; exact hv)
  have hYZ : Y ≠ Z := ne2 (by rw [hY2, hZ2]; exact hv)
  -- `Y` and `Z` share their `mx₆`
  have hYZ3 : Y.2.2 = Z.2.2 := by
    by_contra hne
    have h6Y := h.L6 Y.2.2 1 one_pos
    rw [if_neg (fun e => hY3 e.1)] at h6Y
    obtain ⟨R, hR, ⟨hR3, hR1⟩, hRne⟩ :=
      ex_other (c := c) (fun p : Pt => p.2.2 = Y.2.2 ∧ p.1 = 1) hY ⟨rfl, hY1⟩
        (by rw [h6Y]; exact Ne.symm (h.hc _ hY))
    have h6Z := h.L6 Z.2.2 1 one_pos
    rw [if_neg (fun e => hZ3 e.1)] at h6Z
    obtain ⟨R', hR', ⟨hR'3, hR'1⟩, hR'ne⟩ :=
      ex_other (c := c) (fun p : Pt => p.2.2 = Z.2.2 ∧ p.1 = 1) hZ ⟨rfl, hZ1⟩
        (by rw [h6Z]; exact Ne.symm (h.hc _ hZ))
    exact five_false hE hX hY hZ hR hR' hXY hXZ
      (ne3 (by rw [hR3]; exact Ne.symm hY3)) (ne3 (by rw [hR'3]; exact Ne.symm hZ3))
      hYZ (Ne.symm hRne) (ne3 (by rw [hR'3]; exact hne)) (ne3 (by rw [hR3]; exact fun e => hne e.symm))
      (Ne.symm hR'ne) (ne3 (by rw [hR3, hR'3]; exact hne))
  -- that common value is `0`
  have hu : Z.2.2 = 0 := by
    by_contra hu
    have hxZ : x3 Z = t + Z.2.2 := by simp only [x3, hZ1, hZ2]; ring
    have hZt : x3 Z ≠ t := by rw [hxZ]; intro e; apply hu; linarith
    have h2Z := h.L2 (1 + t) (x3 Z) (by linarith)
    rw [if_neg (fun e => hZt e.2)] at h2Z
    obtain ⟨R, hR, ⟨hR2, hRx⟩, hRne⟩ :=
      ex_other (c := c) (fun p : Pt => p.2.1 = 1 + t ∧ x3 p = x3 Z) hZ ⟨hZ2, rfl⟩
        (by rw [h2Z]; exact Ne.symm (h.hc _ hZ))
    have h2t := h.L2 (1 + t) t (by linarith)
    rw [if_pos ⟨rfl, rfl⟩] at h2t
    have hzero : (∑ p in E.filter (fun p : Pt => p.2.1 = 1 + t ∧ x3 p = t), c p) = 0 := by
      apply sum_zero
      rintro S hS ⟨hS2, hSx⟩
      exact five_false hE hX hY hZ hR hS hXY hXZ (ne2 (by rw [hR2]; exact hv))
        (ne2 (by rw [hS2]; exact hv)) hYZ (ne2 (by rw [hY2, hR2]; exact hv))
        (ne2 (by rw [hY2, hS2]; exact hv)) (Ne.symm hRne)
        (neX (by rw [hSx]; exact hZt)) (neX (by rw [hRx, hSx]; exact hZt))
    rw [hzero] at h2t
    norm_num at h2t
  have hYeq : Y = ((1 : ℝ), v, 0) := mk_eq hY1 hY2 (by rw [hYZ3, hu])
  have hZeq : Z = ((1 : ℝ), 1 + t, 0) := mk_eq hZ1 hZ2 hu
  subst hYeq hZeq
  set Y : Pt := ((1 : ℝ), v, 0) with hYdef
  set Z : Pt := ((1 : ℝ), 1 + t, 0) with hZdef
  -- weight of `X`
  have hcX : c X = 1 := by
    rw [← h6]
    symm
    apply sum_one _ hX ⟨rfl, rfl⟩
    rintro S hS ⟨hS3, hS1⟩
    by_contra hSX
    have hS2v : S.2.1 ≠ v := fun e => hSX (mk_eq hS1 e hS3)
    have hS2t : S.2.1 ≠ 1 + t := by
      intro e
      apply hLA
      rw [← mk_eq hS1 e hS3]
      exact hS
    have h1S := h.L1 1 S.2.1 (Or.inl one_pos)
    rw [if_neg (fun e => hS2t e.2)] at h1S
    rw [sum_excl3 hE hX hY hZ hXY hXZ hYZ (fun p : Pt => p.1 = 1 ∧ p.2.1 = S.2.1)
      (fun e => hS2v e.2.symm) (fun e => hS2v e.2.symm) (fun e => hS2t e.2.symm) hS
      ⟨hS1, rfl⟩] at h1S
    exact h.hc S hS h1S
  -- weight of `Y`
  have hcY : c Y = -1 := by
    have hsum : (∑ p in E.filter (fun p : Pt => p.1 = 1 ∧ p.2.1 = v), c p) = c X + c Y := by
      apply sum_two _ hX hY hXY ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      rintro S hS ⟨hS1, hS2⟩
      by_contra hne
      push_neg at hne
      have hSa : S.2.2 ≠ -t := fun e => hne.1 (mk_eq hS1 hS2 e)
      have hSb : S.2.2 ≠ 0 := fun e => hne.2 (mk_eq hS1 hS2 e)
      have h6S := h.L6 S.2.2 1 one_pos
      rw [if_neg (fun e => hSa e.1)] at h6S
      rw [sum_excl3 hE hX hY hZ hXY hXZ hYZ (fun p : Pt => p.2.2 = S.2.2 ∧ p.1 = 1)
        (fun e => hSa e.1.symm) (fun e => hSb e.1.symm) (fun e => hSb e.1.symm) hS
        ⟨rfl, hS1⟩] at h6S
      exact h.hc S hS h6S
    rw [hsum, hcX] at h1v
    linarith
  -- weight of `Z`
  have hcZ : c Z = 1 := by
    rw [← h1]
    symm
    apply sum_one _ hZ ⟨rfl, rfl⟩
    rintro S hS ⟨hS1, hS2⟩
    by_contra hSZ
    have hSb : S.2.2 ≠ 0 := fun e => hSZ (mk_eq hS1 hS2 e)
    have hSa : S.2.2 ≠ -t := by
      intro e
      apply hLA
      rw [← mk_eq hS1 hS2 e]
      exact hS
    have h6S := h.L6 S.2.2 1 one_pos
    rw [if_neg (fun e => hSa e.1)] at h6S
    rw [sum_excl3 hE hX hY hZ hXY hXZ hYZ (fun p : Pt => p.2.2 = S.2.2 ∧ p.1 = 1)
      (fun e => hSa e.1.symm) (fun e => hSb e.1.symm) (fun e => hSb e.1.symm) hS
      ⟨rfl, hS1⟩] at h6S
    exact h.hc S hS h6S
  -- `v ≤ 0`
  refine ⟨v, ?_, hcZ, hcX, hcY⟩
  by_contra hv0
  push_neg at hv0
  have hxX : x3 X = v - t - 1 := by simp [hXdef]; ring
  have hxY : x3 Y = v - 1 := by simp [hYdef]
  have h2X := h.L2 v (v - t - 1) hv0
  rw [if_neg (fun e => hv e.1)] at h2X
  obtain ⟨R, hR, ⟨hR2, hRx⟩, hRne⟩ :=
    ex_other (c := c) (fun p : Pt => p.2.1 = v ∧ x3 p = v - t - 1) hX ⟨rfl, hxX⟩
      (by rw [h2X, hcX]; norm_num)
  have h2Y := h.L2 v (v - 1) hv0
  rw [if_neg (fun e => hv e.1)] at h2Y
  obtain ⟨R', hR', ⟨hR'2, hR'x⟩, hR'ne⟩ :=
    ex_other (c := c) (fun p : Pt => p.2.1 = v ∧ x3 p = v - 1) hY ⟨rfl, hxY⟩
      (by rw [h2Y, hcY]; norm_num)
  have hneq : v - t - 1 ≠ v - 1 := by intro e; linarith
  have hv' : (1 + t : ℝ) ≠ v := fun e => hv e.symm
  exact five_false hE hX hY hZ hR hR' hXY hXZ (Ne.symm hRne)
    (neX (by rw [hxX, hR'x]; exact hneq)) hYZ (neX (by rw [hxY, hRx]; exact Ne.symm hneq))
    (Ne.symm hR'ne) (ne2 (by rw [hR2]; exact hv')) (ne2 (by rw [hR'2]; exact hv'))
    (neX (by rw [hRx, hR'x]; exact hneq))

/-! ## The classification -/

theorem junction_classification {t : ℝ} (h : Junction t E c) :
    (∃ m : ℝ, m ≤ 0 ∧ c ((1 : ℝ), 1 + t, -t) = 1 ∧ c (m, 1 + t, m - 1 - t) = -1 ∧
        c (m, 1 + t, m - 1) = 1) ∨
      (∃ v : ℝ, v ≤ 0 ∧ c ((1 : ℝ), 1 + t, 0) = 1 ∧ c ((1 : ℝ), v, -t) = 1 ∧
        c ((1 : ℝ), v, 0) = -1) := by
  by_cases hLA : ((1 : ℝ), 1 + t, -t) ∈ E
  · left
    have hx := la_weight h hLA
    obtain ⟨m, hm, hP, hQ⟩ := partA h hLA hx
    exact ⟨m, hm, hx, hP, hQ⟩
  · right
    exact partB h hLA

end MaxCaterpillar.Fiber.WipBranch66
