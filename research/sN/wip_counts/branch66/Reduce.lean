import research.sN.wip_counts.branch66.Finite
import Mathlib.Data.Fintype.Card

/-! # The neuron-level dichotomy at second width six

The six second-hidden-layer neurons carry ray values `m1, m2, m3, m6` (with `m1 + m3 = m2 + m6`) and weights `ω`.
Three residual systems use them: all six neurons (the identity at translation zero), the
neurons in `Sp` (the gates of the positive translation tail) and those in `Sm` (the negative
tail). Each satisfies the class conditions (`Classes`). The tails have at least three gates and
two distinct neurons outside `Sp` resp. `Sm` exist (`Wide6`).

* `zero_vis`: a set of at most three neurons with vanishing visible class sums has vanishing
  weight on every level point with `mx₁ > 0` or `mx₂ > 0`;
* `EL_card_le`: at most four such level points carry nonzero total weight;
* `wide6_dichotomy`: exactly one of `TypeAn` (chart A) and `TypeBn` (chart B) holds.

Consumer: `Net.lean`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipBranch66

open BigOperators

/-- The class conditions of one residual system whose gates are the neurons in `S`. -/
structure Classes (t : ℝ) (m1 m2 m3 m6 ω : Fin 6 → ℝ) (S : Finset (Fin 6)) : Prop where
  c1 : ∀ u v : ℝ, (0 < u ∨ 0 < v) →
    (∑ i in S.filter (fun i => m1 i = u ∧ m2 i = v), ω i) = if u = 1 ∧ v = 1 + t then 1 else 0
  c2 : ∀ u v : ℝ, (0 < u ∨ 0 < v) →
    (∑ i in S.filter (fun i => m2 i = u ∧ m3 i = v), ω i) = if u = 1 + t ∧ v = t then 1 else 0
  c6 : ∀ u v : ℝ, (0 < u ∨ 0 < v) →
    (∑ i in S.filter (fun i => m6 i = u ∧ m1 i = v), ω i) = if u = -t ∧ v = 1 then 1 else 0

/-- Vanishing visible class sums. -/
structure ZeroClasses (m1 m2 m3 m6 ω : Fin 6 → ℝ) (S : Finset (Fin 6)) : Prop where
  c1 : ∀ u v : ℝ, (0 < u ∨ 0 < v) → (∑ i in S.filter (fun i => m1 i = u ∧ m2 i = v), ω i) = 0
  c2 : ∀ u v : ℝ, (0 < u ∨ 0 < v) → (∑ i in S.filter (fun i => m2 i = u ∧ m3 i = v), ω i) = 0
  c6 : ∀ u v : ℝ, (0 < u ∨ 0 < v) → (∑ i in S.filter (fun i => m6 i = u ∧ m1 i = v), ω i) = 0

structure Wide6 (t : ℝ) (m1 m2 m3 m6 ω : Fin 6 → ℝ) (Sp Sm : Finset (Fin 6)) : Prop where
  ht : 0 < t
  rel : ∀ i, m1 i + m3 i = m2 i + m6 i
  hall : Classes t m1 m2 m3 m6 ω Finset.univ
  hp : Classes t m1 m2 m3 m6 ω Sp
  hm : Classes t m1 m2 m3 m6 ω Sm
  cardp : 3 ≤ Sp.card
  cardm : 3 ≤ Sm.card
  heads : ∃ a, a ∉ Sp ∧ ∃ b, b ∉ Sm ∧ a ≠ b

/-- Chart A in neuron form: a carrier at `(1, 1+t, -t)`, and the `S2` pair `P`, `Q`. -/
def TypeAn (t : ℝ) (m1 m2 m3 m6 ω : Fin 6 → ℝ) : Prop :=
  ∃ i₁ i₂ i₃ : Fin 6,
    (m1 i₁ = 1 ∧ m2 i₁ = 1 + t ∧ m6 i₁ = -t ∧ 1 / 6 ≤ ω i₁) ∧
    (m2 i₂ = 1 + t ∧ m3 i₂ = 0 ∧ m1 i₂ ≤ 0 ∧ ω i₂ ≤ -(1 / 6)) ∧
    (m2 i₃ = 1 + t ∧ m3 i₃ = t ∧ m1 i₃ = m1 i₂ ∧ 1 / 6 ≤ ω i₃)

/-- Chart B in neuron form: the `S6` pair `X`, `Y` and a carrier at `(1, 1+t, 0)`. -/
def TypeBn (t : ℝ) (m1 m2 m3 m6 ω : Fin 6 → ℝ) : Prop :=
  ∃ j₁ j₂ j₃ : Fin 6,
    (m6 j₁ = -t ∧ m1 j₁ = 1 ∧ m2 j₁ ≤ 0 ∧ 1 / 6 ≤ ω j₁) ∧
    (m6 j₂ = 0 ∧ m1 j₂ = 1 ∧ m2 j₂ = m2 j₁ ∧ ω j₂ ≤ -(1 / 6)) ∧
    (m1 j₃ = 1 ∧ m2 j₃ = 1 + t ∧ m6 j₃ = 0 ∧ 1 / 6 ≤ ω j₃)

variable {t : ℝ} {m1 m2 m3 m6 ω : Fin 6 → ℝ} {Sp Sm : Finset (Fin 6)}

def lev (m1 m2 m6 : Fin 6 → ℝ) (i : Fin 6) : Pt := (m1 i, m2 i, m6 i)

theorem lev_eq_iff (i : Fin 6) (p : Pt) :
    lev m1 m2 m6 i = p ↔ m1 i = p.1 ∧ m2 i = p.2.1 ∧ m6 i = p.2.2 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact Prod.ext h1 (Prod.ext h2 h3)

/-- Sum of the weights of the neurons of `S` at one level point. -/
noncomputable def cls (m1 m2 m6 ω : Fin 6 → ℝ) (S : Finset (Fin 6)) (p : Pt) : ℝ :=
  ∑ i in S.filter (fun i => lev m1 m2 m6 i = p), ω i

theorem sum_split (S : Finset (Fin 6)) (Q : Fin 6 → Prop) [DecidablePred Q] (f : Fin 6 → ℝ) :
    (∑ i in Finset.univ.filter Q, f i) =
      (∑ i in S.filter Q, f i) + ∑ i in Sᶜ.filter Q, f i := by
  have h : Finset.univ.filter Q = S.filter Q ∪ Sᶜ.filter Q := by
    rw [← Finset.filter_union, Finset.union_compl]
  rw [h, Finset.sum_union (Finset.disjoint_filter_filter disjoint_compl_right)]

theorem zero_compl {S : Finset (Fin 6)} (hall : Classes t m1 m2 m3 m6 ω Finset.univ)
    (hS : Classes t m1 m2 m3 m6 ω S) : ZeroClasses m1 m2 m3 m6 ω Sᶜ where
  c1 u v huv := by
    have h := sum_split S (fun i => m1 i = u ∧ m2 i = v) ω
    rw [hall.c1 u v huv, hS.c1 u v huv] at h
    linarith
  c2 u v huv := by
    have h := sum_split S (fun i => m2 i = u ∧ m3 i = v) ω
    rw [hall.c2 u v huv, hS.c2 u v huv] at h
    linarith
  c6 u v huv := by
    have h := sum_split S (fun i => m6 i = u ∧ m1 i = v) ω
    rw [hall.c6 u v huv, hS.c6 u v huv] at h
    linarith

theorem card_compl_le {S : Finset (Fin 6)} (h : 3 ≤ S.card) : Sᶜ.card ≤ 3 := by
  have hc := Finset.card_add_card_compl S
  rw [Fintype.card_fin] at hc
  linarith

/-! ## Lemma Z: at most three self-cancelling neurons are invisible at `mx₁ > 0` or `mx₂ > 0` -/

theorem zero_vis (rel : ∀ i, m1 i + m3 i = m2 i + m6 i) {A : Finset (Fin 6)} (hA : A.card ≤ 3)
    (hz : ZeroClasses m1 m2 m3 m6 ω A) (p : Pt) (hp : 0 < p.1 ∨ 0 < p.2.1) :
    cls m1 m2 m6 ω A p = 0 := by
  by_contra hs
  obtain ⟨j₀, hj₀, hω₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [Finset.mem_filter, lev_eq_iff] at hj₀
  obtain ⟨hj₀A, h01, h02, h06⟩ := hj₀
  -- a partner in the `S1` class of `p`, with a different `mx₆`
  have hsplit1 := Finset.sum_filter_add_sum_filter_not
    (A.filter (fun i => m1 i = p.1 ∧ m2 i = p.2.1)) (fun i => m6 i = p.2.2) ω
  have hfil1 : (A.filter (fun i => m1 i = p.1 ∧ m2 i = p.2.1)).filter (fun i => m6 i = p.2.2) =
      A.filter (fun i => lev m1 m2 m6 i = p) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro i _
    rw [lev_eq_iff]
    tauto
  rw [hfil1, hz.c1 p.1 p.2.1 hp] at hsplit1
  have hrest1 : (∑ i in (A.filter (fun i => m1 i = p.1 ∧ m2 i = p.2.1)).filter
      (fun i => ¬ m6 i = p.2.2), ω i) ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hsplit1
    exact hs hsplit1
  obtain ⟨j₁, hj₁, hω₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrest1
  simp only [Finset.mem_filter] at hj₁
  obtain ⟨⟨hj₁A, h11, h12⟩, h16⟩ := hj₁
  have n01 : j₀ ≠ j₁ := by intro e; subst e; exact h16 h06
  rcases hp with hp1 | hp2
  · -- a partner in the `S6` class of `p`, with a different `mx₂`
    have hsplit6 := Finset.sum_filter_add_sum_filter_not
      (A.filter (fun i => m6 i = p.2.2 ∧ m1 i = p.1)) (fun i => m2 i = p.2.1) ω
    have hfil6 : (A.filter (fun i => m6 i = p.2.2 ∧ m1 i = p.1)).filter
        (fun i => m2 i = p.2.1) = A.filter (fun i => lev m1 m2 m6 i = p) := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro i _
      rw [lev_eq_iff]
      tauto
    rw [hfil6, hz.c6 p.2.2 p.1 (Or.inr hp1)] at hsplit6
    have hrest6 : (∑ i in (A.filter (fun i => m6 i = p.2.2 ∧ m1 i = p.1)).filter
        (fun i => ¬ m2 i = p.2.1), ω i) ≠ 0 := by
      intro h0
      rw [h0, add_zero] at hsplit6
      exact hs hsplit6
    obtain ⟨j₂, hj₂, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrest6
    simp only [Finset.mem_filter] at hj₂
    obtain ⟨⟨hj₂A, h26, h21⟩, h22⟩ := hj₂
    have n02 : j₀ ≠ j₂ := by intro e; subst e; exact h22 h02
    have n12 : j₁ ≠ j₂ := by intro e; subst e; exact h16 h26
    have hsub : ({j₀, j₁, j₂} : Finset (Fin 6)) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc3 : ({j₀, j₁, j₂} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_not_mem (by simp [n01, n02]),
        Finset.card_insert_of_not_mem (by simp [n12]), Finset.card_singleton]
    have hAeq : ({j₀, j₁, j₂} : Finset (Fin 6)) = A :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hc3]; exact hA)
    have hc := hz.c6 (m6 j₁) p.1 (Or.inr hp1)
    have hf : A.filter (fun i => m6 i = m6 j₁ ∧ m1 i = p.1) = {j₁} := by
      rw [← hAeq]
      ext k
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hk | hk | hk, hk6, _⟩
        · subst hk; exact absurd (h06.symm.trans hk6).symm h16
        · exact hk
        · subst hk; exact absurd (h26.symm.trans hk6).symm h16
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), rfl, h11⟩
    rw [hf, Finset.sum_singleton] at hc
    exact hω₁ hc
  · -- a partner in the `S2` class of `p`, with a different `mx₁`
    have hsplit2 := Finset.sum_filter_add_sum_filter_not
      (A.filter (fun i => m2 i = p.2.1 ∧ m3 i = x3 p)) (fun i => m1 i = p.1) ω
    have hfil2 : (A.filter (fun i => m2 i = p.2.1 ∧ m3 i = x3 p)).filter
        (fun i => m1 i = p.1) = A.filter (fun i => lev m1 m2 m6 i = p) := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro i _
      rw [lev_eq_iff]
      have hr := rel i
      simp only [x3]
      constructor
      · rintro ⟨⟨h2, h3⟩, h1⟩
        exact ⟨h1, h2, by linarith⟩
      · rintro ⟨h1, h2, h6⟩
        exact ⟨⟨h2, by linarith⟩, h1⟩
    rw [hfil2, hz.c2 p.2.1 (x3 p) (Or.inl hp2)] at hsplit2
    have hrest2 : (∑ i in (A.filter (fun i => m2 i = p.2.1 ∧ m3 i = x3 p)).filter
        (fun i => ¬ m1 i = p.1), ω i) ≠ 0 := by
      intro h0
      rw [h0, add_zero] at hsplit2
      exact hs hsplit2
    obtain ⟨j₂, hj₂, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrest2
    simp only [Finset.mem_filter] at hj₂
    obtain ⟨⟨hj₂A, h22, h23⟩, h21⟩ := hj₂
    have n02 : j₀ ≠ j₂ := by intro e; subst e; exact h21 h01
    have n12 : j₁ ≠ j₂ := by intro e; subst e; exact h21 h11
    have hsub : ({j₀, j₁, j₂} : Finset (Fin 6)) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc3 : ({j₀, j₁, j₂} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_not_mem (by simp [n01, n02]),
        Finset.card_insert_of_not_mem (by simp [n12]), Finset.card_singleton]
    have hAeq : ({j₀, j₁, j₂} : Finset (Fin 6)) = A :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hc3]; exact hA)
    have hm3₀ : m3 j₀ = x3 p := by have := rel j₀; simp only [x3]; linarith
    have hm3₁ : m3 j₁ ≠ x3 p := by
      have := rel j₁
      simp only [x3]
      intro e
      apply h16
      linarith
    have hc := hz.c2 p.2.1 (m3 j₁) (Or.inl hp2)
    have hf : A.filter (fun i => m2 i = p.2.1 ∧ m3 i = m3 j₁) = {j₁} := by
      rw [← hAeq]
      ext k
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hk | hk | hk, _, hk3⟩
        · subst hk; exact absurd (hm3₀.symm.trans hk3).symm hm3₁
        · exact hk
        · subst hk; exact absurd (h23.symm.trans hk3).symm hm3₁
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), h12, rfl⟩
    rw [hf, Finset.sum_singleton] at hc
    exact hω₁ hc

/-! ## At most four essential level points -/

/-- The level points with `mx₁ > 0` or `mx₂ > 0` and nonzero total weight. -/
noncomputable def EL (m1 m2 m6 ω : Fin 6 → ℝ) : Finset Pt :=
  (Finset.univ.filter (fun i => (0 < m1 i ∨ 0 < m2 i) ∧
    cls m1 m2 m6 ω Finset.univ (lev m1 m2 m6 i) ≠ 0)).image (lev m1 m2 m6)

theorem mem_EL (p : Pt) :
    p ∈ EL m1 m2 m6 ω ↔ (0 < p.1 ∨ 0 < p.2.1) ∧ cls m1 m2 m6 ω Finset.univ p ≠ 0 := by
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hi).2
  · rintro ⟨hv, hc⟩
    obtain ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hip : lev m1 m2 m6 i = p := (Finset.mem_filter.mp hi).2
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hip⟩
    · rw [← hip] at hv
      exact hv
    · rw [hip]
      exact hc

theorem cls_univ_eq (rel : ∀ i, m1 i + m3 i = m2 i + m6 i) {S : Finset (Fin 6)}
    (hall : Classes t m1 m2 m3 m6 ω Finset.univ) (hS : Classes t m1 m2 m3 m6 ω S)
    (hcard : 3 ≤ S.card) (p : Pt) (hp : 0 < p.1 ∨ 0 < p.2.1) :
    cls m1 m2 m6 ω Finset.univ p = cls m1 m2 m6 ω S p := by
  have h := sum_split S (fun i => lev m1 m2 m6 i = p) ω
  have hz := zero_vis rel (card_compl_le hcard) (zero_compl hall hS) p hp
  unfold cls at hz ⊢
  rw [hz, add_zero] at h
  exact h

theorem EL_sub_image (h : Wide6 t m1 m2 m3 m6 ω Sp Sm) {S : Finset (Fin 6)}
    (hS : ∀ p, (0 < p.1 ∨ 0 < p.2.1) → cls m1 m2 m6 ω Finset.univ p = cls m1 m2 m6 ω S p) :
    EL m1 m2 m6 ω ⊆ S.image (lev m1 m2 m6) := by
  intro p hp
  obtain ⟨hv, hc⟩ := (mem_EL p).mp hp
  rw [hS p hv] at hc
  obtain ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  exact Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩

theorem EL_card_le (h : Wide6 t m1 m2 m3 m6 ω Sp Sm) : (EL m1 m2 m6 ω).card ≤ 4 := by
  have hP := fun p hp => cls_univ_eq h.rel h.hall h.hp h.cardp p hp
  have hM := fun p hp => cls_univ_eq h.rel h.hall h.hm h.cardm p hp
  have hcp := (Finset.card_le_of_subset (EL_sub_image h hP)).trans Finset.card_image_le
  have hcm := (Finset.card_le_of_subset (EL_sub_image h hM)).trans Finset.card_image_le
  by_contra h5
  push_neg at h5
  obtain ⟨a, ha, b, hb, hab⟩ := h.heads
  have hpc : Spᶜ.card ≤ 1 := by
    have hc := Finset.card_add_card_compl Sp
    rw [Fintype.card_fin] at hc
    linarith
  have hmc : Smᶜ.card ≤ 1 := by
    have hc := Finset.card_add_card_compl Sm
    rw [Fintype.card_fin] at hc
    linarith
  have hSpa : ∀ x, x ∉ Sp → x = a := fun x hx =>
    Finset.card_le_one.mp hpc x (Finset.mem_compl.mpr hx) a (Finset.mem_compl.mpr ha)
  have hSmb : ∀ x, x ∉ Sm → x = b := fun x hx =>
    Finset.card_le_one.mp hmc x (Finset.mem_compl.mpr hx) b (Finset.mem_compl.mpr hb)
  have hunion : Sp ∪ Sm = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    rw [Finset.mem_union]
    by_contra hx
    push_neg at hx
    exact hab ((hSpa x hx.1).symm.trans (hSmb x hx.2))
  have hI : ∀ p, (0 < p.1 ∨ 0 < p.2.1) →
      cls m1 m2 m6 ω Finset.univ p = cls m1 m2 m6 ω (Sp ∩ Sm) p := by
    intro p hp
    have hu := Finset.sum_union_inter (s₁ := Sp.filter (fun i => lev m1 m2 m6 i = p))
      (s₂ := Sm.filter (fun i => lev m1 m2 m6 i = p)) (f := ω)
    rw [← Finset.filter_union, hunion, ← Finset.filter_inter_distrib] at hu
    have e1 := hP p hp
    have e2 := hM p hp
    unfold cls at e1 e2 ⊢
    linarith
  have hci := (Finset.card_le_of_subset (EL_sub_image h hI)).trans Finset.card_image_le
  have hsub2 : ({a, b} : Finset (Fin 6)) ⊆ (Sp ∩ Sm)ᶜ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_compl, Finset.mem_inter]
    rcases hx with rfl | rfl
    · exact fun h' => ha h'.1
    · exact fun h' => hb h'.2
  have hab2 : ({a, b} : Finset (Fin 6)).card = 2 := by
    rw [Finset.card_insert_of_not_mem (by simp [hab]), Finset.card_singleton]
  have hle4 : (Sp ∩ Sm).card ≤ 4 := by
    have hc := Finset.card_add_card_compl (Sp ∩ Sm)
    rw [Fintype.card_fin] at hc
    have h2 := Finset.card_le_of_subset hsub2
    rw [hab2] at h2
    linarith
  linarith

/-! ## Class conditions on the essential level points -/

theorem sum_EL (Q : Pt → Prop) [DecidablePred Q] (hQ : ∀ p, Q p → 0 < p.1 ∨ 0 < p.2.1) :
    (∑ i in Finset.univ.filter (fun i => Q (lev m1 m2 m6 i)), ω i) =
      ∑ p in (EL m1 m2 m6 ω).filter Q, cls m1 m2 m6 ω Finset.univ p := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun i => Q (lev m1 m2 m6 i)))
    (t := (Finset.univ.filter (fun i => Q (lev m1 m2 m6 i))).image (lev m1 m2 m6))
    (g := lev m1 m2 m6) (fun x hx => Finset.mem_image_of_mem _ hx)]
  have hinner : ∀ p ∈ (Finset.univ.filter (fun i => Q (lev m1 m2 m6 i))).image (lev m1 m2 m6),
      (∑ i in (Finset.univ.filter (fun i => Q (lev m1 m2 m6 i))).filter
        (fun i => lev m1 m2 m6 i = p), ω i) = cls m1 m2 m6 ω Finset.univ p := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    have hQj := (Finset.mem_filter.mp hj).2
    unfold cls
    rw [Finset.filter_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    apply Finset.filter_congr
    intro i _
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ hQj, h⟩
  rw [Finset.sum_congr rfl hinner]
  symm
  apply Finset.sum_subset
  · intro p hp
    obtain ⟨hpE, hQp⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hc⟩ := (mem_EL p).mp hpE
    obtain ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hip : lev m1 m2 m6 i = p := (Finset.mem_filter.mp hi).2
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hip ▸ hQp⟩, hip⟩
  · intro p hp hpn
    by_contra hne
    apply hpn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have hQi := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨(mem_EL _).mpr ⟨hQ _ hQi, hne⟩, hQi⟩

theorem junction_of_wide6 (h : Wide6 t m1 m2 m3 m6 ω Sp Sm) :
    Junction t (EL m1 m2 m6 ω) (cls m1 m2 m6 ω Finset.univ) where
  ht := h.ht
  hc := fun p hp => ((mem_EL p).mp hp).2
  hcard := EL_card_le h
  L1 u v huv := by
    rw [← sum_EL (fun p : Pt => p.1 = u ∧ p.2.1 = v)
      (fun p hp => by rw [hp.1, hp.2]; exact huv)]
    exact h.hall.c1 u v huv
  L2 u v hu := by
    rw [← sum_EL (fun p : Pt => p.2.1 = u ∧ x3 p = v) (fun p hp => Or.inr (hp.1 ▸ hu))]
    have hf : Finset.univ.filter (fun i => (lev m1 m2 m6 i).2.1 = u ∧ x3 (lev m1 m2 m6 i) = v) =
        Finset.univ.filter (fun i => m2 i = u ∧ m3 i = v) := by
      apply Finset.filter_congr
      intro i _
      have hr := h.rel i
      simp only [lev, x3]
      constructor
      · rintro ⟨h2, h3⟩; exact ⟨h2, by linarith⟩
      · rintro ⟨h2, h3⟩; exact ⟨h2, by linarith⟩
    rw [hf]
    exact h.hall.c2 u v (Or.inl hu)
  L6 u v hv := by
    rw [← sum_EL (fun p : Pt => p.2.2 = u ∧ p.1 = v) (fun p hp => Or.inl (hp.2 ▸ hv))]
    exact h.hall.c6 u v (Or.inr hv)

/-! ## Pigeonhole -/

theorem pig_pos (p : Pt) (h1 : cls m1 m2 m6 ω Finset.univ p = 1) :
    ∃ i, lev m1 m2 m6 i = p ∧ 1 / 6 ≤ ω i := by
  by_contra hne
  push_neg at hne
  unfold cls at h1
  have hnon : (Finset.univ.filter (fun i => lev m1 m2 m6 i = p)).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    rw [he, Finset.sum_empty] at h1
    norm_num at h1
  have hlt := Finset.sum_lt_sum_of_nonempty hnon (g := fun _ => (1 : ℝ) / 6)
    (fun i hi => hne i (Finset.mem_filter.mp hi).2)
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have hc : ((Finset.univ.filter (fun i => lev m1 m2 m6 i = p)).card : ℝ) ≤ 6 := by
    have := Finset.card_le_univ (Finset.univ.filter (fun i => lev m1 m2 m6 i = p))
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  linarith

theorem pig_neg (p : Pt) (h1 : cls m1 m2 m6 ω Finset.univ p = -1) :
    ∃ i, lev m1 m2 m6 i = p ∧ ω i ≤ -(1 / 6) := by
  by_contra hne
  push_neg at hne
  unfold cls at h1
  have hnon : (Finset.univ.filter (fun i => lev m1 m2 m6 i = p)).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    rw [he, Finset.sum_empty] at h1
    norm_num at h1
  have hlt := Finset.sum_lt_sum_of_nonempty hnon (f := fun _ => -((1 : ℝ) / 6))
    (fun i hi => hne i (Finset.mem_filter.mp hi).2)
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have hc : ((Finset.univ.filter (fun i => lev m1 m2 m6 i = p)).card : ℝ) ≤ 6 := by
    have := Finset.card_le_univ (Finset.univ.filter (fun i => lev m1 m2 m6 i = p))
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  linarith

/-! ## The dichotomy -/

theorem typeA_or_typeB (h : Wide6 t m1 m2 m3 m6 ω Sp Sm) :
    TypeAn t m1 m2 m3 m6 ω ∨ TypeBn t m1 m2 m3 m6 ω := by
  rcases junction_classification (junction_of_wide6 h) with
    ⟨m, hm, hLA, hP, hQ⟩ | ⟨v, hv, hLB, hX, hY⟩
  · left
    obtain ⟨i₁, hi₁, hω₁⟩ := pig_pos _ hLA
    obtain ⟨i₂, hi₂, hω₂⟩ := pig_neg _ hP
    obtain ⟨i₃, hi₃, hω₃⟩ := pig_pos _ hQ
    rw [lev_eq_iff] at hi₁ hi₂ hi₃
    obtain ⟨a1, a2, a6⟩ := hi₁
    obtain ⟨b1, b2, b6⟩ := hi₂
    obtain ⟨c1, c2, c6⟩ := hi₃
    have r2 := h.rel i₂
    have r3 := h.rel i₃
    refine ⟨i₁, i₂, i₃, ⟨a1, a2, a6, hω₁⟩, ⟨b2, ?_, ?_, hω₂⟩, ⟨c2, ?_, ?_, hω₃⟩⟩
    · simp only at b1 b2 b6
      linarith
    · simp only at b1
      linarith
    · simp only at c1 c2 c6
      linarith
    · simp only at b1 c1
      rw [b1, c1]
  · right
    obtain ⟨j₁, hj₁, hω₁⟩ := pig_pos _ hX
    obtain ⟨j₂, hj₂, hω₂⟩ := pig_neg _ hY
    obtain ⟨j₃, hj₃, hω₃⟩ := pig_pos _ hLB
    rw [lev_eq_iff] at hj₁ hj₂ hj₃
    obtain ⟨d1, d2, d6⟩ := hj₁
    obtain ⟨e1, e2, e6⟩ := hj₂
    obtain ⟨f1, f2, f6⟩ := hj₃
    refine ⟨j₁, j₂, j₃, ⟨d6, d1, ?_, hω₁⟩, ⟨e6, e1, ?_, hω₂⟩, ⟨f1, f2, f6, hω₃⟩⟩
    · simp only at d2
      rw [d2]
      exact hv
    · simp only at d2 e2
      rw [d2, e2]

/-- A neuron class whose members all have weights of one strict sign and whose sum vanishes
is empty. -/
theorem not_mem_of_sign {S : Finset (Fin 6)} (Q : Fin 6 → Prop) [DecidablePred Q]
    (hz : (∑ i in S.filter Q, ω i) = 0)
    (hsign : (∀ k ∈ S.filter Q, 0 < ω k) ∨ (∀ k ∈ S.filter Q, ω k < 0)) :
    ∀ k, Q k → k ∉ S := by
  intro k hQ hk
  have hne : (S.filter Q).Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, hQ⟩⟩
  rcases hsign with hp | hn
  · have := Finset.sum_pos hp hne
    linarith
  · have := Finset.sum_neg hn hne
    linarith

theorem not_typeA_and_typeB (h : Wide6 t m1 m2 m3 m6 ω Sp Sm) :
    ¬ (TypeAn t m1 m2 m3 m6 ω ∧ TypeBn t m1 m2 m3 m6 ω) := by
  rintro ⟨⟨i₁, i₂, i₃, ⟨a1, a2, a6, aw⟩, ⟨b2, b3, b1, bw⟩, ⟨c2, c3, c1, cw⟩⟩,
    ⟨j₁, j₂, j₃, ⟨d6, d1, d2, dw⟩, ⟨e6, e1, e2, ew⟩, ⟨f1, f2, f6, fw⟩⟩⟩
  have ht := h.ht
  have ra := h.rel i₁
  have rb := h.rel i₂
  have rc := h.rel i₃
  have rd := h.rel j₁
  have re := h.rel j₂
  have rf := h.rel j₃
  -- the six neurons are distinct, hence all neurons
  have n12 : i₁ ≠ i₂ := by intro e; subst e; linarith
  have n13 : i₁ ≠ i₃ := by intro e; subst e; linarith
  have n14 : i₁ ≠ j₁ := by intro e; subst e; linarith
  have n15 : i₁ ≠ j₂ := by intro e; subst e; linarith
  have n16 : i₁ ≠ j₃ := by intro e; subst e; linarith
  have n23 : i₂ ≠ i₃ := by intro e; subst e; linarith
  have n24 : i₂ ≠ j₁ := by intro e; subst e; linarith
  have n25 : i₂ ≠ j₂ := by intro e; subst e; linarith
  have n26 : i₂ ≠ j₃ := by intro e; subst e; linarith
  have n34 : i₃ ≠ j₁ := by intro e; subst e; linarith
  have n35 : i₃ ≠ j₂ := by intro e; subst e; linarith
  have n36 : i₃ ≠ j₃ := by intro e; subst e; linarith
  have n45 : j₁ ≠ j₂ := by intro e; subst e; linarith
  have n46 : j₁ ≠ j₃ := by intro e; subst e; linarith
  have n56 : j₂ ≠ j₃ := by intro e; subst e; linarith
  have hall : ∀ k : Fin 6, k = i₁ ∨ k = i₂ ∨ k = i₃ ∨ k = j₁ ∨ k = j₂ ∨ k = j₃ := by
    have hcard : ({i₁, i₂, i₃, j₁, j₂, j₃} : Finset (Fin 6)).card = 6 := by
      rw [Finset.card_insert_of_not_mem (by simp [n12, n13, n14, n15, n16]),
        Finset.card_insert_of_not_mem (by simp [n23, n24, n25, n26]),
        Finset.card_insert_of_not_mem (by simp [n34, n35, n36]),
        Finset.card_insert_of_not_mem (by simp [n45, n46]),
        Finset.card_insert_of_not_mem (by simp [n56]), Finset.card_singleton]
    have huniv := Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
    intro k
    have hk : k ∈ ({i₁, i₂, i₃, j₁, j₂, j₃} : Finset (Fin 6)) := by
      rw [huniv]
      exact Finset.mem_univ k
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hk
  have hz := zero_compl h.hall h.hp
  obtain ⟨a, ha, _⟩ := h.heads
  have haS : a ∈ Spᶜ := Finset.mem_compl.mpr ha
  -- `i₁` and `j₃` are outside `Spᶜ`
  have h13 := not_mem_of_sign (fun i => m1 i = 1 ∧ m2 i = 1 + t)
    (hz.c1 1 (1 + t) (Or.inl one_pos)) (Or.inl (by
      intro k hk
      rw [Finset.mem_filter] at hk
      obtain ⟨_, hk1, hk2⟩ := hk
      rcases hall k with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith))
  have hi₁ : i₁ ∉ Spᶜ := h13 i₁ ⟨a1, a2⟩
  have hj₃ : j₃ ∉ Spᶜ := h13 j₃ ⟨f1, f2⟩
  -- `j₁` is outside
  have hj₁ : j₁ ∉ Spᶜ := not_mem_of_sign (fun i => m6 i = -t ∧ m1 i = 1)
    (hz.c6 (-t) 1 (Or.inr one_pos)) (Or.inl (by
      intro k hk
      rw [Finset.mem_filter] at hk
      obtain ⟨hkS, hk6, hk1⟩ := hk
      rcases hall k with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | linarith | exact absurd hkS ‹_›)) j₁ ⟨d6, d1⟩
  -- `j₂` is outside
  have hj₂ : j₂ ∉ Spᶜ := not_mem_of_sign (fun i => m6 i = 0 ∧ m1 i = 1)
    (hz.c6 0 1 (Or.inr one_pos)) (Or.inr (by
      intro k hk
      rw [Finset.mem_filter] at hk
      obtain ⟨hkS, hk6, hk1⟩ := hk
      rcases hall k with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | linarith | exact absurd hkS ‹_›)) j₂ ⟨e6, e1⟩
  -- `i₂` is outside
  have hi₂ : i₂ ∉ Spᶜ := not_mem_of_sign (fun i => m2 i = 1 + t ∧ m3 i = 0)
    (hz.c2 (1 + t) 0 (Or.inl (by linarith))) (Or.inr (by
      intro k hk
      rw [Finset.mem_filter] at hk
      obtain ⟨hkS, hk2, hk3⟩ := hk
      rcases hall k with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | linarith | exact absurd hkS ‹_›)) i₂ ⟨b2, b3⟩
  -- `i₃` is outside
  have hi₃ : i₃ ∉ Spᶜ := not_mem_of_sign (fun i => m2 i = 1 + t ∧ m3 i = t)
    (hz.c2 (1 + t) t (Or.inl (by linarith))) (Or.inl (by
      intro k hk
      rw [Finset.mem_filter] at hk
      obtain ⟨hkS, hk2, hk3⟩ := hk
      rcases hall k with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | linarith | exact absurd hkS ‹_›)) i₃ ⟨c2, c3⟩
  rcases hall a with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hi₁ haS
  · exact hi₂ haS
  · exact hi₃ haS
  · exact hj₁ haS
  · exact hj₂ haS
  · exact hj₃ haS

theorem wide6_dichotomy (h : Wide6 t m1 m2 m3 m6 ω Sp Sm) :
    (TypeAn t m1 m2 m3 m6 ω ∨ TypeBn t m1 m2 m3 m6 ω) ∧
      ¬ (TypeAn t m1 m2 m3 m6 ω ∧ TypeBn t m1 m2 m3 m6 ω) :=
  ⟨typeA_or_typeB h, not_typeA_and_typeB h⟩

end MaxCaterpillar.Fiber.WipBranch66
