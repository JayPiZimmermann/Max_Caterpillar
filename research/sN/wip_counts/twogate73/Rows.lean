import research.sN.wip_counts.twogate73.Frame

/-! # twogate73 / Rows: the zero-sum rows of the main case

Frame `{p,q}, {r,s}`. A zero-sum row is *frame-proportional* (`FM`) or a *transversal row*.
A transversal row `a` crosses the cross wall `x_a' = x_b' ≥ x_c, x_d` (`CrossTuple`) iff
`a_c a_d < 0`; the crossing is *free* if no zero-sum row is supported on `{a', b'}`
(`FreeCross`). `MainRows`: every transversal row has a free crossing, and of two
non-proportional transversal rows one has a free crossing at which the other does not vanish
(`HasSepCross`).

* `crease_sum_*` : evaluation of the crease identity `crease_on_wall` at a free crossing.
* `T_part_linear` : under `MainRows`, if `Gp k` vanishes on the free cross walls, the
  transversal rows contribute a linear function to `Gp k`.
* `frameForm_of_main` : with at most four zero-sum rows, two of them frame-proportional and
  distinct, `Gp k` is in frame form.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (pick_pos pick_zero pick_neg wpt)

variable {h₁ h₂ : ℕ}

/-- `c, a'` is the pair `p, q` (in some order) and `d, b'` the pair `r, s`: the cross wall
`x_a' = x_b' ≥ x_c, x_d`. -/
def CrossTuple (p q r s c d a' b' : Fin 4) : Prop :=
  ((c = p ∧ a' = q) ∨ (c = q ∧ a' = p)) ∧ ((d = r ∧ b' = s) ∨ (d = s ∧ b' = r))

/-- The row `a` crosses the free cross wall `x_a' = x_b' ≥ x_c, x_d`. -/
def FreeCross (nt : ZNet 4 h₁ h₂) (a : Point 4) (c d a' b' : Fin 4) : Prop :=
  FreePair nt a' b' c d ∧ a c * a d < 0

def HasFreeCross (nt : ZNet 4 h₁ h₂) (p q r s : Fin 4) (a : Point 4) : Prop :=
  ∃ c d a' b' : Fin 4, CrossTuple p q r s c d a' b' ∧ FreeCross nt a c d a' b'

/-- `a` has a free crossing at which `a2` does not vanish. -/
def HasSepCross (nt : ZNet 4 h₁ h₂) (p q r s : Fin 4) (a a2 : Point 4) : Prop :=
  ∃ c d a' b' : Fin 4, CrossTuple p q r s c d a' b' ∧ FreeCross nt a c d a' b' ∧
    a c * a2 d ≠ a d * a2 c

/-- **The row hypothesis of the main case.** -/
def MainRows (nt : ZNet 4 h₁ h₂) (p q r s : Fin 4) : Prop :=
  (∀ j, nt.s j = 0 → ¬ FM p q r s (nt.A j) → HasFreeCross nt p q r s (nt.A j)) ∧
  (∀ j j', nt.s j = 0 → nt.s j' = 0 → j ≠ j' → ¬ FM p q r s (nt.A j) →
    ¬ FM p q r s (nt.A j') → (∀ lam : ℝ, nt.A j' ≠ lam • nt.A j) →
    HasSepCross nt p q r s (nt.A j) (nt.A j') ∨ HasSepCross nt p q r s (nt.A j') (nt.A j))

section rows

variable {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
  (hqs : q ≠ s) (hrs : r ≠ s)

lemma pv_other {a : Point 4} {lam : ℝ} {u w i : Fin 4}
    (h : ∀ i, a i = lam * (if i = u then 1 else 0) - lam * (if i = w then 1 else 0))
    (hu : i ≠ u) (hw : i ≠ w) : a i = 0 := by
  rw [h, if_neg hu, if_neg hw]
  ring

lemma FM_cross {c d a' b' : Fin 4} (hct : CrossTuple p q r s c d a' b') {a : Point 4}
    (ha : FM p q r s a) : a c = 0 ∨ a d = 0 := by
  obtain ⟨lam, h | h⟩ := ha
  · right
    rcases hct.2 with ⟨hd, -⟩ | ⟨hd, -⟩ <;> rw [hd]
    · exact pv_other h hpr.symm hqr.symm
    · exact pv_other h hps.symm hqs.symm
  · left
    rcases hct.1 with ⟨hc, -⟩ | ⟨hc, -⟩ <;> rw [hc]
    · exact pv_other h hpr hps
    · exact pv_other h hqr hqs

end rows

lemma cross_ne_zero {a : Point 4} {c d : Fin 4} (h : a c * a d < 0) : a c ≠ 0 := by
  intro h0
  rw [h0, zero_mul] at h
  exact lt_irrefl 0 h

lemma cross_t0_pos {a : Point 4} {c d : Fin 4} (h : a c * a d < 0) : 0 < -(a d / a c) := by
  have hc := cross_ne_zero h
  rw [neg_pos]
  rcases lt_or_gt_of_ne hc with hc' | hc'
  · have : 0 < a d := by nlinarith
    exact div_neg_of_pos_of_neg this hc'
  · have : a d < 0 := by nlinarith
    exact div_neg_of_neg_of_pos this hc'

lemma cross_t0_zero {a : Point 4} {c d : Fin 4} (h : a c * a d < 0) :
    -(-(a d / a c) * a c) - a d = 0 := by
  rw [neg_mul, neg_neg, div_mul_cancel _ (cross_ne_zero h), sub_self]

lemma cross_t0_sep {a a2 : Point 4} {c d : Fin 4} (h : a c * a d < 0)
    (hsep : a c * a2 d ≠ a d * a2 c) : -(-(a d / a c) * a2 c) - a2 d ≠ 0 := by
  have hc := cross_ne_zero h
  intro h0
  apply hsep
  have e : -(-(a d / a c) * a2 c) - a2 d = (a d * a2 c - a c * a2 d) / a c := by
    field_simp
  rw [e, div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · linarith
  · exact absurd h0 hc

/-- The summand of the crease identity at `t0`. -/
noncomputable def creaseTerm (nt : ZNet 4 h₁ h₂) (k : Fin h₂) (c d : Fin 4) (t0 : ℝ)
    (i : Fin h₁) : ℝ :=
  nt.W k i * (if nt.s i = 0 ∧ -(t0 * nt.A i c) - nt.A i d = 0 then |nt.A i c| else 0)

section terms

variable {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
  (hqs : q ≠ s) (hrs : r ≠ s)

lemma creaseTerm_FM (nt : ZNet 4 h₁ h₂) (k : Fin h₂) {c d a' b' : Fin 4}
    (hct : CrossTuple p q r s c d a' b') {t0 : ℝ} (ht0 : 0 < t0) (i : Fin h₁)
    (hi : nt.s i = 0 → FM p q r s (nt.A i)) : creaseTerm nt k c d t0 i = 0 := by
  unfold creaseTerm
  split_ifs with h
  · obtain ⟨hs, h0⟩ := h
    have hc : nt.A i c = 0 := by
      rcases FM_cross hpr hps hqr hqs hct (hi hs) with hc | hd
      · exact hc
      · rw [hd] at h0
        have : t0 * nt.A i c = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left ht0.ne'
    rw [hc, abs_zero, mul_zero]
  · rw [mul_zero]

end terms

lemma creaseTerm_self (nt : ZNet 4 h₁ h₂) (k : Fin h₂) {c d : Fin 4} (j : Fin h₁)
    (hs : nt.s j = 0) (h : nt.A j c * nt.A j d < 0) :
    creaseTerm nt k c d (-(nt.A j d / nt.A j c)) j = nt.W k j * |nt.A j c| := by
  unfold creaseTerm
  rw [if_pos ⟨hs, cross_t0_zero h⟩]

lemma creaseTerm_sep (nt : ZNet 4 h₁ h₂) (k : Fin h₂) {c d : Fin 4} {a : Point 4} (j' : Fin h₁)
    (h : a c * a d < 0) (hsep : a c * nt.A j' d ≠ a d * nt.A j' c) :
    creaseTerm nt k c d (-(a d / a c)) j' = 0 := by
  unfold creaseTerm
  rw [if_neg (fun hh => cross_t0_sep h hsep hh.2), mul_zero]

lemma creaseTerm_par (nt : ZNet 4 h₁ h₂) (k : Fin h₂) {c d : Fin 4} (j j' : Fin h₁)
    (hs : nt.s j' = 0) (h : nt.A j c * nt.A j d < 0) {lam : ℝ} (hpar : nt.A j' = lam • nt.A j) :
    creaseTerm nt k c d (-(nt.A j d / nt.A j c)) j' = nt.W k j' * (|lam| * |nt.A j c|) := by
  unfold creaseTerm
  have e0 : -(-(nt.A j d / nt.A j c) * nt.A j' c) - nt.A j' d = 0 := by
    rw [hpar]
    simp only [Pi.smul_apply, smul_eq_mul]
    have := cross_t0_zero h
    linear_combination lam * this
  rw [if_pos ⟨hs, e0⟩, hpar]
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]

/-! ## The transversal rows contribute a linear function -/

section T

variable {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
  (hqs : q ≠ s) (hrs : r ≠ s)

/-- The crease identity at a free crossing of a row. -/
lemma crease_free (nt : ZNet 4 h₁ h₂) (k : Fin h₂)
    (hvan : ∀ c d a' b', CrossTuple p q r s c d a' b' → FreePair nt a' b' c d →
      ∀ t, 0 < t → nt.Gp k (wpt c d t) = 0)
    {c d a' b' : Fin 4} (hct : CrossTuple p q r s c d a' b') {a : Point 4}
    (hfc : FreeCross nt a c d a' b') :
    ∑ i, creaseTerm nt k c d (-(a d / a c)) i = 0 :=
  crease_on_wall nt k c d (cross_t0_pos hfc.2) (hvan c d a' b' hct hfc.1)

/-- One transversal row with a free crossing has weight zero. -/
lemma weight_zero_one (nt : ZNet 4 h₁ h₂) (k : Fin h₂)
    (hvan : ∀ c d a' b', CrossTuple p q r s c d a' b' → FreePair nt a' b' c d →
      ∀ t, 0 < t → nt.Gp k (wpt c d t) = 0)
    (j : Fin h₁) (hs : nt.s j = 0) (hcr : HasFreeCross nt p q r s (nt.A j))
    (hoth : ∀ i, i ≠ j → nt.s i = 0 → FM p q r s (nt.A i)) : nt.W k j = 0 := by
  obtain ⟨c, d, a', b', hct, hfc⟩ := hcr
  have hsum := crease_free nt k hvan hct hfc
  rw [Fintype.sum_eq_single j fun i hi =>
    creaseTerm_FM hpr hps hqr hqs nt k hct (cross_t0_pos hfc.2) i (hoth i hi),
    creaseTerm_self nt k j hs hfc.2] at hsum
  exact (mul_eq_zero.1 hsum).resolve_right (abs_pos.2 (cross_ne_zero hfc.2)).ne'

/-- Two transversal rows, the first with a free crossing at which the second does not
vanish, and the second with a free crossing: both weights vanish. -/
lemma weight_zero_two (nt : ZNet 4 h₁ h₂) (k : Fin h₂)
    (hvan : ∀ c d a' b', CrossTuple p q r s c d a' b' → FreePair nt a' b' c d →
      ∀ t, 0 < t → nt.Gp k (wpt c d t) = 0)
    (j j' : Fin h₁) (hjj : j ≠ j') (hs : nt.s j = 0) (hs' : nt.s j' = 0)
    (hsep : HasSepCross nt p q r s (nt.A j) (nt.A j'))
    (hcr' : HasFreeCross nt p q r s (nt.A j'))
    (hoth : ∀ i, i ≠ j → i ≠ j' → nt.s i = 0 → FM p q r s (nt.A i)) :
    nt.W k j = 0 ∧ nt.W k j' = 0 := by
  obtain ⟨c, d, a', b', hct, hfc, hne⟩ := hsep
  have hsum := crease_free nt k hvan hct hfc
  rw [Fintype.sum_eq_add j j' hjj fun i hi =>
    creaseTerm_FM hpr hps hqr hqs nt k hct (cross_t0_pos hfc.2) i (hoth i hi.1 hi.2),
    creaseTerm_self nt k j hs hfc.2, creaseTerm_sep nt k j' hfc.2 hne, add_zero] at hsum
  have hW : nt.W k j = 0 :=
    (mul_eq_zero.1 hsum).resolve_right (abs_pos.2 (cross_ne_zero hfc.2)).ne'
  refine ⟨hW, ?_⟩
  obtain ⟨c', d', a'', b'', hct', hfc'⟩ := hcr'
  have hsum' := crease_free nt k hvan hct' hfc'
  rw [Fintype.sum_eq_add j j' hjj fun i hi =>
    creaseTerm_FM hpr hps hqr hqs nt k hct' (cross_t0_pos hfc'.2) i (hoth i hi.1 hi.2),
    creaseTerm_self nt k j' hs' hfc'.2] at hsum'
  unfold creaseTerm at hsum'
  rw [hW, zero_mul, zero_add] at hsum'
  exact (mul_eq_zero.1 hsum').resolve_right (abs_pos.2 (cross_ne_zero hfc'.2)).ne'

/-- **The transversal rows contribute a linear function.** -/
theorem T_part_linear (nt : ZNet 4 h₁ h₂) (k : Fin h₂)
    (hvan : ∀ c d a' b', CrossTuple p q r s c d a' b' → FreePair nt a' b' c d →
      ∀ t, 0 < t → nt.Gp k (wpt c d t) = 0)
    (hmain : MainRows nt p q r s)
    (T : Finset (Fin h₁)) (hT : ∀ i, i ∈ T ↔ nt.s i = 0 ∧ ¬ FM p q r s (nt.A i))
    (hcard : T.card ≤ 2) :
    ∃ v : Point 4, ∀ x, ∑ i in T, nt.W k i * relu (lin (nt.A i) x) = lin v x := by
  classical
  rcases Nat.lt_or_ge T.card 1 with h0 | h1
  · have : T = ∅ := Finset.card_eq_zero.1 (Nat.lt_one_iff.1 h0)
    refine ⟨0, fun x => ?_⟩
    rw [this, Finset.sum_empty, lin_zero_left]
  rcases Nat.lt_or_ge T.card 2 with h1' | h2
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (le_antisymm (Nat.lt_succ_iff.1 h1') h1)
    have hjT : j ∈ T := by rw [hj]; exact Finset.mem_singleton_self j
    obtain ⟨hs, hnf⟩ := (hT j).1 hjT
    have hoth : ∀ i, i ≠ j → nt.s i = 0 → FM p q r s (nt.A i) := by
      intro i hi hsi
      by_contra hnfi
      have := (hT i).2 ⟨hsi, hnfi⟩
      rw [hj, Finset.mem_singleton] at this
      exact hi this
    have hW := weight_zero_one hpr hps hqr hqs nt k hvan j hs (hmain.1 j hs hnf) hoth
    refine ⟨0, fun x => ?_⟩
    rw [hj, Finset.sum_singleton, hW, zero_mul, lin_zero_left]
  · obtain ⟨j, j', hjj, hj⟩ := Finset.card_eq_two.1 (le_antisymm hcard h2)
    have hjT : j ∈ T := by rw [hj]; simp
    have hjT' : j' ∈ T := by rw [hj]; simp
    obtain ⟨hs, hnf⟩ := (hT j).1 hjT
    obtain ⟨hs', hnf'⟩ := (hT j').1 hjT'
    have hoth : ∀ i, i ≠ j → i ≠ j' → nt.s i = 0 → FM p q r s (nt.A i) := by
      intro i hi hi' hsi
      by_contra hnfi
      have := (hT i).2 ⟨hsi, hnfi⟩
      rw [hj, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h
      · exact hi h
      · exact hi' h
    have hsum : ∀ x, ∑ i in T, nt.W k i * relu (lin (nt.A i) x) =
        nt.W k j * relu (lin (nt.A j) x) + nt.W k j' * relu (lin (nt.A j') x) := by
      intro x
      rw [hj, Finset.sum_pair hjj]
    by_cases hpar : ∃ lam : ℝ, nt.A j' = lam • nt.A j
    · obtain ⟨lam, hlam⟩ := hpar
      obtain ⟨c, d, a', b', hct, hfc⟩ := hmain.1 j hs hnf
      have hc := crease_free nt k hvan hct hfc
      rw [Fintype.sum_eq_add j j' hjj fun i hi =>
        creaseTerm_FM hpr hps hqr hqs nt k hct (cross_t0_pos hfc.2) i (hoth i hi.1 hi.2),
        creaseTerm_self nt k j hs hfc.2, creaseTerm_par nt k j j' hs' hfc.2 hlam] at hc
      have hW : nt.W k j + |lam| * nt.W k j' = 0 := by
        have hpos := abs_pos.2 (cross_ne_zero hfc.2)
        have e : (nt.W k j + |lam| * nt.W k j') * |nt.A j c| = 0 := by linear_combination hc
        exact (mul_eq_zero.1 e).resolve_right hpos.ne'
      refine ⟨(nt.W k j' * min lam 0) • nt.A j, fun x => ?_⟩
      rw [hsum, hlam, lin_smul_left, relu_mul_eq, lin_smul_left]
      linear_combination relu (lin (nt.A j) x) * hW
    · push_neg at hpar
      have hW : nt.W k j = 0 ∧ nt.W k j' = 0 := by
        rcases hmain.2 j j' hs hs' hjj hnf hnf' hpar with h | h
        · exact weight_zero_two hpr hps hqr hqs nt k hvan j j' hjj hs hs' h
            (hmain.1 j' hs' hnf') hoth
        · have := weight_zero_two hpr hps hqr hqs nt k hvan j' j hjj.symm hs' hs h
            (hmain.1 j hs hnf) fun i hi hi' => hoth i hi' hi
          exact ⟨this.2, this.1⟩
      refine ⟨0, fun x => ?_⟩
      rw [hsum, hW.1, hW.2, lin_zero_left]
      ring

/-- **Frame form in the main case.** -/
theorem frameForm_of_main (nt : ZNet 4 h₁ h₂) (k : Fin h₂)
    (hvan : ∀ c d a' b', CrossTuple p q r s c d a' b' → FreePair nt a' b' c d →
      ∀ t, 0 < t → nt.Gp k (wpt c d t) = 0)
    (hmain : MainRows nt p q r s)
    {j0 k0 : Fin h₁} (hjk : j0 ≠ k0) (hs0 : nt.s j0 = 0) (hs1 : nt.s k0 = 0)
    (hF0 : FM p q r s (nt.A j0)) (hF1 : FM p q r s (nt.A k0))
    (hz : (Finset.univ.filter fun j => nt.s j = 0).card ≤ 4) :
    FrameForm p q r s (nt.Gp k) := by
  classical
  have hT : ∀ i, i ∈ Finset.univ.filter (fun j => nt.s j = 0 ∧ ¬ FM p q r s (nt.A j)) ↔
      nt.s i = 0 ∧ ¬ FM p q r s (nt.A i) := by
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
    (s := Finset.univ.filter fun j => nt.s j = 0) (fun j => FM p q r s (nt.A j))
  have h2 : 2 ≤ ((Finset.univ.filter fun j => nt.s j = 0).filter
      fun j => FM p q r s (nt.A j)).card := by
    have hsub : ({j0, k0} : Finset (Fin h₁)) ⊆ (Finset.univ.filter fun j => nt.s j = 0).filter
        fun j => FM p q r s (nt.A j) := by
      intro i hi
      rw [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hi with rfl | rfl
      · exact ⟨hs0, hF0⟩
      · exact ⟨hs1, hF1⟩
    have := Finset.card_le_of_subset hsub
    rwa [Finset.card_doubleton hjk] at this
  have hcard : (Finset.univ.filter (fun j => nt.s j = 0 ∧ ¬ FM p q r s (nt.A j))).card ≤ 2 := by
    rw [← Finset.filter_filter] at *
    have := hsplit
    linarith
  obtain ⟨vT, hvT⟩ := T_part_linear hpr hps hqr hqs nt k hvan hmain _ hT hcard
  have hFM : FrameForm p q r s (fun x => ∑ j in (Finset.univ.filter fun j => nt.s j = 0).filter
      (fun j => FM p q r s (nt.A j)), nt.W k j * relu (lin (nt.A j) x)) :=
    FrameForm.sum _ _ fun j hj => frameForm_FM_term (Finset.mem_filter.1 hj).2 _
  refine ((FrameForm.of_lin (∑ j, (nt.W k j * pick (nt.s j) 1 0) • nt.A j)).add
    (hFM.add (FrameForm.of_lin vT))).congr fun x => ?_
  show nt.Gp k x = lin _ x + ((∑ j in (Finset.univ.filter fun j => nt.s j = 0).filter
      (fun j => FM p q r s (nt.A j)), nt.W k j * relu (lin (nt.A j) x)) + lin vT x)
  rw [Gp_decomp, ← hvT x, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun j => nt.s j = 0) (fun j => FM p q r s (nt.A j))]
  simp only [Finset.filter_filter, add_assoc]

end T

end MaxCaterpillar.Fiber.WipTwoGate73
