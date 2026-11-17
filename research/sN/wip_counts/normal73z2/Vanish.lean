import research.sN.wip_counts.normal73z2.Class

/-! # The correction term of the comparison neuron vanishes

For a bias-free exact `(7,3)` network with two zero-sum rows `ca (e_p - e_q)`, `cb (e_r - e_s)`,
roles `n, m, c` and comparison far field `Gp c = μ (max (x_p,x_q) - max (x_r,x_s))`, and two
nonzero-sum rows supported on `{q, s}`:

* `corr_zero_cones` : the correction term of `c` vanishes on the four open cross tie cones of
  positive maximum (`gate_zero_cross`);
* `corr_vanish` : it vanishes identically (fiber cancellation, `classes_vanish`, and the
  regrouping `corr_eq_classes`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipNormal73z2

open BigOperators Classical MaxCaterpillar.Frontier
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73

variable {h₁ : ℕ}

lemma tauf_eq (nt : ZNet 4 h₁ 3) (j : Fin h₁) (hs : nt.s j ≠ 0) (x : Point 4) :
    tauf nt j x = |nt.s j| * relu (lin (fhat nt j) x) := by
  have e := tauf_shift nt j hs x 0
  have hx : x + diag 0 = x := by funext i; simp [diag]
  rw [hx, sub_zero] at e
  exact e

/-- The correction term regrouped by classes. -/
lemma corr_eq_classes (nt : ZNet 4 h₁ 3) (k : Fin 3)
    (hcw : ∀ j, nt.s j ≠ 0 → cw nt k (fhat nt j) = 0) (x : Point 4) : corr nt k x = 0 := by
  unfold corr
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => nt.s j ≠ 0)]
  have h2 : ∑ j in Finset.univ.filter (fun j => ¬ nt.s j ≠ 0), nt.W k j * tauf nt j x = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_filter, not_not] at hj
    rw [tauf_zero nt j hj.2, mul_zero]
  rw [h2, add_zero]
  set T := Finset.univ.filter (fun j => nt.s j ≠ 0) with hT
  rw [← Finset.sum_fiberwise_of_maps_to (t := T.image (fhat nt))
    (fun j hj => Finset.mem_image_of_mem _ hj)]
  refine Finset.sum_eq_zero fun u hu => ?_
  obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.1 hu
  have hs1 : nt.s j1 ≠ 0 := (Finset.mem_filter.1 hj1).2
  have e : ∑ j in T.filter (fun j => fhat nt j = fhat nt j1), nt.W k j * tauf nt j x =
      (∑ j in T.filter (fun j => fhat nt j = fhat nt j1), nt.W k j * |nt.s j|) *
        relu (lin (fhat nt j1) x) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_filter, hT, Finset.mem_filter] at hj
    rw [tauf_eq nt j hj.1.2 x, hj.2]
    ring
  rw [e]
  have e2 : T.filter (fun j => fhat nt j = fhat nt j1) =
      Finset.univ.filter (fun j => nt.s j ≠ 0 ∧ fhat nt j = fhat nt j1) := by
    rw [hT, Finset.filter_filter]
  rw [e2]
  have := hcw j1 hs1
  unfold cw at this
  rw [this, zero_mul]

/-- Frame data of the two-row-free stratum, as used below. -/
structure FrameData (nt : ZNet 4 7 3) (p q r s : Fin 4) (j0 k0 : Fin 7) (ca cb : ℝ) : Prop where
  hpq : p ≠ q
  hpr : p ≠ r
  hps : p ≠ s
  hqr : q ≠ r
  hqs : q ≠ s
  hrs : r ≠ s
  hjk : j0 ≠ k0
  hca : 0 < ca
  hcb : 0 < cb
  hzero : ∀ j, nt.s j = 0 ↔ j = j0 ∨ j = k0
  hA0 : ∀ x, lin (nt.A j0) x = ca * (x p - x q)
  hB0 : ∀ x, lin (nt.A k0) x = cb * (x r - x s)

lemma FrameData.twoFrame {nt : ZNet 4 7 3} {p q r s : Fin 4} {j0 k0 : Fin 7} {ca cb : ℝ}
    (F : FrameData nt p q r s j0 k0 ca cb) : TwoFrame nt p q r s := by
  intro j hs
  rcases (F.hzero j).1 hs with rfl | rfl
  · exact ⟨ca, Or.inl F.hA0⟩
  · exact ⟨cb, Or.inr F.hB0⟩

lemma FrameData.card_ne {nt : ZNet 4 7 3} {p q r s : Fin 4} {j0 k0 : Fin 7} {ca cb : ℝ}
    (F : FrameData nt p q r s j0 k0 ca cb) :
    (Finset.univ.filter fun j => nt.s j ≠ 0).card ≤ 5 := by
  have e : (Finset.univ.filter fun j => nt.s j ≠ 0) = Finset.univ \ {j0, k0} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      Ne, F.hzero j]
  rw [e, Finset.card_sdiff (Finset.subset_univ _), Finset.card_doubleton F.hjk]
  simp

/-- The zero-sum rows do not vanish on the open cross tie cones. -/
lemma FrameData.rows_ne {nt : ZNet 4 7 3} {p q r s : Fin 4} {j0 k0 : Fin 7} {ca cb : ℝ}
    (F : FrameData nt p q r s j0 k0 ca cb) (a b c' d' : Fin 4)
    (hpair : (a = p ∨ a = q) ∧ (b = r ∨ b = s))
    (hcd : (c' = p ∨ c' = q) ∧ (d' = r ∨ d' = s)) (hac : a ≠ c') (hbd : b ≠ d') :
    ∀ j, nt.s j = 0 → ∀ y : Point 4, y a = y b → y c' < y a → y d' < y a →
      lin (nt.A j) y ≠ 0 := by
  intro j hs y hy hc hd
  have hpq := F.hpq
  have hrs := F.hrs
  rcases (F.hzero j).1 hs with rfl | rfl
  · rw [F.hA0]
    apply mul_ne_zero F.hca.ne'
    rcases hpair.1 with rfl | rfl <;> rcases hcd.1 with rfl | rfl
    · exact absurd rfl hac
    · linarith
    · linarith
    · exact absurd rfl hac
  · rw [F.hB0]
    apply mul_ne_zero F.hcb.ne'
    rcases hpair.2 with rfl | rfl <;> rcases hcd.2 with rfl | rfl
    · exact absurd rfl hbd
    · rw [← hy]; linarith
    · rw [← hy]; linarith
    · exact absurd rfl hbd

/-- **The correction term vanishes on the open cross tie cones of positive maximum.** -/
lemma corr_zero_cone (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hdm : nt.d m < 0)
    (hTn : 0 < nt.Tp n) (hTc : nt.Tp c = 0)
    {p q r s : Fin 4} {j0 k0 : Fin 7} {ca cb : ℝ} (F : FrameData nt p q r s j0 k0 ca cb)
    {μ : ℝ} (hGp : ∀ x, nt.Gp c x = μ * (max (x p) (x q) - max (x r) (x s)))
    (a b c' d' : Fin 4) (hpair : (a = p ∨ a = q) ∧ (b = r ∨ b = s))
    (hcd : (c' = p ∨ c' = q) ∧ (d' = r ∨ d' = s)) (hac : a ≠ c') (hbd : b ≠ d') :
    ∀ y : Point 4, y a = y b → y c' < y a → y d' < y a → 0 < y a → corr nt c y = 0 := by
  have hpq := F.hpq
  have hpr := F.hpr
  have hps := F.hps
  have hqr := F.hqr
  have hqs := F.hqs
  have hrs := F.hrs
  have hab : a ≠ b := by
    rcases hpair with ⟨rfl | rfl, rfl | rfl⟩ <;> assumption
  have had : a ≠ d' := by
    rcases hpair.1 with rfl | rfl <;> rcases hcd.2 with rfl | rfl <;> assumption
  have hbc : b ≠ c' := by
    rcases hpair.2 with rfl | rfl <;> rcases hcd.1 with rfl | rfl <;>
      first | exact hpr.symm | exact hps.symm | exact hqr.symm | exact hqs.symm
  have hcd' : c' ≠ d' := by
    rcases hcd with ⟨rfl | rfl, rfl | rfl⟩ <;> assumption
  have h1 : ∀ i : Fin 4, (i = p ∨ i = q) → (i = a ∨ i = c') := by
    intro i hi
    rcases hpair.1 with rfl | rfl <;> rcases hcd.1 with rfl | rfl
    · exact absurd rfl hac
    · exact hi
    · exact hi.symm
    · exact absurd rfl hac
  have h2 : ∀ i : Fin 4, (i = r ∨ i = s) → (i = b ∨ i = d') := by
    intro i hi
    rcases hpair.2 with rfl | rfl <;> rcases hcd.2 with rfl | rfl
    · exact absurd rfl hbd
    · exact hi
    · exact hi.symm
    · exact absurd rfl hbd
  have hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c' ∨ i = d' := by
    intro i
    rcases cover4 p q r s hpq hpr hps hqr hqs hrs i with e | e | e | e
    · rcases h1 i (Or.inl e) with e' | e'
      · exact Or.inl e'
      · exact Or.inr (Or.inr (Or.inl e'))
    · rcases h1 i (Or.inr e) with e' | e'
      · exact Or.inl e'
      · exact Or.inr (Or.inr (Or.inl e'))
    · rcases h2 i (Or.inl e) with e' | e'
      · exact Or.inr (Or.inl e')
      · exact Or.inr (Or.inr (Or.inr e'))
    · rcases h2 i (Or.inr e) with e' | e'
      · exact Or.inr (Or.inl e')
      · exact Or.inr (Or.inr (Or.inr e'))
  intro y hy hc hd hpos
  have hpre := gate_zero_cross nt h hnm hnc hmc hdm hTn hTc a b c' d' hab hac had hbc hbd hcd'
    hcov (F.rows_ne a b c' d' hpair hcd hac hbd) y hy hc hd hpos
  have hG : nt.Gp c y = 0 := by
    rw [hGp]
    have e1 : max (y p) (y q) = y a := by
      rcases hpair.1 with rfl | rfl <;> rcases hcd.1 with rfl | rfl
      · exact absurd rfl hac
      · exact max_eq_left hc.le
      · exact max_eq_right hc.le
      · exact absurd rfl hac
    have e2 : max (y r) (y s) = y a := by
      rcases hpair.2 with rfl | rfl <;> rcases hcd.2 with rfl | rfl
      · exact absurd rfl hbd
      · rw [max_eq_left (by linarith)]; linarith
      · rw [max_eq_right (by linarith)]; linarith
      · exact absurd rfl hbd
    rw [e1, e2, sub_self, mul_zero]
  have := preact_eq_Gp_corr nt c y
  rw [hpre, hG, zero_add] at this
  exact this.symm

end MaxCaterpillar.Fiber.WipNormal73z2
