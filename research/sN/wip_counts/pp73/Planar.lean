import research.sN.wip_counts.pp73.Defs

/-! # pp73 / Planar: classification of the planar base

Setting: the two base neurons `n, m` compute `max(x₂,x₃)`, read none of the rows `j0, a, b`, and
all other rows are planar (supported on `x₂, x₃`); `k0 = cb (e₂ - e₃)`; no two rows are
nonnegatively proportional (`PData`). Let `P` be the three planar rows other than `k0`.

`pp_classify` : either `P` contains rows `β e₃` and `-β' e₃` (`β, β' > 0`; type A), or
`P = {g, u, v}` with `g = γ (e₃ - e₂)` (`γ > 0`) and `v = -κ u` (`κ > 0`; type B).

Proof: `defic1`/`defic2` (a point where the active base rows span no vector with a nonzero
target component gives a contradiction: moving along `w` keeps both base neurons fixed but
changes `max(x₂,x₃)`), applied near `e₂` (`testE`), near `-e₂` (`testW`), near `±(e₂+e₃)`
(`testR`), and at a point where only `±k0` is active (`testGap`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPP73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (preact eval_eq_preact sum3)

lemma lin_add_smul (A y w : Point 4) (ε : ℝ) : lin A (y + ε • w) = lin A y + ε * lin A w := by
  rw [lin_add_right, lin_smul_right]

/-! ## Deficient points -/

section Defic

variable {N : ZNet 4 7 3} {n m : Fin 3}

/-- **One-level deficient point.** -/
theorem defic1
    (hbase : ∀ x, N.d n * relu (preact N n x) + N.d m * relu (preact N m x) = max (x 2) (x 3))
    (y w : Point 4)
    (hrows : ∀ j, (N.W n j = 0 ∧ N.W m j = 0) ∨ lin (N.A j) y < 0 ∨
      (0 < lin (N.A j) y ∧ lin (N.A j) w = 0))
    (htgt : (y 3 < y 2 ∧ w 2 ≠ 0) ∨ (y 2 < y 3 ∧ w 3 ≠ 0)) : False := by
  have hrow_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, lin (N.A j) y < 0 →
      lin (N.A j) (y + ε • w) < 0 := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : lin (N.A j) y < 0
    · filter_upwards [eventually_small (lin (N.A j) w) (neg_pos.2 hj)] with ε hε _
      rw [lin_add_smul]
      have := (abs_lt.1 hε).2
      linarith
    · exact Filter.eventually_of_forall fun ε h => absurd h hj
  have hord_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (y 3 < y 2 → y 3 + ε * w 3 < y 2 + ε * w 2) ∧
      (y 2 < y 3 → y 2 + ε * w 2 < y 3 + ε * w 3) := by
    refine Filter.Eventually.and ?_ ?_
    · by_cases h : y 3 < y 2
      · filter_upwards [eventually_small (w 3 - w 2) (sub_pos.2 h)] with ε hε _
        have := (abs_lt.1 hε).2
        have e : ε * (w 3 - w 2) = ε * w 3 - ε * w 2 := by ring
        linarith
      · exact Filter.eventually_of_forall fun ε h' => absurd h' h
    · by_cases h : y 2 < y 3
      · filter_upwards [eventually_small (w 2 - w 3) (sub_pos.2 h)] with ε hε _
        have := (abs_lt.1 hε).2
        have e : ε * (w 2 - w 3) = ε * w 2 - ε * w 3 := by ring
        linarith
      · exact Filter.eventually_of_forall fun ε h' => absurd h' h
  obtain ⟨ε, ⟨hr, ho⟩, hεpos⟩ := ((hrow_ev.and hord_ev).and self_mem_nhdsWithin).exists
  have hε : (0 : ℝ) < ε := hεpos
  have hpre : ∀ k, (∀ j, N.W k j = 0 ∨ lin (N.A j) y < 0 ∨ lin (N.A j) w = 0) →
      preact N k (y + ε • w) = preact N k y := by
    intro k hk
    unfold preact
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hk j with h | h | h
    · rw [h, zero_mul, zero_mul]
    · rw [relu_of_nonpos (hr j h).le, relu_of_nonpos h.le]
    · rw [lin_add_smul, h, mul_zero, add_zero]
  have hn : preact N n (y + ε • w) = preact N n y := hpre n fun j => by
    rcases hrows j with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h.2)
  have hm : preact N m (y + ε • w) = preact N m y := hpre m fun j => by
    rcases hrows j with h | h | h
    · exact Or.inl h.2
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h.2)
  have e1 := hbase (y + ε • w)
  rw [hn, hm, hbase y] at e1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1
  rcases htgt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [max_eq_left h1.le, max_eq_left (ho.1 h1).le] at e1
    have h3 : ε * w 2 = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact hε.ne' h
    · exact h2 h
  · rw [max_eq_right h1.le, max_eq_right (ho.2 h1).le] at e1
    have h3 : ε * w 3 = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact hε.ne' h
    · exact h2 h

/-- The row condition at a two-level test point. -/
def RC (N : ZNet 4 7 3) (n m : Fin 3) (y0 v w : Point 4) (j : Fin 7) : Prop :=
  (N.W n j = 0 ∧ N.W m j = 0) ∨ lin (N.A j) y0 < 0 ∨ (0 < lin (N.A j) y0 ∧ lin (N.A j) w = 0) ∨
    (lin (N.A j) y0 = 0 ∧ lin (N.A j) v < 0) ∨
    (lin (N.A j) y0 = 0 ∧ 0 < lin (N.A j) v ∧ lin (N.A j) w = 0)

/-- **Two-level deficient point.** -/
theorem defic2
    (hbase : ∀ x, N.d n * relu (preact N n x) + N.d m * relu (preact N m x) = max (x 2) (x 3))
    (y0 v w : Point 4) (hrows : ∀ j, RC N n m y0 v w j)
    (htgt : ((y0 3 < y0 2 ∨ (y0 3 = y0 2 ∧ v 3 < v 2)) ∧ w 2 ≠ 0) ∨
      ((y0 2 < y0 3 ∨ (y0 2 = y0 3 ∧ v 2 < v 3)) ∧ w 3 ≠ 0)) : False := by
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, (lin (N.A j) y0 < 0 → lin (N.A j) (y0 + δ • v) < 0) ∧
      (0 < lin (N.A j) y0 → 0 < lin (N.A j) (y0 + δ • v)) := by
    refine Filter.eventually_all.2 fun j => ?_
    rcases lt_trichotomy (lin (N.A j) y0) 0 with hj | hj | hj
    · filter_upwards [eventually_small (lin (N.A j) v) (neg_pos.2 hj)] with δ hδ
      refine ⟨fun _ => ?_, fun h => absurd h (not_lt.2 hj.le)⟩
      rw [lin_add_smul]
      have := (abs_lt.1 hδ).2
      linarith
    · refine Filter.eventually_of_forall fun δ => ⟨fun h => ?_, fun h => ?_⟩
      · rw [hj] at h; exact absurd h (lt_irrefl 0)
      · rw [hj] at h; exact absurd h (lt_irrefl 0)
    · filter_upwards [eventually_small (lin (N.A j) v) hj] with δ hδ
      refine ⟨fun h => absurd h (not_lt.2 hj.le), fun _ => ?_⟩
      rw [lin_add_smul]
      have := (abs_lt.1 hδ).1
      linarith
  have hord : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (y0 3 < y0 2 → y0 3 + δ * v 3 < y0 2 + δ * v 2) ∧
      (y0 2 < y0 3 → y0 2 + δ * v 2 < y0 3 + δ * v 3) := by
    refine Filter.Eventually.and ?_ ?_
    · by_cases h : y0 3 < y0 2
      · filter_upwards [eventually_small (v 3 - v 2) (sub_pos.2 h)] with δ hδ _
        have := (abs_lt.1 hδ).2
        have e : δ * (v 3 - v 2) = δ * v 3 - δ * v 2 := by ring
        linarith
      · exact Filter.eventually_of_forall fun δ h' => absurd h' h
    · by_cases h : y0 2 < y0 3
      · filter_upwards [eventually_small (v 2 - v 3) (sub_pos.2 h)] with δ hδ _
        have := (abs_lt.1 hδ).2
        have e : δ * (v 2 - v 3) = δ * v 2 - δ * v 3 := by ring
        linarith
      · exact Filter.eventually_of_forall fun δ h' => absurd h' h
  obtain ⟨δ, ⟨hr, ho⟩, hδpos⟩ := ((hev.and hord).and self_mem_nhdsWithin).exists
  have hδ : (0 : ℝ) < δ := hδpos
  refine defic1 hbase (y0 + δ • v) w (fun j => ?_) ?_
  · rcases hrows j with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ((hr j).1 h))
    · exact Or.inr (Or.inr ⟨(hr j).2 h1, h2⟩)
    · refine Or.inr (Or.inl ?_)
      rw [lin_add_smul, h1, zero_add]
      exact mul_neg_of_pos_of_neg hδ h2
    · refine Or.inr (Or.inr ⟨?_, h3⟩)
      rw [lin_add_smul, h1, zero_add]
      exact mul_pos hδ h2
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases htgt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨?_, h2⟩
      rcases h1 with h | ⟨h, h'⟩
      · exact ho.1 h
      · rw [h]
        have := mul_lt_mul_of_pos_left h' hδ
        linarith
    · refine Or.inr ⟨?_, h2⟩
      rcases h1 with h | ⟨h, h'⟩
      · exact ho.2 h
      · rw [h]
        have := mul_lt_mul_of_pos_left h' hδ
        linarith

end Defic

/-! ## The planar data -/

/-- A planar test point. -/
def pp (s t : ℝ) : Point 4 := ![0, 0, s, t]

lemma pp2 (s t : ℝ) : pp s t 2 = s := rfl
lemma pp3 (s t : ℝ) : pp s t 3 = t := rfl

/-- The planar rows other than `k0`. -/
def IsP (j0 a b k0 j : Fin 7) : Prop := ¬(j = j0 ∨ j = a ∨ j = b) ∧ j ≠ k0

structure PData (N : ZNet 4 7 3) (j0 a b k0 : Fin 7) (n m : Fin 3) (cb : ℝ) : Prop where
  h0a : j0 ≠ a
  h0b : j0 ≠ b
  hab : a ≠ b
  hk0 : k0 ≠ j0
  hka : k0 ≠ a
  hkb : k0 ≠ b
  hcb : 0 < cb
  hAk : N.A k0 = ![0, 0, cb, -cb]
  hplan : ∀ j, ¬(j = j0 ∨ j = a ∨ j = b) → N.A j 0 = 0 ∧ N.A j 1 = 0
  hunused : ∀ j, (j = j0 ∨ j = a ∨ j = b) → N.W n j = 0 ∧ N.W m j = 0
  hnp : ∀ j j' : Fin 7, j ≠ j' → ∀ t : ℝ, 0 ≤ t → N.A j' ≠ t • N.A j
  hbase : ∀ x, N.d n * relu (preact N n x) + N.d m * relu (preact N m x) = max (x 2) (x 3)

section Tests

variable {N : ZNet 4 7 3} {j0 a b k0 : Fin 7} {n m : Fin 3} {cb : ℝ}
  (D : PData N j0 a b k0 n m cb)

lemma lin_pp {A : Point 4} (h : A 0 = 0 ∧ A 1 = 0) (s t : ℝ) : lin A (pp s t) = A 2 * s + A 3 * t := by
  rw [lin_exp, h.1, h.2, pp, v42, v43]
  ring

lemma PData.lin_k (s t : ℝ) : lin (N.A k0) (pp s t) = cb * s - cb * t := by
  rw [D.hAk, lin4, pp, v40, v41, v42, v43]
  ring

lemma PData.nz (j : Fin 7) : N.A j ≠ 0 := by
  intro h
  obtain ⟨j', hj'⟩ : ∃ j' : Fin 7, j' ≠ j := by
    by_cases e : j = 0
    · exact ⟨1, by rw [e]; decide⟩
    · exact ⟨0, Ne.symm e⟩
  exact D.hnp j' j hj' 0 le_rfl (by rw [h, zero_smul])

lemma PData.pl_nz (j : Fin 7) (hj : ¬(j = j0 ∨ j = a ∨ j = b)) :
    N.A j 2 ≠ 0 ∨ N.A j 3 ≠ 0 := by
  by_contra h
  push_neg at h
  apply D.nz j
  funext i
  fin_cases i
  exacts [(D.hplan j hj).1, (D.hplan j hj).2, h.1, h.2]

lemma PData.rows (y0 v w : Point 4) (hk : RC N n m y0 v w k0)
    (hP : ∀ j, IsP j0 a b k0 j → RC N n m y0 v w j) : ∀ j, RC N n m y0 v w j := by
  intro j
  by_cases hj : j = j0 ∨ j = a ∨ j = b
  · exact Or.inl (D.hunused j hj)
  by_cases hjk : j = k0
  · rw [hjk]; exact hk
  · exact hP j ⟨hj, hjk⟩

lemma RC_neg {y0 v w : Point 4} {j : Fin 7} (h : lin (N.A j) y0 < 0) : RC N n m y0 v w j :=
  Or.inr (Or.inl h)

lemma RC_pos {y0 v w : Point 4} {j : Fin 7} (h : 0 < lin (N.A j) y0) (hw : lin (N.A j) w = 0) :
    RC N n m y0 v w j :=
  Or.inr (Or.inr (Or.inl ⟨h, hw⟩))

lemma RC_zneg {y0 v w : Point 4} {j : Fin 7} (h0 : lin (N.A j) y0 = 0) (h : lin (N.A j) v < 0) :
    RC N n m y0 v w j :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h⟩)))

lemma RC_zpos {y0 v w : Point 4} {j : Fin 7} (h0 : lin (N.A j) y0 = 0) (h : 0 < lin (N.A j) v)
    (hw : lin (N.A j) w = 0) : RC N n m y0 v w j :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, h, hw⟩)))

/-- The sign of the `e₃` direction that is missing. -/
lemma PData.sigma
    (h : (∀ p, IsP j0 a b k0 p → ¬(N.A p 2 = 0 ∧ 0 < N.A p 3)) ∨
      (∀ p, IsP j0 a b k0 p → ¬(N.A p 2 = 0 ∧ N.A p 3 < 0))) :
    ∃ σ : ℝ, ∀ p, IsP j0 a b k0 p → N.A p 2 = 0 → σ * N.A p 3 < 0 := by
  rcases h with h | h
  · refine ⟨1, fun p hp h2 => ?_⟩
    have h3 : N.A p 3 ≠ 0 := (D.pl_nz p hp.1).resolve_left (by rw [h2]; exact fun h => h rfl)
    have h4 : ¬(0 < N.A p 3) := fun h' => h p hp ⟨h2, h'⟩
    have : N.A p 3 < 0 := lt_of_le_of_ne (not_lt.1 h4) h3
    linarith
  · refine ⟨-1, fun p hp h2 => ?_⟩
    have h3 : N.A p 3 ≠ 0 := (D.pl_nz p hp.1).resolve_left (by rw [h2]; exact fun h => h rfl)
    have h4 : ¬(N.A p 3 < 0) := fun h' => h p hp ⟨h2, h'⟩
    have : 0 < N.A p 3 := lt_of_le_of_ne (not_lt.1 h4) h3.symm
    linarith

/-- **Test near `e₂`.** -/
theorem PData.testE {σ : ℝ} (hσ : ∀ p, IsP j0 a b k0 p → N.A p 2 = 0 → σ * N.A p 3 < 0) :
    ∃ p, IsP j0 a b k0 p ∧ 0 < N.A p 2 := by
  by_contra hno
  push_neg at hno
  refine defic2 D.hbase (pp 1 0) (pp 0 σ) (pp 1 1) (D.rows _ _ _ ?_ fun j hj => ?_)
    (Or.inl ⟨Or.inl (by simp only [pp2, pp3]; norm_num), by simp only [pp2]; norm_num⟩)
  · refine RC_pos ?_ ?_
    · rw [D.lin_k]; linarith [D.hcb]
    · rw [D.lin_k]; ring
  · have hpl := D.hplan j hj.1
    rcases lt_or_eq_of_le (hno j hj) with h2 | h2
    · exact RC_neg (by rw [lin_pp hpl]; linarith)
    · refine RC_zneg (by rw [lin_pp hpl, h2]; ring) ?_
      rw [lin_pp hpl, h2]
      have := hσ j hj h2
      linarith

/-- **Test near `-e₂`.** -/
theorem PData.testW {σ : ℝ} (hσ : ∀ p, IsP j0 a b k0 p → N.A p 2 = 0 → σ * N.A p 3 < 0) :
    ∃ p p', IsP j0 a b k0 p ∧ IsP j0 a b k0 p' ∧ p ≠ p' ∧ N.A p 2 < 0 ∧ N.A p' 2 < 0 := by
  by_contra hno
  push_neg at hno
  have hk : RC N n m (pp (-1) 0) (pp 0 σ) (pp 0 1) k0 :=
    RC_neg (by rw [D.lin_k]; linarith [D.hcb])
  by_cases hex : ∃ ρ, IsP j0 a b k0 ρ ∧ N.A ρ 2 < 0
  · obtain ⟨ρ, hρP, hρ2⟩ := hex
    have huniq : ∀ p, IsP j0 a b k0 p → N.A p 2 < 0 → p = ρ := by
      intro p hp hp2
      by_contra hne
      exact absurd hp2 (not_lt.2 (hno ρ p hρP hp (Ne.symm hne) hρ2))
    have hplρ := D.hplan ρ hρP.1
    refine defic2 D.hbase (pp (-1) 0) (pp 0 σ) (pp (N.A ρ 3) (-N.A ρ 2))
      (D.rows _ _ _ (RC_neg (by rw [D.lin_k]; linarith [D.hcb])) fun j hj => ?_)
      (Or.inr ⟨Or.inl (by simp only [pp2, pp3]; norm_num), by simp only [pp3]; exact neg_ne_zero.2 hρ2.ne⟩)
    have hpl := D.hplan j hj.1
    rcases lt_trichotomy (N.A j 2) 0 with h2 | h2 | h2
    · have e := huniq j hj h2
      subst e
      refine RC_pos (by rw [lin_pp hpl]; linarith) ?_
      rw [lin_pp hpl]; ring
    · refine RC_zneg (by rw [lin_pp hpl, h2]; ring) ?_
      rw [lin_pp hpl, h2]
      have := hσ j hj h2
      linarith
    · exact RC_neg (by rw [lin_pp hpl]; linarith)
  · push_neg at hex
    refine defic2 D.hbase (pp (-1) 0) (pp 0 σ) (pp 0 1) (D.rows _ _ _ hk fun j hj => ?_)
      (Or.inr ⟨Or.inl (by simp only [pp2, pp3]; norm_num), by simp only [pp3]; norm_num⟩)
    have hpl := D.hplan j hj.1
    rcases lt_or_eq_of_le (hex j hj) with h2 | h2
    · exact RC_neg (by rw [lin_pp hpl]; linarith)
    · refine RC_zneg (by rw [lin_pp hpl, ← h2]; ring) ?_
      rw [lin_pp hpl, ← h2]
      have := hσ j hj h2.symm
      linarith

/-- **Test near `e₂ + e₃`.** -/
theorem PData.testRp (hne : ∀ p, IsP j0 a b k0 p → N.A p 2 ≠ 0)
    (hs : ∀ p, IsP j0 a b k0 p → N.A p 2 + N.A p 3 ≠ 0) (ρ : Fin 7)
    (hρ : ∀ p, IsP j0 a b k0 p → 0 < N.A p 2 + N.A p 3 → p = ρ) (hρP : IsP j0 a b k0 ρ) :
    False := by
  refine defic2 D.hbase (pp 1 1) (pp 0 1) (pp (N.A ρ 3) (-N.A ρ 2))
    (D.rows _ _ _ (RC_zneg (by rw [D.lin_k]; ring) (by rw [D.lin_k]; linarith [D.hcb]))
      fun j hj => ?_)
    (Or.inr ⟨Or.inr ⟨by simp only [pp2, pp3], by simp only [pp2, pp3]; norm_num⟩, by
      simp only [pp3]; exact neg_ne_zero.2 (hne ρ hρP)⟩)
  have hpl := D.hplan j hj.1
  rcases lt_or_gt_of_ne (hs j hj) with h | h
  · exact RC_neg (by rw [lin_pp hpl]; linarith)
  · have e := hρ j hj h
    subst e
    refine RC_pos (by rw [lin_pp hpl]; linarith) ?_
    rw [lin_pp hpl]; ring

/-- **Test near `-(e₂ + e₃)`.** -/
theorem PData.testRm (hne : ∀ p, IsP j0 a b k0 p → N.A p 2 ≠ 0)
    (hs : ∀ p, IsP j0 a b k0 p → N.A p 2 + N.A p 3 ≠ 0) (ρ : Fin 7)
    (hρ : ∀ p, IsP j0 a b k0 p → N.A p 2 + N.A p 3 < 0 → p = ρ) (hρP : IsP j0 a b k0 ρ) :
    False := by
  refine defic2 D.hbase (pp (-1) (-1)) (pp 0 1) (pp (N.A ρ 3) (-N.A ρ 2))
    (D.rows _ _ _ (RC_zneg (by rw [D.lin_k]; ring) (by rw [D.lin_k]; linarith [D.hcb]))
      fun j hj => ?_)
    (Or.inr ⟨Or.inr ⟨by simp only [pp2, pp3], by simp only [pp2, pp3]; norm_num⟩, by
      simp only [pp3]; exact neg_ne_zero.2 (hne ρ hρP)⟩)
  have hpl := D.hplan j hj.1
  rcases lt_or_gt_of_ne (hs j hj) with h | h
  · have e := hρ j hj h
    subst e
    refine RC_pos (by rw [lin_pp hpl]; linarith) ?_
    rw [lin_pp hpl]; ring
  · exact RC_neg (by rw [lin_pp hpl]; linarith)

/-- **The gap test.** -/
theorem PData.testGap {g u v : Fin 7} (hcov : ∀ p, IsP j0 a b k0 p → p = g ∨ p = u ∨ p = v)
    (hg2 : N.A g 2 = -N.A g 3) (hg3 : 0 < N.A g 3) (hu : IsP j0 a b k0 u)
    (hv : IsP j0 a b k0 v) (hdet : N.A u 2 * N.A v 3 - N.A u 3 * N.A v 2 ≠ 0) : False := by
  have hplu := D.hplan u hu.1
  have hplv := D.hplan v hv.1
  set Dt := N.A u 2 * N.A v 3 - N.A u 3 * N.A v 2 with hDt
  set s := (N.A u 3 - N.A v 3) / Dt with hs
  set t := (N.A v 2 - N.A u 2) / Dt with ht
  have hu1 : lin (N.A u) (pp s t) = -1 := by
    rw [lin_pp hplu, hs, ht]
    field_simp
    ring
  have hv1 : lin (N.A v) (pp s t) = -1 := by
    rw [lin_pp hplv, hs, ht]
    field_simp
    ring
  refine defic2 D.hbase (pp s t) (pp 1 (-1)) (pp 1 1)
    (D.rows _ _ _ ?_ fun j hj => ?_) ?_
  · rcases lt_trichotomy t s with h | h | h
    · exact RC_pos (by rw [D.lin_k]; nlinarith [D.hcb]) (by rw [D.lin_k]; ring)
    · exact RC_zpos (by rw [D.lin_k, h]; ring) (by rw [D.lin_k]; linarith [D.hcb])
        (by rw [D.lin_k]; ring)
    · exact RC_neg (by rw [D.lin_k]; nlinarith [D.hcb])
  · rcases hcov j hj with e | e | e
    · have hgP : IsP j0 a b k0 g := e ▸ hj
      rw [e]
      have hplg := D.hplan g hgP.1
      rcases lt_trichotomy t s with h | h | h
      · exact RC_neg (by rw [lin_pp hplg, hg2]; nlinarith)
      · exact RC_zneg (by rw [lin_pp hplg, hg2, h]; ring) (by rw [lin_pp hplg, hg2]; linarith)
      · exact RC_pos (by rw [lin_pp hplg, hg2]; nlinarith) (by rw [lin_pp hplg, hg2]; ring)
    · rw [e]; exact RC_neg (by rw [hu1]; norm_num)
    · rw [e]; exact RC_neg (by rw [hv1]; norm_num)
  · simp only [pp2, pp3]
    rcases lt_trichotomy t s with h | h | h
    · exact Or.inl ⟨Or.inl h, one_ne_zero⟩
    · exact Or.inl ⟨Or.inr ⟨h, by norm_num⟩, one_ne_zero⟩
    · exact Or.inr ⟨Or.inl h, one_ne_zero⟩

end Tests

end MaxCaterpillar.Fiber.WipPP73
