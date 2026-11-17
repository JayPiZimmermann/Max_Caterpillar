import research.sN.wip_counts.pp73.Planar

/-! # pp73 / Classify: the planar lemma `PP`

`pp_classify` : under `PData` (and three planar rows besides `k0`), the planar base has type A
(rows `β e₃`, `-β' e₃`) or type B (rows `γ (e₃ - e₂)`, `u`, `-κ u`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPP73

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber

instance decIsP (j0 a b k0 : Fin 7) : DecidablePred (IsP j0 a b k0) := fun j => by
  unfold IsP
  infer_instance

section Cls

variable {N : ZNet 4 7 3} {j0 a b k0 : Fin 7} {n m : Fin 3} {cb : ℝ}
  (D : PData N j0 a b k0 n m cb)

lemma mem_three {s : Finset (Fin 7)} (hs : s.card = 3) {x y z w : Fin 7} (hx : x ∈ s)
    (hy : y ∈ s) (hz : z ∈ s) (hw : w ∈ s) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    w = x ∨ w = y ∨ w = z := by
  by_contra h
  push_neg at h
  have hsub : ({w, x, y, z} : Finset (Fin 7)) ⊆ s := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({w, x, y, z} : Finset (Fin 7)).card = 4 := by
    rw [Finset.card_insert_of_not_mem, Finset.card_insert_of_not_mem, Finset.card_doubleton hyz]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxy, hxz⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h.1, h.2.1, h.2.2⟩
  have := Finset.card_le_of_subset hsub
  rw [hcard, hs] at this
  norm_num at this

/-- The planar rows other than `k0` form a set of three elements. -/
lemma card_P (h0a : j0 ≠ a) (h0b : j0 ≠ b) (hab : a ≠ b) (hk0 : k0 ≠ j0) (hka : k0 ≠ a)
    (hkb : k0 ≠ b) : (Finset.univ.filter (IsP j0 a b k0)).card = 3 := by
  have e : Finset.univ.filter (IsP j0 a b k0) = ({j0, a, b, k0} : Finset (Fin 7))ᶜ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Finset.mem_insert, Finset.mem_singleton, IsP, not_or]
    tauto
  rw [e, Finset.card_compl, Fintype.card_fin]
  have hc : ({j0, a, b, k0} : Finset (Fin 7)).card = 4 := by
    rw [Finset.card_insert_of_not_mem, Finset.card_insert_of_not_mem, Finset.card_doubleton hkb.symm]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab, hka.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h0a, h0b, hk0.symm⟩
  rw [hc]

lemma cover_P (hcard : (Finset.univ.filter (IsP j0 a b k0)).card = 3) {x y z : Fin 7}
    (hx : IsP j0 a b k0 x) (hy : IsP j0 a b k0 y) (hz : IsP j0 a b k0 z) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : ∀ p, IsP j0 a b k0 p → p = x ∨ p = y ∨ p = z := by
  intro p hp
  have mem : ∀ q, IsP j0 a b k0 q → q ∈ Finset.univ.filter (IsP j0 a b k0) := fun q hq => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hq
  exact mem_three hcard (mem x hx) (mem y hy) (mem z hz) (mem p hp) hxy hxz hyz

/-- **Three planar rows with nonzero sums are impossible.** -/
theorem PData.testR3 {p1 p2 p3 : Fin 7} (hcov : ∀ p, IsP j0 a b k0 p → p = p1 ∨ p = p2 ∨ p = p3)
    (hP1 : IsP j0 a b k0 p1) (hP2 : IsP j0 a b k0 p2) (hP3 : IsP j0 a b k0 p3)
    (hne : ∀ p, IsP j0 a b k0 p → N.A p 2 ≠ 0)
    (hs : ∀ p, IsP j0 a b k0 p → N.A p 2 + N.A p 3 ≠ 0) : False := by
  have key : ∀ ρ, IsP j0 a b k0 ρ →
      (∀ p, IsP j0 a b k0 p → 0 < N.A p 2 + N.A p 3 → p = ρ) → False :=
    fun ρ hρ h => D.testRp hne hs ρ h hρ
  have key' : ∀ ρ, IsP j0 a b k0 ρ →
      (∀ p, IsP j0 a b k0 p → N.A p 2 + N.A p 3 < 0 → p = ρ) → False :=
    fun ρ hρ h => D.testRm hne hs ρ h hρ
  rcases lt_or_gt_of_ne (hs p1 hP1) with a1 | a1 <;>
    rcases lt_or_gt_of_ne (hs p2 hP2) with a2 | a2 <;>
    rcases lt_or_gt_of_ne (hs p3 hP3) with a3 | a3
  · refine key p1 hP1 fun p hp hp' => ?_
    rcases hcov p hp with rfl | rfl | rfl
    · rfl
    · exfalso; linarith
    · exfalso; linarith
  · refine key p3 hP3 fun p hp hp' => ?_
    rcases hcov p hp with rfl | rfl | rfl
    · exfalso; linarith
    · exfalso; linarith
    · rfl
  · refine key p2 hP2 fun p hp hp' => ?_
    rcases hcov p hp with rfl | rfl | rfl
    · exfalso; linarith
    · rfl
    · exfalso; linarith
  · refine key' p1 hP1 fun p hp hp' => ?_
    rcases hcov p hp with rfl | rfl | rfl
    · rfl
    · exfalso; linarith
    · exfalso; linarith
  · refine key p1 hP1 fun p hp hp' => ?_
    rcases hcov p hp with rfl | rfl | rfl
    · rfl
    · exfalso; linarith
    · exfalso; linarith
  · refine key' p2 hP2 fun p hp hp' => ?_
    rcases hcov p hp with rfl | rfl | rfl
    · exfalso; linarith
    · rfl
    · exfalso; linarith
  · refine key' p3 hP3 fun p hp hp' => ?_
    rcases hcov p hp with rfl | rfl | rfl
    · exfalso; linarith
    · exfalso; linarith
    · rfl
  · refine key' p1 hP1 fun p hp hp' => ?_
    rcases hcov p hp with rfl | rfl | rfl
    · rfl
    · exfalso; linarith
    · exfalso; linarith

/-- A zero-sum planar row with positive `x₂` coefficient is a positive multiple of `k0`. -/
lemma PData.zs_neg {g : Fin 7} (hg : IsP j0 a b k0 g) (hgs : N.A g 2 + N.A g 3 = 0)
    (hg2 : N.A g 2 ≠ 0) : N.A g 2 < 0 := by
  rcases lt_or_gt_of_ne hg2 with h | h
  · exact h
  · exfalso
    have hpl := D.hplan g hg.1
    apply D.hnp k0 g (Ne.symm hg.2) (N.A g 2 / cb) (div_nonneg h.le D.hcb.le)
    rw [D.hAk]
    funext i
    have hcb := D.hcb.ne'
    simp only [Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · show N.A g 0 = N.A g 2 / cb * 0
      rw [hpl.1, mul_zero]
    · show N.A g 1 = N.A g 2 / cb * 0
      rw [hpl.2, mul_zero]
    · show N.A g 2 = N.A g 2 / cb * cb
      rw [div_mul_cancel _ hcb]
    · show N.A g 3 = N.A g 2 / cb * -cb
      rw [mul_neg, div_mul_cancel _ hcb]
      linarith

/-- Two planar rows with `x₂` coefficients of opposite signs and zero determinant are
negatively proportional. -/
lemma PData.antipar {u v : Fin 7} (hu : IsP j0 a b k0 u) (hv : IsP j0 a b k0 v)
    (hu2 : 0 < N.A u 2) (hv2 : N.A v 2 < 0) (hdet : N.A u 2 * N.A v 3 - N.A u 3 * N.A v 2 = 0) :
    ∃ κ : ℝ, 0 < κ ∧ N.A v = (-κ) • N.A u := by
  have hplu := D.hplan u hu.1
  have hplv := D.hplan v hv.1
  refine ⟨-(N.A v 2 / N.A u 2), neg_pos.2 (div_neg_of_neg_of_pos hv2 hu2), ?_⟩
  rw [neg_neg]
  have hu0 := hu2.ne'
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · show N.A v 0 = N.A v 2 / N.A u 2 * N.A u 0
    rw [hplu.1, hplv.1, mul_zero]
  · show N.A v 1 = N.A v 2 / N.A u 2 * N.A u 1
    rw [hplu.2, hplv.2, mul_zero]
  · show N.A v 2 = N.A v 2 / N.A u 2 * N.A u 2
    rw [div_mul_cancel _ hu0]
  · show N.A v 3 = N.A v 2 / N.A u 2 * N.A u 3
    rw [div_mul_eq_mul_div, eq_div_iff hu0]
    linear_combination hdet

/-- **The planar lemma.** -/
theorem PData.classify (hcard : (Finset.univ.filter (IsP j0 a b k0)).card = 3) :
    (∃ e f, IsP j0 a b k0 e ∧ IsP j0 a b k0 f ∧ N.A e 2 = 0 ∧ 0 < N.A e 3 ∧ N.A f 2 = 0 ∧
      N.A f 3 < 0) ∨
    (∃ g u v, IsP j0 a b k0 g ∧ IsP j0 a b k0 u ∧ IsP j0 a b k0 v ∧ g ≠ u ∧ g ≠ v ∧ u ≠ v ∧
      (∀ p, IsP j0 a b k0 p → p = g ∨ p = u ∨ p = v) ∧ N.A g 2 = -N.A g 3 ∧ 0 < N.A g 3 ∧
      ∃ κ : ℝ, 0 < κ ∧ N.A v = (-κ) • N.A u) := by
  by_cases hA : (∃ e, IsP j0 a b k0 e ∧ N.A e 2 = 0 ∧ 0 < N.A e 3) ∧
      (∃ f, IsP j0 a b k0 f ∧ N.A f 2 = 0 ∧ N.A f 3 < 0)
  · obtain ⟨⟨e, he, he2, he3⟩, ⟨f, hf, hf2, hf3⟩⟩ := hA
    exact Or.inl ⟨e, f, he, hf, he2, he3, hf2, hf3⟩
  right
  have hdich : (∀ p, IsP j0 a b k0 p → ¬(N.A p 2 = 0 ∧ 0 < N.A p 3)) ∨
      (∀ p, IsP j0 a b k0 p → ¬(N.A p 2 = 0 ∧ N.A p 3 < 0)) := by
    rw [not_and_or] at hA
    rcases hA with h | h
    · exact Or.inl fun p hp hpp => h ⟨p, hp, hpp⟩
    · exact Or.inr fun p hp hpp => h ⟨p, hp, hpp⟩
  obtain ⟨σ, hσ⟩ := D.sigma hdich
  obtain ⟨pE, hpE, hpE2⟩ := D.testE hσ
  obtain ⟨pW, pW', hW, hW', hWne, hW2, hW'2⟩ := D.testW hσ
  have h1 : pE ≠ pW := fun h => by rw [h] at hpE2; linarith
  have h2 : pE ≠ pW' := fun h => by rw [h] at hpE2; linarith
  have hcov := cover_P hcard hpE hW hW' h1 h2 hWne
  have hne : ∀ p, IsP j0 a b k0 p → N.A p 2 ≠ 0 := by
    intro p hp
    rcases hcov p hp with rfl | rfl | rfl
    · exact hpE2.ne'
    · exact hW2.ne
    · exact hW'2.ne
  have hR : ∃ g, IsP j0 a b k0 g ∧ N.A g 2 + N.A g 3 = 0 := by
    by_contra hno
    push_neg at hno
    exact D.testR3 hcov hpE hW hW' hne hno
  obtain ⟨g, hg, hgs⟩ := hR
  have hg2 := D.zs_neg hg hgs (hne g hg)
  have hgA : N.A g 2 = -N.A g 3 := by linarith
  have hg3 : 0 < N.A g 3 := by linarith
  rcases hcov g hg with hgE | hgW | hgW'
  · rw [hgE] at hg2; linarith
  · -- `g = pW`: the pair is `pE, pW'`
    rw [hgW] at hgA hg3
    have hcov' : ∀ p, IsP j0 a b k0 p → p = pW ∨ p = pE ∨ p = pW' := by
      intro p hp
      rcases hcov p hp with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    by_cases hdet : N.A pE 2 * N.A pW' 3 - N.A pE 3 * N.A pW' 2 = 0
    · exact ⟨pW, pE, pW', hW, hpE, hW', h1.symm, hWne, h2, hcov', hgA, hg3,
        D.antipar hpE hW' hpE2 hW'2 hdet⟩
    · exact absurd (D.testGap hcov' hgA hg3 hpE hW' hdet) id
  · -- `g = pW'`: the pair is `pE, pW`
    rw [hgW'] at hgA hg3
    have hcov' : ∀ p, IsP j0 a b k0 p → p = pW' ∨ p = pE ∨ p = pW := by
      intro p hp
      rcases hcov p hp with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    by_cases hdet : N.A pE 2 * N.A pW 3 - N.A pE 3 * N.A pW 2 = 0
    · exact ⟨pW', pE, pW, hW', hpE, hW, h2.symm, hWne.symm, h1, hcov', hgA, hg3,
        D.antipar hpE hW hpE2 hW2 hdet⟩
    · exact absurd (D.testGap hcov' hgA hg3 hpE hW hdet) id

end Cls

end MaxCaterpillar.Fiber.WipPP73
