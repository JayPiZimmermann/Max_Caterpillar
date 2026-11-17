import research.sN.wip_counts.sep66.SepInv

/-! # The invariants on the five first-matrix templates

* paired template: `NP2`;
* mixed template: `R21`, `¬ NP2`;
* star template: `¬ NP2`, `¬ R21`;
* star-nonroot template (`abc ≠ 0`): `¬ NP2`, `ColProp`;
* fork template: `¬ NP2`, `ColProp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MaxCaterpillar.Fiber.WipSep66

open BigOperators MaxCaterpillar.Fiber.Count65

/-! ## Negative pairs: elementary tests -/

theorem NegPair.symm' {A : Mat} {j k : Fin 6} (h : NegPair A j k) : NegPair A k j := by
  obtain ⟨hne, c, hc, h⟩ := h
  refine ⟨hne.symm, 1 / c, one_div_pos.mpr hc, fun i => ?_⟩
  rw [h i]
  field_simp
  ring

theorem NegPair.sum {A : Mat} {j k : Fin 6} (h : NegPair A j k) :
    ∃ c : ℝ, 0 < c ∧ ∑ i, A j i = -c * ∑ i, A k i := by
  obtain ⟨_, c, hc, h⟩ := h
  refine ⟨c, hc, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => h i)

theorem NegPair.false_of_zero {A : Mat} {j k : Fin 6} (h : NegPair A j k) (i : Fin 4)
    (h0 : A j i = 0) (h1 : A k i ≠ 0) : False :=
  h1 ((h.coord i).1.mp h0)

theorem NegPair.false_of_zero' {A : Mat} {j k : Fin 6} (h : NegPair A j k) (i : Fin 4)
    (h0 : A j i ≠ 0) (h1 : A k i = 0) : False :=
  h0 ((h.coord i).1.mpr h1)

theorem NegPair.false_of_pos {A : Mat} {j k : Fin 6} (h : NegPair A j k) (i : Fin 4)
    (h0 : 0 < A j i) (h1 : 0 < A k i) : False := by
  have := (h.coord i).2.1 h0
  linarith

theorem NegPair.false_of_neg {A : Mat} {j k : Fin 6} (h : NegPair A j k) (i : Fin 4)
    (h0 : A j i < 0) (h1 : A k i < 0) : False := by
  have := (h.coord i).2.2 h0
  linarith

/-- The structural criterion: the four invariant rows have no negative pair among
themselves, rows `0..3` have zero sums and rows `4,5` have nonzero sums. -/
theorem not_NP2_struct (A : Mat)
    (h03 : ∀ j k : Fin 6, j.val < 4 → k.val < 4 → ¬ NegPair A j k)
    (hsum : ∀ j : Fin 6, j.val < 4 → ∑ i, A j i = 0)
    (h4 : ∑ i, A 4 i ≠ 0) (h5 : ∑ i, A 5 i ≠ 0) : ¬ NP2 A := by
  have hlow : ∀ j k : Fin 6, NegPair A j k → j.val < 4 → 4 ≤ k.val → False := by
    intro j k h hj hk
    obtain ⟨c, hc, hs⟩ := h.sum
    rw [hsum j hj] at hs
    have hk0 : ∑ i, A k i = 0 := by
      rcases mul_eq_zero.mp hs.symm with h0 | h0
      · exact absurd h0 (by linarith)
      · exact h0
    fin_cases k
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact h4 hk0
    · exact h5 hk0
  apply not_NP2_of_unique
  intro j k h
  fin_cases j <;> fin_cases k
  all_goals first
    | exact absurd rfl h.1
    | exact (h03 _ _ (by decide) (by decide) h).elim
    | exact (hlow _ _ h (by decide) (by decide)).elim
    | exact (hlow _ _ h.symm' (by decide) (by decide)).elim
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr ⟨rfl, rfl⟩

/-! ## Row-sign counts -/

theorem posCount_le_one (A : Mat) (j : Fin 6) (i₀ : Fin 4)
    (h : ∀ i, i ≠ i₀ → A j i ≤ 0) : posCount A j ≤ 1 := by
  unfold posCount
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  by_contra hab
  by_cases hai : a = i₀
  · have := h b (fun hb' => hab (hai.trans hb'.symm))
    linarith
  · have := h a hai
    linarith

theorem two_le_negCount (A : Mat) (j : Fin 6) (i₁ i₂ : Fin 4) (hne : i₁ ≠ i₂)
    (h1 : A j i₁ < 0) (h2 : A j i₂ < 0) : 2 ≤ negCount A j := by
  unfold negCount
  have hs : ({i₁, i₂} : Finset (Fin 4)) ⊆ Finset.univ.filter fun i => A j i < 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [h1, h2]
  have := Finset.card_le_of_subset hs
  rwa [Finset.card_doubleton hne] at this

theorem not_R21_of_rows (A : Mat)
    (h : ∀ j, posCount A j ≤ 1 ∨ 2 ≤ negCount A j) : ¬ R21 A := by
  rintro ⟨j, hp, hn⟩
  rcases h j with h | h
  · rw [hp] at h
    exact absurd h (by norm_num)
  · rw [hn] at h
    exact absurd h (by norm_num)

/-! ## Finite case helpers -/

theorem fin4_forall {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

theorem fin6_forall {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) : ∀ j, P j := by
  intro j
  fin_cases j <;> assumption

theorem zero4 : (![0, 0, 0, 0] : Fin 4 → ℝ) = 0 := by
  funext i
  fin_cases i <;> rfl

theorem vec4_zero_of (a b c d : ℝ) (ha : a = 0) (hb : b = 0) (hc : c = 0) (hd : d = 0) :
    (![a, b, c, d] : Fin 4 → ℝ) = 0 := by
  subst ha hb hc hd
  exact zero4

/-! ## The paired template -/

theorem pairedRows_NP2 (a b c d : ℝ) : NP2 (pairedRows a b c d) := by
  refine ⟨2, 3, 4, 5, ⟨by decide, 1, one_pos, ?_⟩, ⟨by decide, 1, one_pos, ?_⟩,
    by decide, by decide, by decide, by decide⟩
  · refine fin4_forall ?_ ?_ ?_ ?_
    · show (0 : ℝ) = -1 * 0; ring
    · show a = -1 * -a; ring
    · show (0 : ℝ) = -1 * 0; ring
    · show b = -1 * -b; ring
  · refine fin4_forall ?_ ?_ ?_ ?_
    · show (0 : ℝ) = -1 * 0; ring
    · show c = -1 * -c; ring
    · show (0 : ℝ) = -1 * 0; ring
    · show d = -1 * -d; ring

/-! ## The star-nonroot and fork templates -/

theorem starNonroot_rows_eq' (a b c : ℝ) :
    StarNonroot.firstRows a b c =
      ![![1,0,-1,0],![0,1,-1,0],![0,0,-1,1],![a,b,-a-b-c,c],
        ![0,0,1,0],![0,0,-1,0]] := by
  funext j
  fin_cases j
  · change ![(1 : ℝ),0,-1-0-0,0] = ![1,0,-1,0]
    norm_num
  · change ![(0 : ℝ),1,-0-1-0,0] = ![0,1,-1,0]
    norm_num
  · change ![(0 : ℝ),0,-0-0-1,1] = ![0,0,-1,1]
    norm_num
  · change ![a,b,-a-b-c,c] = ![a,b,-a-b-c,c]
    rfl
  · rfl
  · rfl

theorem fork_rows_eq (α β κ : ℝ) :
    PhysicalExtraction.carrierRows (ForkExclusion.invariantRows α β κ) =
      ![![1,0,-1,0],![0,1,-1,0],![-α,-β,α+β-1,1],![-α,-β,α+β-κ,κ],
        ![0,0,1,0],![0,0,-1,0]] := by
  funext j
  fin_cases j
  · change ![(1 : ℝ),0,-1-0-0,0] = ![1,0,-1,0]
    norm_num
  · change ![(0 : ℝ),1,-0-1-0,0] = ![0,1,-1,0]
    norm_num
  · change ![-α,-β,-(-α)-(-β)-1,1] = ![-α,-β,α+β-1,1]
    congr 1
    congr 1
    congr 1
    ring_nf
  · change ![-α,-β,-(-α)-(-β)-κ,κ] = ![-α,-β,α+β-κ,κ]
    congr 1
    congr 1
    congr 1
    ring_nf
  · rfl
  · rfl

end MaxCaterpillar.Fiber.WipSep66
