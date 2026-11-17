import research.sN.wip_counts.sep66.GForms

/-! # Combinatorial invariants of first matrices

All invariants are unchanged under positive row scaling and row/column permutations
(`SP A B`: `A` is a positively row-scaled, row- and column-permuted copy of `B`).

* `NegPair A j k`: rows `j ≠ k` are negatively proportional.
* `NP2 A`: two disjoint negatively proportional pairs of rows.
* `R21 A`: some row has exactly two positive and exactly one negative entry.
* `ColProp A`: every column has nonzero entries in two distinct rows.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipSep66

open BigOperators

abbrev Mat := Fin 6 → Fin 4 → ℝ

/-- `A` is a positively row-scaled, row- and column-permuted copy of `B`. -/
def SP (A B : Mat) : Prop :=
  ∃ s : Fin 6 → ℝ, (∀ j, 0 < s j) ∧ ∃ p : Equiv.Perm (Fin 6), ∃ q : Equiv.Perm (Fin 4),
    ∀ j i, A j i = s j * B (p j) (q i)

theorem SP.symm {A B : Mat} (h : SP A B) : SP B A := by
  obtain ⟨s, hs, p, q, h⟩ := h
  refine ⟨fun j => 1 / s (p.symm j), fun j => one_div_pos.mpr (hs _), p.symm, q.symm, ?_⟩
  intro j i
  rw [h, p.apply_symm_apply, q.apply_symm_apply]
  field_simp [ne_of_gt (hs (p.symm j))]
  ring

def NegPair (A : Mat) (j k : Fin 6) : Prop :=
  j ≠ k ∧ ∃ c : ℝ, 0 < c ∧ ∀ i, A j i = -c * A k i

def NP2 (A : Mat) : Prop :=
  ∃ j₁ k₁ j₂ k₂ : Fin 6, NegPair A j₁ k₁ ∧ NegPair A j₂ k₂ ∧
    j₁ ≠ j₂ ∧ j₁ ≠ k₂ ∧ k₁ ≠ j₂ ∧ k₁ ≠ k₂

noncomputable def posCount (A : Mat) (j : Fin 6) : ℕ :=
  (Finset.univ.filter fun i => 0 < A j i).card

noncomputable def negCount (A : Mat) (j : Fin 6) : ℕ :=
  (Finset.univ.filter fun i => A j i < 0).card

def R21 (A : Mat) : Prop := ∃ j, posCount A j = 2 ∧ negCount A j = 1

def ColProp (A : Mat) : Prop := ∀ i, ∃ j j', j ≠ j' ∧ A j i ≠ 0 ∧ A j' i ≠ 0

/-! ## Transport -/

theorem NegPair.of_SP {A B : Mat} {s : Fin 6 → ℝ} (hs : ∀ j, 0 < s j)
    {p : Equiv.Perm (Fin 6)} {q : Equiv.Perm (Fin 4)}
    (h : ∀ j i, A j i = s j * B (p j) (q i)) {j k : Fin 6} (hn : NegPair B (p j) (p k)) :
    NegPair A j k := by
  obtain ⟨hne, c, hc, hjk⟩ := hn
  refine ⟨fun he => hne (by rw [he]), c * s j / s k,
    div_pos (mul_pos hc (hs j)) (hs k), fun i => ?_⟩
  rw [h, h, hjk]
  field_simp [ne_of_gt (hs k)]
  ring

theorem NP2.of_SP {A B : Mat} (hAB : SP A B) (hB : NP2 B) : NP2 A := by
  obtain ⟨s, hs, p, q, h⟩ := hAB
  obtain ⟨j₁, k₁, j₂, k₂, h1, h2, a, b, c, d⟩ := hB
  refine ⟨p.symm j₁, p.symm k₁, p.symm j₂, p.symm k₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact NegPair.of_SP hs h (by simpa only [p.apply_symm_apply] using h1)
  · exact NegPair.of_SP hs h (by simpa only [p.apply_symm_apply] using h2)
  · exact fun he => a (p.symm.injective he)
  · exact fun he => b (p.symm.injective he)
  · exact fun he => c (p.symm.injective he)
  · exact fun he => d (p.symm.injective he)

theorem posCount_of_SP {A B : Mat} {s : Fin 6 → ℝ} (hs : ∀ j, 0 < s j)
    {p : Equiv.Perm (Fin 6)} {q : Equiv.Perm (Fin 4)}
    (h : ∀ j i, A j i = s j * B (p j) (q i)) (j : Fin 6) :
    posCount A j = posCount B (p j) := by
  unfold posCount
  have he : (Finset.univ.filter fun i => 0 < A j i) =
      (Finset.univ.filter fun i => 0 < B (p j) i).map q.symm.toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_symm, h]
    exact ⟨fun hh => pos_of_mul_pos_right hh (hs j).le,
      fun hh => mul_pos (hs j) hh⟩
  rw [he, Finset.card_map]

theorem negCount_of_SP {A B : Mat} {s : Fin 6 → ℝ} (hs : ∀ j, 0 < s j)
    {p : Equiv.Perm (Fin 6)} {q : Equiv.Perm (Fin 4)}
    (h : ∀ j i, A j i = s j * B (p j) (q i)) (j : Fin 6) :
    negCount A j = negCount B (p j) := by
  unfold negCount
  have he : (Finset.univ.filter fun i => A j i < 0) =
      (Finset.univ.filter fun i => B (p j) i < 0).map q.symm.toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_symm, h]
    constructor
    · intro hh
      by_contra hn
      push_neg at hn
      exact absurd hh (not_lt.mpr (mul_nonneg (hs j).le hn))
    · intro hh
      exact mul_neg_of_pos_of_neg (hs j) hh
  rw [he, Finset.card_map]

theorem R21.of_SP {A B : Mat} (hAB : SP A B) (hB : R21 B) : R21 A := by
  obtain ⟨s, hs, p, q, h⟩ := hAB
  obtain ⟨j, h1, h2⟩ := hB
  refine ⟨p.symm j, ?_, ?_⟩
  · rw [posCount_of_SP hs h, p.apply_symm_apply, h1]
  · rw [negCount_of_SP hs h, p.apply_symm_apply, h2]

theorem ColProp.of_SP {A B : Mat} (hAB : SP A B) (hB : ColProp B) : ColProp A := by
  obtain ⟨s, hs, p, q, h⟩ := hAB
  exact columns_of_scaled_perm A B hB s hs p q h

/-- If the only negatively proportional pair is `{4,5}`, there is no `NP2`. -/
theorem not_NP2_of_unique {A : Mat}
    (h : ∀ j k, NegPair A j k → (j = 4 ∧ k = 5) ∨ (j = 5 ∧ k = 4)) : ¬ NP2 A := by
  rintro ⟨j₁, k₁, j₂, k₂, h1, h2, a, b, c, d⟩
  rcases h _ _ h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h _ _ h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

/-- The negative-pair coordinate test: in a negative pair, an entry is zero iff the
partner entry is, and nonzero entries have opposite signs. -/
theorem NegPair.coord {A : Mat} {j k : Fin 6} (h : NegPair A j k) (i : Fin 4) :
    (A j i = 0 ↔ A k i = 0) ∧ (0 < A j i → A k i < 0) ∧ (A j i < 0 → 0 < A k i) := by
  obtain ⟨_, c, hc, hjk⟩ := h
  rw [hjk i]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h0
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd h1 (by linarith)
      · exact h1
    · intro h0
      rw [h0, mul_zero]
  · intro hp
    by_contra hn
    push_neg at hn
    have : -c * A k i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hn
    linarith
  · intro hn
    by_contra hp
    push_neg at hp
    have : 0 ≤ -c * A k i := mul_nonneg_of_nonpos_of_nonpos (by linarith) hp
    linarith

end MaxCaterpillar.Fiber.WipSep66
