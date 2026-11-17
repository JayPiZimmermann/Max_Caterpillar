import MaxCaterpillar.Frontier.FirstWidth

/-! # Necessary conditions

* `max4_seven_rows_pattern` : the sign pattern of the coordinate sums of the seven
  first-hidden-layer rows of an exact Max4 network (any second width).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipNormal73z2.C74

open BigOperators MaxCaterpillar.Frontier

theorem card_nonneg_split {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) :
    (Finset.univ.filter fun j => 0 ≤ s j).card =
      (Finset.univ.filter fun j => 0 < s j).card + (Finset.univ.filter fun j => s j = 0).card := by
  rw [← Finset.card_disjoint_union]
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      rcases h.lt_or_eq with h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1.symm
    · rintro (h | h)
      · exact h.le
      · exact h.ge
  · rw [Finset.disjoint_filter]
    intro j _ h1 h2
    rw [h2] at h1
    exact lt_irrefl 0 h1

theorem card_nonpos_split {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) :
    (Finset.univ.filter fun j => s j ≤ 0).card =
      (Finset.univ.filter fun j => s j < 0).card + (Finset.univ.filter fun j => s j = 0).card := by
  rw [← Finset.card_disjoint_union]
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      rcases h.lt_or_eq with h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
    · rintro (h | h)
      · exact h.le
      · exact h.le
  · rw [Finset.disjoint_filter]
    intro j _ h1 h2
    rw [h2] at h1
    exact lt_irrefl 0 h1

/-- **Coordinate-sum pattern of seven first-hidden-layer rows.** For an exact Max4 network
with seven first-hidden-layer neurons (and any second width, any biases), let `p`, `z`, `n`
be the numbers of rows of `W₁` with positive, zero, negative coordinate sum. Then
`p + z + n = 7`, `p ≥ 1`, `n ≥ 1`, `p + z ≥ 4`, `n + z ≥ 4`, hence `1 ≤ z ≤ 5`, and
`(p, z) ≠ (1, 3)`. -/
theorem max4_seven_rows_pattern {h₂ : ℕ} (net : Network 4 7 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x) :
    ∃ p z n : ℕ,
      p = (Finset.univ.filter fun j : Fin 7 => 0 < ∑ i, net.W₁ j i).card ∧
      z = (Finset.univ.filter fun j : Fin 7 => ∑ i, net.W₁ j i = 0).card ∧
      n = (Finset.univ.filter fun j : Fin 7 => ∑ i, net.W₁ j i < 0).card ∧
      p + z + n = 7 ∧ 1 ≤ p ∧ 1 ≤ n ∧ 4 ≤ p + z ∧ 4 ≤ n + z ∧ 1 ≤ z ∧ z ≤ 5 ∧
      ¬ (p = 1 ∧ z = 3) := by
  have hz := net.toZ_eval_of_max hnet
  have a1 : 4 ≤ (Finset.univ.filter fun j : Fin 7 => 0 ≤ ∑ i, net.W₁ j i).card :=
    net.toZ.card_nonneg hz
  have a2 : 4 ≤ (Finset.univ.filter fun j : Fin 7 => ∑ i, net.W₁ j i ≤ 0).card :=
    net.toZ.card_nonpos hz
  obtain ⟨j, hj⟩ := net.toZ.exists_neg hz
  obtain ⟨j', hj'⟩ := net.toZ.exists_pos hz
  have a3 : 1 ≤ (Finset.univ.filter fun j : Fin 7 => ∑ i, net.W₁ j i < 0).card :=
    Finset.card_pos.2 ⟨j, by simpa using hj⟩
  have a4 : 1 ≤ (Finset.univ.filter fun j : Fin 7 => 0 < ∑ i, net.W₁ j i).card :=
    Finset.card_pos.2 ⟨j', by simpa using hj'⟩
  have b1 := card_filter_split (fun j : Fin 7 => ∑ i, net.W₁ j i)
  have c1 := card_nonneg_split (fun j : Fin 7 => ∑ i, net.W₁ j i)
  have c2 := card_nonpos_split (fun j : Fin 7 => ∑ i, net.W₁ j i)
  rw [Fintype.card_fin] at b1
  have hM : ¬ ((Finset.univ.filter fun j : Fin 7 => 0 < ∑ i, net.W₁ j i).card = 1 ∧
      (Finset.univ.filter fun j : Fin 7 => 0 ≤ ∑ i, net.W₁ j i).card = 4) := fun h =>
    net.toZ.lemmaM le_rfl hz h.1 h.2
  refine ⟨_, _, _, rfl, rfl, rfl, ?_, a4, a3, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · rintro ⟨h1, h2⟩
    apply hM
    refine ⟨h1, ?_⟩
    rw [c1, h1, h2]

end MaxCaterpillar.Fiber.WipNormal73z2.C74
