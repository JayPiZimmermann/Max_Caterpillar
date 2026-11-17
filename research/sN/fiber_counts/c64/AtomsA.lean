import research.sN.fiber_counts.c64.TwoAtoms

/-! # Two-neuron moves: merging parallel neurons and removing a switching offset -/
set_option autoImplicit false
noncomputable section
namespace MaxCaterpillar.Fiber.C64
open BigOperators Frontier Function
open MaxCaterpillar.Fiber.Count65.Paired

variable {m : ℕ}

lemma sum_two_rest (k1 k2 : Fin m) (hne : k1 ≠ k2) (g : Fin m → ℝ) :
    ∑ k, g k = g k1 + g k2 + ∑ k in (Finset.univ.erase k1).erase k2, g k := by
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ k1),
    ← Finset.add_sum_erase (Finset.univ.erase k1) g
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
  ring

/-- A segment changing only two neurons is exact if the sum of the two is unchanged. -/
lemma conn_two (U : Fin 2 → Fin 2 → ℝ) (W W' : Fin m → Feat) (w w' : Fin m → ℝ)
    (hex : ExactK U W w) (k1 k2 : Fin m) (hne : k1 ≠ k2)
    (hother : ∀ k, k ≠ k1 → k ≠ k2 → W' k = W k ∧ w' k = w k)
    (hpair : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ φ, InK φ →
      (w k1 + t * (w' k1 - w k1)) *
          relu (dot (W k1) φ + t * (dot (W' k1) φ - dot (W k1) φ)) +
        (w k2 + t * (w' k2 - w k2)) *
          relu (dot (W k2) φ + t * (dot (W' k2) φ - dot (W k2) φ)) =
      w k1 * relu (dot (W k1) φ) + w k2 * relu (dot (W k2) φ)) :
    Conn U (W, w) (W', w') := by
  apply conn_seg
  intro t h0 h1 φ hφ
  rw [← hex φ hφ]
  unfold KSum
  rw [sum_two_rest k1 k2 hne, sum_two_rest k1 k2 hne (fun k => w k * relu (dot (W k) φ))]
  have hrest : ∑ k in (Finset.univ.erase k1).erase k2, (w k + t * (w' k - w k)) *
        relu (dot (W k) φ + t * (dot (W' k) φ - dot (W k) φ)) =
      ∑ k in (Finset.univ.erase k1).erase k2, w k * relu (dot (W k) φ) := by
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hk2, hk1'⟩ := Finset.mem_erase.mp hk
    have hk1 := (Finset.mem_erase.mp hk1').1
    obtain ⟨eW, ew⟩ := hother k hk1 hk2
    rw [eW, ew]
    have e1 : w k + t * (w k - w k) = w k := by ring
    have e2 : dot (W k) φ + t * (dot (W k) φ - dot (W k) φ) = dot (W k) φ := by ring
    rw [e1, e2]
  have hp := hpair t h0 h1 φ hφ
  linarith

/-- A neuron positively parallel to another one can be merged into it. -/
lemma conn_merge (U : Fin 2 → Fin 2 → ℝ) (W : Fin m → Feat) (w : Fin m → ℝ)
    (hex : ExactK U W w) (k1 k2 : Fin m) (hne : k1 ≠ k2) (c : ℝ) (hc : 0 < c)
    (h : W k2 = c • W k1) :
    Conn U (W, w) (W, update (update w k1 (w k1 + c * w k2)) k2 0) := by
  apply conn_two U W W w _ hex k1 k2 hne
  · intro k h1 h2
    exact ⟨rfl, by rw [update_noteq h2, update_noteq h1]⟩
  · intro t _ _ φ _
    have e1 : update (update w k1 (w k1 + c * w k2)) k2 0 k1 = w k1 + c * w k2 := by
      rw [update_noteq hne, update_same]
    have e2 : update (update w k1 (w k1 + c * w k2)) k2 0 k2 = 0 := update_same _ _ _
    have e3 : ∀ z : ℝ, z + t * (z - z) = z := fun z => by ring
    rw [e1, e2, e3, e3, h, dot_smul, relu_mul_pos hc]
    ring

lemma pair_cancel (w1 w2 α1 α2 z : ℝ) (h12 : 0 < α1 * α2) (hw1 : w1 * |α1| = 1)
    (hw2 : w2 * |α2| = -1) : w1 * relu (α1 * z) + w2 * relu (α2 * z) = 0 := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h12 with ⟨a, b⟩ | ⟨a, b⟩
  · rw [abs_of_pos a] at hw1
    rw [abs_of_pos b] at hw2
    rw [relu_mul_pos a, relu_mul_pos b]
    linear_combination (relu z) * hw1 + (relu z) * hw2
  · rw [abs_of_neg a] at hw1
    rw [abs_of_neg b] at hw2
    have e1 : α1 * z = (-α1) * (-z) := by ring
    have e2 : α2 * z = (-α2) * (-z) := by ring
    rw [e1, e2, relu_mul_pos (neg_pos.mpr a), relu_mul_pos (neg_pos.mpr b)]
    linear_combination (relu (-z)) * hw1 + (relu (-z)) * hw2

lemma switch_real (t w1 w2 α1 α2 x o0 o1 : ℝ) (h12 : 0 < α1 * α2) (hw1 : w1 * |α1| = 1)
    (hw2 : w2 * |α2| = -1) (ho : o0 * o1 = 0) :
    (w1 + t * (w1 - w1)) * relu (α1 * (x - o1) + t * (α1 * x - α1 * (x - o1))) +
      (w2 + t * (w2 - w2)) * relu (α2 * (x - (o0 + o1)) +
        t * ((α2 * (x - (o0 + o1)) + α2 / α1 * (α1 * x - α1 * (x - o1))) -
          α2 * (x - (o0 + o1)))) =
    w1 * relu (α1 * (x - o1)) + w2 * relu (α2 * (x - (o0 + o1))) := by
  have hα1 : α1 ≠ 0 := left_ne_zero_of_mul h12.ne'
  have ew1 : w1 + t * (w1 - w1) = w1 := by ring
  have ew2 : w2 + t * (w2 - w2) = w2 := by ring
  have hd : α2 / α1 * α1 = α2 := div_mul_cancel _ hα1
  rw [ew1, ew2]
  rcases mul_eq_zero.mp ho with h | h
  · subst h
    have e1 : α1 * (x - o1) + t * (α1 * x - α1 * (x - o1)) = α1 * (x - (1 - t) * o1) := by
      ring
    have e2 : α2 * (x - (0 + o1)) +
        t * ((α2 * (x - (0 + o1)) + α2 / α1 * (α1 * x - α1 * (x - o1))) -
          α2 * (x - (0 + o1))) = α2 * (x - (1 - t) * o1) := by
      linear_combination (t * o1) * hd
    have e3 : α2 * (x - (0 + o1)) = α2 * (x - o1) := by ring
    rw [e1, e2, e3, pair_cancel w1 w2 α1 α2 _ h12 hw1 hw2,
      pair_cancel w1 w2 α1 α2 _ h12 hw1 hw2]
  · subst h
    have e1 : α1 * (x - 0) + t * (α1 * x - α1 * (x - 0)) = α1 * (x - 0) := by ring
    have e2 : α2 * (x - (o0 + 0)) +
        t * ((α2 * (x - (o0 + 0)) + α2 / α1 * (α1 * x - α1 * (x - 0))) -
          α2 * (x - (o0 + 0))) = α2 * (x - (o0 + 0)) := by
      ring
    rw [e1, e2]

lemma dot_comb (l l' l'' : Feat) (s a : ℝ) (φ : Feat) :
    dot (fun c => l c + s * (a * l' c - l'' c)) φ =
      dot l φ + s * (a * dot l' φ - dot l'' φ) := by
  unfold dot
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- In a switching triple, the offset of the neuron `k1` can be removed when `k1` and the
negative-jump neuron `k2` have the same orientation. -/
lemma conn_switch (U : Fin 2 → Fin 2 → ℝ) (W : Fin m → Feat) (w : Fin m → ℝ)
    (hex : ExactK U W w) (k1 k2 : Fin m) (hne : k1 ≠ k2) (α1 α2 : ℝ) (h12 : 0 < α1 * α2)
    (hw1 : w k1 * |α1| = 1) (hw2 : w k2 * |α2| = -1)
    (hoff : ∀ φ, InK φ → ∃ o0 o1 : ℝ, o0 * o1 = 0 ∧
      dot (W k1) φ = α1 * (dot (comparisonRow U) φ - o1) ∧
      dot (W k2) φ = α2 * (dot (comparisonRow U) φ - (o0 + o1))) :
    Conn U (W, w) (update (update W k1 (α1 • comparisonRow U)) k2
      (fun c => W k2 c + α2 / α1 * (α1 * comparisonRow U c - W k1 c)), w) := by
  apply conn_two U W _ w w hex k1 k2 hne
  · intro k h1 h2
    exact ⟨by rw [update_noteq h2, update_noteq h1], rfl⟩
  · intro t _ _ φ hφ
    obtain ⟨o0, o1, ho, d1, d2⟩ := hoff φ hφ
    have e1 : update (update W k1 (α1 • comparisonRow U)) k2
        (fun c => W k2 c + α2 / α1 * (α1 * comparisonRow U c - W k1 c)) k1 =
        α1 • comparisonRow U := by
      rw [update_noteq hne, update_same]
    have e2 : update (update W k1 (α1 • comparisonRow U)) k2
        (fun c => W k2 c + α2 / α1 * (α1 * comparisonRow U c - W k1 c)) k2 =
        (fun c => W k2 c + α2 / α1 * (α1 * comparisonRow U c - W k1 c)) := update_same _ _ _
    rw [e1, e2, dot_smul, dot_comb, d1, d2]
    exact switch_real t (w k1) (w k2) α1 α2 _ o0 o1 h12 hw1 hw2 ho

lemma sum_four_distinct (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (f : Fin 4 → ℝ) :
    ∑ k, f k = f a + f b + f c + f d := by
  have hinj : Function.Injective (![a, b, c, d] : Fin 4 → Fin 4) := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | exact absurd h hab | exact absurd h.symm hab
        | exact absurd h hac | exact absurd h.symm hac
        | exact absurd h had | exact absurd h.symm had
        | exact absurd h hbc | exact absurd h.symm hbc
        | exact absurd h hbd | exact absurd h.symm hbd
        | exact absurd h hcd | exact absurd h.symm hcd
  have hbij := Finite.injective_iff_bijective.mp hinj
  rw [← (Equiv.ofBijective _ hbij).sum_comp f, Fin.sum_univ_four]
  rfl

lemma exists_perm2 (p n : Fin 4) (h : p ≠ n) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = p ∧ σ 1 = n := by
  have hq : (0 : Fin 4) ≠ (Equiv.swap 0 p).symm n := by
    intro hh
    have := congrArg (Equiv.swap 0 p) hh
    rw [Equiv.apply_symm_apply, Equiv.swap_apply_left] at this
    exact h this
  refine ⟨(Equiv.swap 1 ((Equiv.swap 0 p).symm n)).trans (Equiv.swap 0 p), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hq,
      Equiv.swap_apply_left]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]

#print axioms conn_switch
#print axioms conn_merge
end MaxCaterpillar.Fiber.C64
