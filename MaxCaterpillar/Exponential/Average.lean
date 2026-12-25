import MaxCaterpillar.Exponential.Water

open BigOperators
namespace MaxCaterpillar.Exponential
noncomputable section

variable {N : ℕ}

private theorem sum_excess_add_fixed (S : Finset (Fin N)) (r : ℕ)
    (t : Fn N) (hs : S.Nonempty ∨ 0 < r) :
    (∑ i in S, excess S r i t) + (r : ℝ) • fixed S r t =
      if r = 0 then (fun x => relu (t x)) else t := by
  funext x
  have hlevel := level_spec (S := S) (r := r) (x := x) (t := t x) hs
  simp only [Finset.sum_apply, excess, Pi.add_apply, Pi.smul_apply, fixed,
    Pi.neg_apply, smul_eq_mul]
  rw [cost, budget] at hlevel
  by_cases hr : r = 0
  · subst r
    simpa using hlevel
  · simp only [hr, if_false] at hlevel ⊢
    linarith

/-- Recover every water-filling excess, and at positive rate the common
water level, from their sum and pairwise differences. -/
theorem recover (S : Finset (Fin N)) (r : ℕ) (t : Fn N)
    (W : Submodule ℚ (Fn N))
    (ht : t ∈ W)
    (hz : r = 0 → (fun x => relu (t x)) ∈ W)
    (hd : ∀ i ∈ S, ∀ j ∈ S,
      excess S r i t - excess S r j t ∈ W)
    (he : r ≠ 0 → ∀ i ∈ S,
      excess S r i t - fixed S r t ∈ W) :
    (∀ i ∈ S, excess S r i t ∈ W) ∧
      (r ≠ 0 → fixed S r t ∈ W) := by
  classical
  by_cases hr : r = 0
  · subst r
    constructor
    · intro v hv
      let av : Fn N := excess S 0 v t
      have hsum : (∑ i in S, excess S 0 i t) ∈ W := by
        rw [show (∑ i in S, excess S 0 i t) =
            (fun x => relu (t x)) by
          simpa using sum_excess_add_fixed S 0 t (Or.inl ⟨v, hv⟩)]
        exact hz rfl
      have hdiff : (∑ i in S, (excess S 0 i t - av)) ∈ W :=
        W.sum_mem fun i hi => hd i hi v hv
      have hscaled : (S.card : ℚ) • av ∈ W := by
        have heq :
            (∑ i in S, excess S 0 i t) -
                (∑ i in S, (excess S 0 i t - av)) =
              (S.card : ℚ) • av := by
          funext x
          simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, av]
          simp_rw [show ∀ (q : ℚ) (z : ℝ), q • z = (q : ℝ) * z by
            intro q z
            rfl]
          rw [Finset.sum_sub_distrib]
          simp only [Finset.sum_const, nsmul_eq_mul]
          push_cast
          ring
        rw [← heq]
        exact W.sub_mem hsum hdiff
      have hcard : (S.card : ℚ) ≠ 0 := by
        have hc : 0 < S.card := Finset.card_pos.mpr ⟨v, hv⟩
        exact_mod_cast Nat.ne_of_gt hc
      have hinv := W.smul_mem ((S.card : ℚ)⁻¹) hscaled
      rw [← mul_smul, inv_mul_cancel hcard, one_smul] at hinv
      exact hinv
    · simp
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have hsum :
        (∑ i in S, excess S r i t) + (r : ℝ) • fixed S r t ∈ W := by
      rw [sum_excess_add_fixed S r t (Or.inr hrpos), if_neg hr]
      exact ht
    have hdiff :
        (∑ i in S, (excess S r i t - fixed S r t)) ∈ W :=
      W.sum_mem fun i hi => he hr i hi
    have hscaled : ((S.card + r : ℕ) : ℚ) • fixed S r t ∈ W := by
      have heq :
          (∑ i in S, excess S r i t) + (r : ℝ) • fixed S r t -
              (∑ i in S, (excess S r i t - fixed S r t)) =
            ((S.card + r : ℕ) : ℚ) • fixed S r t := by
        funext x
        simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        simp_rw [show ∀ (q : ℚ) (z : ℝ), q • z = (q : ℝ) * z by
          intro q z
          rfl]
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul]
        push_cast
        ring
      rw [← heq]
      exact W.sub_mem hsum hdiff
    have hcoeff : (((S.card + r : ℕ) : ℚ)) ≠ 0 := by
      positivity
    have hfixed := W.smul_mem (((S.card + r : ℕ) : ℚ)⁻¹) hscaled
    rw [← mul_smul, inv_mul_cancel hcoeff, one_smul] at hfixed
    refine ⟨?_, fun _ => hfixed⟩
    intro i hi
    have hdi := he hr i hi
    have := W.add_mem hdi hfixed
    simpa [sub_eq_add_neg, add_assoc] using this

end
end MaxCaterpillar.Exponential
