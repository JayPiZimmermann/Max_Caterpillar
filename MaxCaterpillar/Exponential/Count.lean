import MaxCaterpillar.Exponential.Enumerate
import MaxCaterpillar.Exponential.Coefficients

namespace MaxCaterpillar.Exponential
noncomputable section
open Polynomial

private theorem count_le (m r : ℕ) (l : List Code) :
    ((l.filter (fun a => a.size = m ∧ a.marks = r)).length : ℝ) * z^m ≤
      (Poly.totalWeight l).coeff r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons, Poly.totalWeight_cons, coeff_add]
    split
    · rename_i h
      have hh : a.size = m ∧ a.marks = r := by simpa using h
      rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm, Poly.wt,
        hh.1, hh.2, coeff_C_mul, coeff_X_pow_self, mul_one]
      exact add_le_add_left ih _
    · exact ih.trans (le_add_of_nonneg_left (Poly.wt_nonneg a r))

/-- Each tree contributes one power of z per ordinary label and one
power of the indeterminate per mark. Extracting a single coefficient
counts just the forests needed at this rate. -/
theorem forest_bound (m r : ℕ) (hr : 0 < r) :
    ∃ K : Finset Code,
      (∀ a, Valid .forest a → a.size = m → a.marks = r → a ∈ K) ∧
      (K.card : ℝ) ≤ τ * s * (z⁻¹)^m * (s^2)^r := by
  let d := 2*m+r+1
  let l := (forests d).filter (fun a => a.size = m ∧ a.marks = r)
  refine ⟨l.toFinset, ?_, ?_⟩
  · intro a ha hm hk
    apply List.mem_toFinset.mpr
    exact List.mem_filter.mpr ⟨mem_forests ha (by simp [d,hm,hk]), by simp [hm,hk]⟩
  · have hcard : (l.toFinset.card : ℝ) ≤ l.length := by
      exact_mod_cast List.toFinset_card_le l
    have hc : (l.length : ℝ) * z^m ≤ τ * s * (s^2)^r :=
      (count_le m r (forests d)).trans (Poly.forest_coeff d r hr)
    refine hcard.trans ?_
    rw [mul_right_comm, inv_pow, ← div_eq_mul_inv]
    exact (le_div_iff (pow_pos z_pos m)).mpr hc

end
end MaxCaterpillar.Exponential
