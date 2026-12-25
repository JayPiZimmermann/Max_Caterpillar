module

public import ExponentialMax.Basic

@[expose] public section

/-!
# Choosing the weight of an ordinary vertex

At vertex weight z, the plain tree and child list weights obey
τ = z s² and s = 1 + τ s. The coefficient bound charges 1/z per
ordinary label and s² per mark. Summing over subsets gives their sum
as the exponential base.
-/

namespace ExponentialMax
noncomputable section

def τ : ℝ := (Real.sqrt 17 - 3) / 4
def s : ℝ := (1 - τ)⁻¹
def z : ℝ := τ * (1 - τ)^2

theorem tau_pos : 0 < τ := by
  unfold τ
  nlinarith [Real.sqrt_nonneg 17, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)]

theorem tau_lt : τ < 1 := by
  unfold τ
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)]

theorem s_pos : 0 < s := inv_pos.mpr (sub_pos.mpr tau_lt)
theorem z_pos : 0 < z := mul_pos tau_pos (pow_pos (sub_pos.mpr tau_lt) _)

theorem s_eq : 1 + τ * s = s := by
  have hn := ne_of_gt (sub_pos.mpr tau_lt)
  unfold s
  field_simp; ring

theorem z_eq : z * s^2 = τ := by
  have hn := ne_of_gt (sub_pos.mpr tau_lt)
  unfold s z
  field_simp

/-- The counting argument at tree weight u gives base
1/(u(1-u)^2) + 1/(1-u)^2. The selected weight minimizes this
expression. No lower bound for arbitrary networks is asserted. -/
theorem counting_base_minimum (u : ℝ) (hu : 0 < u) (hu' : u < 1) :
    (1 + τ) / (τ * (1 - τ)^2) ≤ (1 + u) / (u * (1 - u)^2) := by
  have ha : 2*τ^2 + 3*τ - 1 = 0 := by
    unfold τ
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)]
  have he : (1 + u) * (τ * (1 - τ)^2) - (1 + τ) * (u * (1 - u)^2) =
      (1 + τ) * (u - τ)^2 * (2 - 2*τ - u) := by
    linear_combination ((u - τ) * (1 - τ)) * ha
  have ht : τ < 1/2 := by nlinarith only [tau_pos, ha]
  rw [div_le_div_iff₀ (mul_pos tau_pos (pow_pos (sub_pos.mpr tau_lt) _))
    (mul_pos hu (pow_pos (sub_pos.mpr hu') _)), ← sub_nonneg, he]
  exact mul_nonneg (mul_nonneg (by linarith only [tau_pos]) (sq_nonneg _)) (by linarith only [ht, hu'])

end
end ExponentialMax
