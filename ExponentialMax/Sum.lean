module

public import ExponentialMax.Parameters
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section


namespace ExponentialMax
noncomputable section

private theorem powerset_binomial (Q : Finset (Fin N)) (p q : ℝ) :
    (∑ L ∈ Q.powerset, q ^ (Q.card - L.card) * p ^ L.card) =
      (q + p) ^ Q.card := by
  change (∑ L ∈ Q.powerset,
    (fun k => q ^ (Q.card - k) * p ^ k) L.card) = _
  rw [Finset.sum_powerset_apply_card
    (fun k => q ^ (Q.card - k) * p ^ k)]
  rw [add_comm q p]
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro k _
  simp only [nsmul_eq_mul]
  ring

/-- The nonempty subsets give the difference of two powers. -/
theorem sum_bound {N : ℕ} (Q : Finset (Fin N)) (h : Q.card = N) :
    (∑ L ∈ Q.powerset.erase ∅, τ * s * (z⁻¹)^(N - L.card) * (s^2)^L.card) =
      (Real.sqrt 17 - 1) / 8 * (((71 + 17 * Real.sqrt 17) / 16)^N -
        ((109 + 27 * Real.sqrt 17) / 32)^N) := by
  have he : (∅ : Finset (Fin N)) ∈ Q.powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset Q)
  have hsum := Finset.sum_erase_add Q.powerset
    (fun L => (z⁻¹) ^ (Q.card - L.card) * (s^2) ^ L.card) he
  rw [powerset_binomial, h] at hsum
  simp only [Finset.card_empty, Nat.sub_zero, pow_zero, mul_one] at hsum
  have hroot := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)
  have hs : s = (7 + Real.sqrt 17) / 8 := by
    unfold s τ
    apply inv_eq_of_mul_eq_one_right
    nlinarith
  have hz : z⁻¹ = (109 + 27 * Real.sqrt 17) / 32 := by
    have h₁ : z⁻¹ = s^2 / τ := by
      rw [← z_eq, mul_comm z, ← div_div, div_self (pow_ne_zero _ s_pos.ne'), one_div]
    have hτ : τ ≠ 0 := tau_pos.ne'
    rw [h₁, hs]
    field_simp [hτ]
    unfold τ
    nlinarith
  have hC : τ * s = (Real.sqrt 17 - 1) / 8 := by linarith [s_eq]
  have hB : z⁻¹ + s^2 = (71 + 17 * Real.sqrt 17) / 16 := by
    rw [hz, hs]
    nlinarith
  simp_rw [mul_assoc (τ*s)]
  rw [← Finset.mul_sum, eq_sub_of_add_eq hsum, hB, hz, hC]

end
end ExponentialMax
