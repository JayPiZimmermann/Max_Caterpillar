import MaxCaterpillar.Exponential.Poly

/-!
# Coefficient bounds for marked ordered forests

The coefficient of degree `r` counts forests with exactly `r` marks,
after multiplying each ordinary vertex by the positive weight `z`.
The estimates are uniform in the depth cutoff.
-/

open BigOperators Polynomial
namespace MaxCaterpillar.Exponential.Poly
noncomputable section

private def bump (r : ℕ) : ℝ := if r = 0 then 1 else 0

private theorem plain (d : ℕ) :
    ∃ t a : ℝ,
      totalWeight (plainTree d) = C t ∧
      totalWeight (plainArm d) = C a ∧
      0 ≤ t ∧ t ≤ τ ∧ 0 ≤ a ∧ a ≤ s := by
  induction d with
  | zero =>
      exact ⟨0, 1, by simp [plainTree], by simp [plainArm],
        le_rfl, tau_pos.le, zero_le_one, s_eq ▸ le_add_of_nonneg_right
          (mul_nonneg tau_pos.le s_pos.le)⟩
  | succ d ih =>
      obtain ⟨t, a, ht, ha, ht₀, ht₁, ha₀, ha₁⟩ := ih
      refine ⟨z * a^2, 1 + t*a, ?_, ?_,
        mul_nonneg z_pos.le (sq_nonneg a), ?_,
        add_nonneg zero_le_one (mul_nonneg ht₀ ha₀), ?_⟩
      · rw [plainTree_weight_succ, ha, ← map_pow, ← map_mul]
      · rw [plainArm_weight_succ, ht, ha, map_add, map_one, map_mul]
      · have hsq : a^2 ≤ s^2 := by
          have h := mul_nonneg (sub_nonneg.mpr ha₁) (add_nonneg s_pos.le ha₀)
          nlinarith
        calc
          z * a^2 ≤ z * s^2 := mul_le_mul_of_nonneg_left hsq z_pos.le
          _ = τ := z_eq
      · have hmul := mul_le_mul ht₁ ha₁ ha₀ tau_pos.le
        rw [← s_eq]
        exact add_le_add_left hmul 1

private theorem powers_coeff (d r : ℕ) :
    (powers d).coeff r = if r < d then 1 else 0 := by
  induction d with
  | zero => simp [powers]
  | succ d ih =>
      rw [show powers (d+1) = powers d + Polynomial.X^d by
        simp [powers, List.range_succ]]
      rw [coeff_add, ih]
      simp only [coeff_X_pow]
      split_ifs <;> norm_num <;> omega

private theorem powers_coeff_le_one (d r : ℕ) : (powers d).coeff r ≤ 1 := by
  rw [powers_coeff]
  split <;> norm_num

private theorem powers_coeff_nonneg (d r : ℕ) : 0 ≤ (powers d).coeff r := by
  rw [powers_coeff]
  split <;> norm_num

private theorem coeff_mul_nonneg (p q : Polynomial ℝ)
    (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i) (r : ℕ) :
    0 ≤ (p*q).coeff r := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun ij _ => mul_nonneg (hp ij.1) (hq ij.2)

private theorem coeff_mul_powers_le_partial (p : Polynomial ℝ) (d r : ℕ)
    (hp : ∀ i, 0 ≤ p.coeff i) :
    (p * powers d).coeff r ≤ ∑ i in Finset.range (r+1), p.coeff i := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * (powers d).coeff j)]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (hp i) (powers_coeff_le_one d _)

private theorem geometric (n : ℕ) :
    (∑ i in Finset.range n, τ * s^(i+1)) = s^n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have h : τ * s = s - 1 := by linarith [s_eq]
      rw [← mul_assoc τ s (s^n), h]
      ring

private theorem geometric_rev (n : ℕ) :
    (∑ i in Finset.range n, τ * s^(n-i)) = s^n - 1 := by
  calc
    (∑ i in Finset.range n, τ * s^(n-i)) =
        ∑ i in Finset.range n, τ * s^((n-1-i)+1) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i < n := Finset.mem_range.mp hi
      have he : n-i = (n-1-i)+1 := by omega
      rw [he]
    _ = ∑ i in Finset.range n, τ * s^(i+1) :=
      Finset.sum_range_reflect (fun i => τ * s^(i+1)) n
    _ = s^n - 1 := geometric n

private theorem partial_arm (d r : ℕ)
    (ha : ∀ i, (totalWeight (arms d)).coeff i ≤ bump i + τ * s^(i+1)) :
    (totalWeight (arms d) * powers (d+1)).coeff r ≤ s^(r+1) := by
  refine (coeff_mul_powers_le_partial _ _ _ (positive _)).trans ?_
  calc
    ∑ i in Finset.range (r+1), (totalWeight (arms d)).coeff i ≤
        ∑ i in Finset.range (r+1), (bump i + τ * s^(i+1)) :=
      Finset.sum_le_sum fun i _ => ha i
    _ = s^(r+1) := by
      rw [Finset.sum_add_distrib, geometric (r+1)]
      simp [bump]

private theorem estimates (d : ℕ) :
    (∀ r, (totalWeight (trees d)).coeff r ≤ τ * s^r) ∧
    (∀ r, (totalWeight (arms d)).coeff r ≤ bump r + τ * s^(r+1)) := by
  induction d with
  | zero =>
      constructor
      · intro r
        simp only [trees, totalWeight_nil, coeff_zero]
        exact mul_nonneg tau_pos.le (pow_nonneg s_pos.le _)
      · intro r
        by_cases hr : r = 0
        · subst r
          simp [arms, bump]
          exact mul_nonneg tau_pos.le s_pos.le
        · simp [arms, bump, hr, coeff_one]
          exact mul_nonneg tau_pos.le (pow_nonneg s_pos.le _)
  | succ d ih =>
      obtain ⟨ht, ha⟩ := ih
      obtain ⟨t, a, _hpt, hpa, _ht₀, _ht₁, ha₀, ha₁⟩ := plain d
      constructor
      · intro r
        rw [trees_weight_succ, hpa]
        rw [show C z * C a * totalWeight (arms d) * powers (d+1) =
            C (z*a) * (totalWeight (arms d) * powers (d+1)) by
          rw [map_mul]
          ring, coeff_C_mul]
        have hpartial := partial_arm d r ha
        have hza : z * a ≤ z * s :=
          mul_le_mul_of_nonneg_left ha₁ z_pos.le
        have hprod : 0 ≤
            (totalWeight (arms d) * powers (d+1)).coeff r :=
          coeff_mul_nonneg _ _ (positive _) (powers_coeff_nonneg _) _
        calc
          z * a * (totalWeight (arms d) * powers (d + 1)).coeff r ≤
              (z * s) * s^(r+1) :=
            mul_le_mul hza hpartial hprod (mul_nonneg z_pos.le s_pos.le)
          _ = τ * s^r := by
            rw [pow_succ]
            rw [show (z*s)*(s*s^r) = (z*s^2)*s^r by ring, z_eq]
      · intro r
        rw [arms_weight_succ, hpa, coeff_add, coeff_one,
          mul_comm (totalWeight (trees d)) (C a), coeff_C_mul]
        have hm := mul_le_mul_of_nonneg_right (ht r) ha₀
        have hm' : a * (totalWeight (trees d)).coeff r ≤ τ*s^(r+1) := by
          calc
            a * (totalWeight (trees d)).coeff r =
                (totalWeight (trees d)).coeff r * a := by ring
            _ ≤ (τ*s^r)*a := hm
            _ ≤ (τ*s^r)*s :=
              mul_le_mul_of_nonneg_left ha₁
                (mul_nonneg tau_pos.le (pow_nonneg s_pos.le _))
            _ = τ*s^(r+1) := by rw [pow_succ]; ring
        unfold bump
        split <;> exact add_le_add_left hm' _

private theorem forest_estimates (d : ℕ) :
    (totalWeight (forests d)).coeff 0 ≤ s ∧
    ∀ r, 0 < r → (totalWeight (forests d)).coeff r ≤ τ * s^(2*r+1) := by
  induction d with
  | zero =>
      constructor
      · simpa [forests] using (show (1 : ℝ) ≤ s by
          rw [← s_eq]
          exact le_add_of_nonneg_right (mul_nonneg tau_pos.le s_pos.le))
      · intro r hr
        simp [forests, coeff_one, Nat.ne_of_gt hr]
        exact mul_nonneg tau_pos.le (pow_nonneg s_pos.le _)
  | succ d ih =>
      obtain ⟨hf₀, hf⟩ := ih
      obtain ⟨ht, -⟩ := estimates d
      constructor
      · rw [forests_weight_succ, coeff_add, coeff_one, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => (totalWeight (trees d)).coeff i *
              (totalWeight (forests d)).coeff j)]
        simp only [Finset.sum_range_one, Nat.zero_sub, zero_add]
        have htree₀ := ht 0
        have hmul := mul_le_mul htree₀ hf₀ (positive _ 0)
          (mul_nonneg tau_pos.le (pow_nonneg s_pos.le _))
        rw [pow_zero] at htree₀
        simp only [coeff_one, if_pos]
        rw [← s_eq]
        linarith
      · intro r hr
        rw [forests_weight_succ, coeff_add, coeff_one,
          if_neg (Nat.ne_of_gt hr), zero_add, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => (totalWeight (trees d)).coeff i *
              (totalWeight (forests d)).coeff j)]
        have hs0 : 0 ≤ s := s_pos.le
        have hterm : ∀ i ∈ Finset.range (r+1),
            (totalWeight (trees d)).coeff i *
                (totalWeight (forests d)).coeff (r-i) ≤
              if i = r then τ * s^(r+1)
              else τ^2 * s^(2*r-i+1) := by
          intro i hi
          have hir : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          by_cases hir' : i = r
          · subst i
            simp only [if_pos, Nat.sub_self]
            have hm := mul_le_mul (ht r) hf₀ (positive _ 0) (mul_nonneg tau_pos.le (pow_nonneg hs0 _))
            calc
              (totalWeight (trees d)).coeff r *
                  (totalWeight (forests d)).coeff 0 ≤
                  (τ*s^r)*s := hm
              _ = τ*s^(r+1) := by rw [pow_succ]; ring
          · have hsub : 0 < r-i := Nat.sub_pos_of_lt (lt_of_le_of_ne hir hir')
            have hm := mul_le_mul (ht i) (hf (r-i) hsub)
              (positive _ _) (mul_nonneg tau_pos.le (pow_nonneg hs0 _))
            simp only [if_neg hir']
            calc
              (totalWeight (trees d)).coeff i *
                  (totalWeight (forests d)).coeff (r-i) ≤
                  (τ*s^i)*(τ*s^(2*(r-i)+1)) := hm
              _ = τ^2*s^(2*r-i+1) := by
                rw [show 2*r-i+1 = i + (2*(r-i)+1) by omega, pow_add]
                ring
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_range_succ]
        have hprefix :
            (∑ i in Finset.range r,
              if i = r then τ * s^(r+1) else τ^2 * s^(2*r-i+1)) =
              ∑ i in Finset.range r, τ^2 * s^(2*r-i+1) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hi))]
        rw [hprefix, if_pos rfl]
        have hsum :
            (∑ i in Finset.range r, τ^2 * s^(2*r-i+1)) =
              τ * s^(r+1) * (s^r-1) := by
          calc
            (∑ i in Finset.range r, τ^2 * s^(2*r-i+1)) =
                τ * s^(r+1) * (∑ i in Finset.range r, τ * s^(r-i)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              have hir : i ≤ r := Nat.le_of_lt (Finset.mem_range.mp hi)
              rw [show 2*r-i+1 = (r+1)+(r-i) by omega, pow_add]
              ring
            _ = τ * s^(r+1) * (s^r-1) := by rw [geometric_rev]
        rw [hsum]
        apply le_of_eq
        calc
          τ*s^(r+1)*(s^r-1) + τ*s^(r+1) =
              τ*s^(r+1)*s^r := by ring
          _ = τ*s^(2*r+1) := by
            rw [mul_assoc, ← pow_add]
            congr 2
            omega

theorem forest_coeff (d r : ℕ) (hr : 0 < r) :
    (totalWeight (forests d)).coeff r ≤ τ * s * (s^2)^r := by
  have h := (forest_estimates d).2 r hr
  calc
    (totalWeight (forests d)).coeff r ≤ τ * s^(2*r+1) := h
    _ = τ * s * (s^2)^r := by ring

end
end MaxCaterpillar.Exponential.Poly
