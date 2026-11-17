import research.sN.wip_counts.z5.Comp5b

/-! # z5 / Cls: kinks of identically vanishing hinge sums

`class_kink_zero` : if a hinge sum of zero-sum rows vanishes identically, then for every nonzero
zero-sum direction `m` the rows parallel to `m` have zero total kink:
`Σ_{nⱼ ∥ m} cⱼ |nⱼ·x| = 0` for all `x`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier

/-- A nonzero zero-sum vector is not parallel to all three matching vectors. -/
lemma exists_matching_not_nu (m : Point 4) (hm : ∑ i, m i = 0) (hm0 : m ≠ 0) :
    ∃ p q r s : Fin 4, p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
      ¬ (m q = m p ∧ m r = -m p ∧ m s = -m p) := by
  have hsum := sum4' 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) m
  rw [hm] at hsum
  by_cases h1 : m 1 = m 0 ∧ m 2 = -m 0 ∧ m 3 = -m 0
  · refine ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
    rintro ⟨e1, e2, e3⟩
    apply hm0
    have h0 : m 0 = 0 := by linarith [h1.1, h1.2.1]
    have c4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    funext i
    rcases c4 i with rfl | rfl | rfl | rfl
    · exact h0
    · show m 1 = 0; linarith [h1.1]
    · show m 2 = 0; linarith [h1.2.1]
    · show m 3 = 0; linarith [h1.2.2]
  · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, h1⟩

open Classical in
/-- **Kinks of an identically vanishing hinge sum.** -/
theorem class_kink_zero {ι : Type*} [DecidableEq ι] (n : ι → Point 4) (c : ι → ℝ)
    (S : Finset ι) (μ : Point 4) (hn : ∀ j, ∑ i, n j i = 0)
    (hzero : ∀ x, shal n c S μ x = 0) (m : Point 4) (hm : ∑ i, m i = 0) (hm0 : m ≠ 0) :
    ∀ x, ∑ j in S.filter (fun j => ∃ κ : ℝ, n j = κ • m), c j * |lin (n j) x| = 0 := by
  classical
  obtain ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, hnot⟩ := exists_matching_not_nu m hm hm0
  obtain ⟨F⟩ := fam_exists p q r s hpq hpr hps hqr hqs hrs m hm hnot
  obtain ⟨u, w, ε0, hε0, hmu, hmw, -, hgen⟩ := fam_generic F hm n hn S
  let P : ι → Prop := fun j => ∃ κ : ℝ, n j = κ • m
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j ∈ S, lin (n j) u ≠ 0 →
      |ε * lin (n j) w| < |lin (n j) u| := by
    refine (Filter.eventually_all_finset S).2 fun j _ => ?_
    by_cases hj : lin (n j) u = 0
    · exact Filter.eventually_of_forall fun ε hne => absurd hj hne
    · exact (eventually_small (lin (n j) w) (abs_pos.2 hj)).mono fun ε hε _ => hε
  obtain ⟨ε, hsm, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hεpos' : (0 : ℝ) < ε := hεpos
  have z0 := hzero u
  have z1 := hzero (u + ε • w)
  have z2 := hzero (u + (-ε) • w)
  unfold shal at z0 z1 z2
  simp only [lin_add_right, lin_smul_right, neg_mul] at z0 z1 z2
  have hsd : ∑ j in S, c j * (relu (lin (n j) u + ε * lin (n j) w) +
      relu (lin (n j) u + -(ε * lin (n j) w)) - 2 * relu (lin (n j) u)) = 0 := by
    have e : ∑ j in S, c j * (relu (lin (n j) u + ε * lin (n j) w) +
        relu (lin (n j) u + -(ε * lin (n j) w)) - 2 * relu (lin (n j) u)) =
        (∑ j in S, c j * relu (lin (n j) u + ε * lin (n j) w)) +
        (∑ j in S, c j * relu (lin (n j) u + -(ε * lin (n j) w))) -
        2 * ∑ j in S, c j * relu (lin (n j) u) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    linarith
  have hsd2 : ∑ j in S, c j * (relu (lin (n j) u + ε * lin (n j) w) +
      relu (lin (n j) u + -(ε * lin (n j) w)) - 2 * relu (lin (n j) u)) =
      ε * ∑ j in S.filter P, c j * |lin (n j) w| := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    split_ifs with hP
    · obtain ⟨κ, hκ⟩ := hP
      have hu0 : lin (n j) u = 0 := by rw [hκ, lin_smul_left, hmu, mul_zero]
      rw [hu0, zero_add, zero_add, relu_of_nonpos le_rfl, mul_zero, sub_zero,
        relu_add_relu_neg', abs_mul, abs_of_pos hεpos']
      ring
    · have hu0 : lin (n j) u ≠ 0 := fun h0 => hP (hgen j hj h0)
      have hs := hsm j hj hu0
      have e1 := relu_sd_zero hs
      rw [← sub_eq_add_neg, e1, sub_self, mul_zero]
  have hcls : ∑ j in S.filter P, c j * |lin (n j) w| = 0 := by
    rw [hsd2] at hsd
    rcases mul_eq_zero.1 hsd with h0 | h0
    · exact absurd h0 hεpos'.ne'
    · exact h0
  intro x
  have key : (∑ j in S.filter P, c j * |lin (n j) x|) * |lin m w| =
      (∑ j in S.filter P, c j * |lin (n j) w|) * |lin m x| := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨κ, hκ⟩ := (Finset.mem_filter.1 hj).2
    rw [hκ, lin_smul_left, lin_smul_left, abs_mul, abs_mul]
    ring
  rw [hcls, zero_mul] at key
  rcases mul_eq_zero.1 key with h0 | h0
  · exact h0
  · exact absurd (abs_eq_zero.1 h0) hmw

end MaxCaterpillar.Fiber.WipZ5
