import MaxCaterpillar.Fiber.Count65.FourFeatures

/-! # The four-invariant-row factorization for an arbitrary second width

Verbatim generalizations of `Count65.InvariantReduction` and `Count65.FourFeatures` from
`Network 4 6 5` to `Network 4 6 h₂`.  The proofs only use the generic diagonal-limit
decomposition `ZNet.max_eq_of_single`; the second width never enters.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipSep66

open BigOperators MaxCaterpillar.Frontier

variable {h₂ : ℕ}

/-- The actual zero-sum (translation-invariant) first rows. -/
noncomputable def invRows (net : Network 4 6 h₂) : Finset (Fin 6) :=
  Finset.univ.filter fun j => (∑ i, net.W₁ j i) = 0

/-- Only the translation-invariant first-row features are retained. -/
noncomputable def invState (net : Network 4 6 h₂) (x : Point 4) : Fin 6 → ℝ :=
  net.toZ.rho x

theorem psi_posHomG (net : ZNet 4 6 h₂) (z : Fin 6 → ℝ) {t : ℝ} (ht : 0 < t) :
    net.Psi (t • z) = t * net.Psi z := by
  rw [ZNet.Psi, ZNet.Psi, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hs : (∑ j, net.W k j * (t • z) j) = t * (∑ j, net.W k j * z j) := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs, relu_mul_pos ht]
  unfold pick
  split_ifs <;> ring

lemma psi_zeroG (net : ZNet 4 6 h₂) : net.Psi 0 = 0 := by
  unfold ZNet.Psi
  apply Finset.sum_eq_zero
  intro k _
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, relu, max_self]
  unfold pick
  split_ifs <;> ring

/-- The four-invariant-row stratum has one positive carrier, and the exact
function factors through its invariant state plus one linear readout. -/
theorem four_invariant_factorizationG (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hcard : (Finset.univ.filter fun j => (∑ i, net.W₁ j i) = 0).card = 4) :
    ∃ ell : Point 4, ∃ Phi : (Fin 6 → ℝ) → ℝ,
      (∀ x, Maximum 4 x = lin ell x + Phi (invState net x)) ∧
      Phi 0 = 0 ∧
      (∀ z t, 0 < t → Phi (t • z) = t * Phi z) ∧
      lin ell (diag 1) = 1 := by
  classical
  have hp1 : (Finset.univ.filter fun j => 0 < net.toZ.s j).card = 1 := by
    rcases max4_six_slope_counts net hnet with h | h
    · change (Finset.univ.filter fun j => 0 < ∑ i, net.W₁ j i).card = 1
      omega
    · exact h.1
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hp1
  have hsp : 0 < net.toZ.s p := by
    have hm : p ∈ Finset.univ.filter fun j => 0 < net.toZ.s j := by rw [hp]; simp
    simpa using hm
  have hsingle : ∀ j, 0 < net.toZ.s j → j = p := by
    intro j hj
    have hm : j ∈ Finset.univ.filter fun j => 0 < net.toZ.s j := by simp [hj]
    rw [hp] at hm
    exact Finset.mem_singleton.mp hm
  let κ : ℝ := ∑ k, net.toZ.d k * pick (net.toZ.Tp k) (net.toZ.W k p) 0
  let ell : Point 4 := κ • net.toZ.A p
  have hfactor : ∀ x, Maximum 4 x = lin ell x + net.toZ.Psi (invState net x) := by
    intro x
    have h := net.toZ.max_eq_of_single (net.toZ_eval_of_max hnet) p hsp hsingle x
    simpa only [ell, κ, invState, lin_smul_left] using h
  have hz : invState net (diag 1) = 0 := by
    funext j
    unfold invState ZNet.rho
    split_ifs with hj
    · rw [lin_diag]
      change relu (1 * net.toZ.s j) = 0
      rw [hj]
      norm_num [relu]
    · rfl
  refine ⟨ell, net.toZ.Psi, hfactor, psi_zeroG _, ?_, ?_⟩
  · intro z t ht
    exact psi_posHomG net.toZ z ht
  · have h := hfactor (diag 1)
    rw [Maximum_diag, hz, psi_zeroG, add_zero] at h
    exact h.symm

/-- A concrete four-feature representation, selected from exactly the actual
invariant first rows (generalization of `Count65.four_feature_factorization`). -/
theorem four_feature_factorizationG (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hcard : (invRows net).card = 4) :
    ∃ e : Fin 4 ≃ invRows net,
      ∃ ell : Point 4, ∃ Phi : (Fin 4 → ℝ) → ℝ,
        (∀ x, Maximum 4 x = lin ell x +
          Phi (fun k => relu (lin (net.W₁ (e k).val) x))) ∧
        Phi 0 = 0 ∧
        (∀ z t, 0 < t → Phi (t • z) = t * Phi z) ∧
        (∑ i, ell i) = 1 ∧
        (∀ k, (∑ i, net.W₁ (e k).val i) = 0) ∧
        (∀ i, ∃ k, net.W₁ (e k).val i = 0) ∧
        (∀ w, (∀ k, lin (net.W₁ (e k).val) w = 0) → ∃ t, w = diag t) := by
  classical
  let e : Fin 4 ≃ invRows net := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, hcard])
  obtain ⟨ell, Phi, hfactor, hzero, hhom, hell⟩ :=
    four_invariant_factorizationG net hnet hcard
  let extend : (Fin 4 → ℝ) → (Fin 6 → ℝ) := fun z j =>
    if hj : j ∈ invRows net then z (e.symm ⟨j, hj⟩) else 0
  let Phi4 : (Fin 4 → ℝ) → ℝ := fun z => Phi (extend z)
  have hstate : ∀ x, extend (fun k => relu (lin (net.W₁ (e k).val) x)) =
      invState net x := by
    intro x
    funext j
    by_cases hj : j ∈ invRows net
    · have hs : net.toZ.s j = 0 := by
        simpa only [invRows, Finset.mem_filter, Finset.mem_univ, true_and] using hj
      simp only [extend, dif_pos hj, Equiv.apply_symm_apply, invState, ZNet.rho,
        hs, if_true]
      rfl
    · have hs : net.toZ.s j ≠ 0 := by
        simpa only [invRows, Finset.mem_filter, Finset.mem_univ, true_and] using hj
      simp only [extend, dif_neg hj, invState, ZNet.rho, if_neg hs]
  have hfactor4 : ∀ x, Maximum 4 x = lin ell x +
      Phi4 (fun k => relu (lin (net.W₁ (e k).val) x)) := by
    intro x
    simpa only [Phi4, hstate] using hfactor x
  have hzero4 : Phi4 0 = 0 := by
    change Phi (extend 0) = 0
    have he : extend 0 = 0 := by
      funext j
      simp only [extend, Pi.zero_apply]
      split_ifs <;> rfl
    rw [he, hzero]
  refine ⟨e, ell, Phi4, hfactor4, hzero4, ?_, ?_, ?_, ?_, ?_⟩
  · intro z t ht
    change Phi (extend (t • z)) = t * Phi (extend z)
    have he : extend (t • z) = t • extend z := by
      funext j
      simp only [extend, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [he]
    exact hhom (extend z) t ht
  · simpa only [lin_diag, one_mul] using hell
  · intro k
    exact (Finset.mem_filter.mp (e k).property).2
  · intro i
    obtain ⟨j, hj, hji⟩ := max4_invariant_row_at_top_tie net hnet i
    have hjm : j ∈ invRows net := by simp [invRows, hj]
    refine ⟨e.symm ⟨j, hjm⟩, ?_⟩
    simpa only [Equiv.apply_symm_apply] using hji
  · exact fun w hw => Count65.factorization_kernel_diagonal
      (fun k => net.W₁ (e k).val) ell Phi4 hfactor4 hzero4 w hw

#print axioms four_feature_factorizationG
end MaxCaterpillar.Fiber.WipSep66
