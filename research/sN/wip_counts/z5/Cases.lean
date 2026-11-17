import research.sN.wip_counts.z5.BasePath2
import research.sN.fiber_padding.strong.Strong

/-! # z5 / Cases: the collapsed network

Facts on `N₀ = colN nt c p q r s ν₃ 0`: its rows (`n0_A_E`, `n0_A_nE`, `T0_form`,
`T0_zero_sum`), weights (`n0_W_E`, `n0_W_c`, `n0_W_nE`), the base identity (`n0_base`), the
comparison coefficients (`K3_facts`), and the exit through two nonnegatively proportional rows
(`exit_prop`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators Classical MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 MaxCaterpillar.Fiber.WipNormal73z2
open MaxCaterpillar.Fiber.Padding

/-- **Exit through two nonnegatively proportional rows.** -/
theorem exit_prop (Q : ZNet 4 7 3) (hex : ∀ x, Q.eval x = Maximum 4 x) {j j' : Fin 7}
    (hjj : j ≠ j') {t : ℝ} (ht : 0 ≤ t) (h : Q.A j' = t • Q.A j) :
    (ConnectedComponents.mk (quotientMk (zfib Q hex)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk WipPlanar73.ref73) := by
  have hp : Strong.FirstProportional (zfib Q hex).val j j' :=
    ⟨hjj, t, ht, fun i => by
      show Q.A j' i = t * Q.A j i
      rw [h]; rfl, by
      show (0 : Fin 7 → ℝ) j' = t * (0 : Fin 7 → ℝ) j
      simp⟩
  have hl : Strong.HasListedDegeneracy (zfib Q hex).val := Or.inr (Or.inl ⟨j, j', hp⟩)
  obtain ⟨net1, hj1, hrem⟩ := Strong.exists_joined_hasRemovableNeuron (zfib Q hex)
    hl.hasMergeableOrRedundantNeuron
  have href : WipPlanar73.ref73 = WipPlanar73.C73.padFiber 1 WipPlanar73.C73.sgn63 := rfl
  rw [quotient_component_eq_of_joined hj1, href]
  exact WipPlanar73.C73.max4_7_3_removable_component net1 hrem

section Rows

variable {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
  (hqs : q ≠ s) (hrs : r ≠ s) (ν3 : Point 4)

lemma T0_form (A : Point 4) :
    Tt p q r s ν3 0 A = (A r + (A p + A q) * dlt p q r ν3 0) • unitVec r +
      (A s + (A p + A q) * (1 - 0 - dlt p q r ν3 0)) • unitVec s := by
  funext k
  rcases cover4 p q r s hpq hpr hps hqr hqs hrs k with h | h | h | h <;> rw [h]
  · rw [Tt, pt_a]; simp [unitVec, hpr, hps]
  · rw [Tt, pt_b _ _ _ hpq]; simp [unitVec, hqr, hqs]
  · rw [Tt, pt_c _ _ _ hpr hqr]; simp [unitVec, hrs]
  · rw [Tt, pt_d _ _ _ _ hps hqs hrs]; simp [unitVec, hrs.symm]

lemma T0_zero_sum (A : Point 4) (hA : ∑ i, A i = 0) :
    Tt p q r s ν3 0 A = (A r + (A p + A q) * dlt p q r ν3 0) • (unitVec r - unitVec s) := by
  have hs := sum4' p q r s hpq hpr hps hqr hqs hrs A
  rw [hA] at hs
  rw [T0_form hpq hpr hps hqr hqs hrs, smul_sub]
  have e : A s + (A p + A q) * (1 - 0 - dlt p q r ν3 0) =
      -(A r + (A p + A q) * dlt p q r ν3 0) := by linear_combination -hs
  rw [e, neg_smul, sub_eq_add_neg]

lemma T0_smul (κ : ℝ) (A : Point 4) :
    Tt p q r s ν3 0 (κ • A) = κ • Tt p q r s ν3 0 A := by
  funext k
  simp only [Tt, pt, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

end Rows

section N0

variable {nt : ZNet 4 7 3} {c : Fin 3} {p q r s : Fin 4} {ν3 : Point 4}

lemma n0_A_E {j : Fin 7} (hE : IsE nt c p q ν3 j) :
    (colN nt c p q r s ν3 0).A j = nt.A j := by
  show (if IsE nt c p q ν3 j then nt.A j else _) = _
  rw [if_pos hE]

lemma n0_A_nE {j : Fin 7} (hE : ¬ IsE nt c p q ν3 j) :
    (colN nt c p q r s ν3 0).A j = Tt p q r s ν3 0 (nt.A j) := by
  show (if IsE nt c p q ν3 j then _ else Tt p q r s ν3 0 (nt.A j)) = _
  rw [if_neg hE]

lemma n0_W_E {j : Fin 7} (hE : IsE nt c p q ν3 j) {k : Fin 3} (hk : k ≠ c) :
    (colN nt c p q r s ν3 0).W k j = 0 := by
  show (if k ≠ c ∧ IsE nt c p q ν3 j then 0 * nt.W k j else nt.W k j) = 0
  rw [if_pos ⟨hk, hE⟩, zero_mul]

lemma n0_W_c (j : Fin 7) : (colN nt c p q r s ν3 0).W c j = nt.W c j := by
  show (if c ≠ c ∧ IsE nt c p q ν3 j then 0 * nt.W c j else nt.W c j) = _
  rw [if_neg (fun h => h.1 rfl)]

lemma n0_W_nE {j : Fin 7} (hE : ¬ IsE nt c p q ν3 j) (k : Fin 3) :
    (colN nt c p q r s ν3 0).W k j = nt.W k j := by
  show (if k ≠ c ∧ IsE nt c p q ν3 j then 0 * nt.W k j else nt.W k j) = _
  rw [if_neg (fun h => hE h.2)]

lemma n0_d : (colN nt c p q r s ν3 0).d = nt.d := rfl

variable (D : Z5Data nt)

lemma n0_base (h : ∀ x, nt.eval x = Maximum 4 x) {n m : Fin 3} (hnm : n ≠ m) (hnc : n ≠ c)
    (hmc : m ≠ c) (C : CompData nt D c p q r s) (hν : ∑ i, ν3 i = 0) (hα : ν3 p + ν3 q ≠ 0)
    (x : Point 4) :
    (colN nt c p q r s ν3 0).d n * relu (preact (colN nt c p q r s ν3 0) n x) +
      (colN nt c p q r s ν3 0).d m * relu (preact (colN nt c p q r s ν3 0) m x) =
      max (x r) (x s) := by
  rw [colN_preact_base D C hν hα 0 le_rfl n hnc x, colN_preact_base D C hν hα 0 le_rfl m hmc x]
  have hb := base_identity D h hnm hnc hmc C (Nt p q r s ν3 0 x)
  rwa [Nt_r C.hpr C.hqr, Nt_s C.hps C.hqs C.hrs] at hb

lemma not_isE_a (C : CompData nt D c p q r s) : ¬ IsE nt c p q ν3 D.a := fun h => h.1 C.hWa

lemma not_isE_b (C : CompData nt D c p q r s) : ¬ IsE nt c p q ν3 D.b := fun h => h.1 C.hWb

/-- The comparison coefficients on the `ν₃` line. -/
theorem K3_facts (C : CompData nt D c p q r s) (hν : ∑ i, ν3 i = 0) (hα : ν3 p + ν3 q ≠ 0)
    (hrows3 : ∀ j, nt.W c j ≠ 0 → (∃ κ : ℝ, nt.A j = κ • (unitVec p - unitVec q)) ∨
      (∃ κ : ℝ, nt.A j = κ • ν3) ∨ (∃ κ : ℝ, nt.A j = κ • (unitVec r - unitVec s))) :
    K3m nt c p q ν3 = -K3p nt c p q ν3 ∧ K3p nt c p q ν3 ≠ 0 := by
  have hs := sum4' p q r s C.hpq C.hpr C.hps C.hqr C.hqs C.hrs ν3
  rw [hν] at hs
  have l1 : lin (unitVec p - unitVec q) (unitVec p + unitVec q) = 0 := by
    rw [lin_sub_left', lin_unitVec_left, lin_unitVec_left]; simp [unitVec, C.hpq, C.hpq.symm]
  have l2 : lin (unitVec r - unitVec s) (unitVec p + unitVec q) = 0 := by
    rw [lin_sub_left', lin_unitVec_left, lin_unitVec_left]
    simp [unitVec, C.hpr.symm, C.hqr.symm, C.hps.symm, C.hqs.symm]
  have l3 : lin ν3 (unitVec p + unitVec q) = ν3 p + ν3 q := by
    rw [lin_add_right, lin_unitVec, lin_unitVec]
  have l4 : lin (unitVec p - unitVec q) (unitVec r + unitVec s) = 0 := by
    rw [lin_sub_left', lin_unitVec_left, lin_unitVec_left]
    simp [unitVec, C.hpr, C.hps, C.hqr, C.hqs]
  have l5 : lin (unitVec r - unitVec s) (unitVec r + unitVec s) = 0 := by
    rw [lin_sub_left', lin_unitVec_left, lin_unitVec_left]; simp [unitVec, C.hrs, C.hrs.symm]
  have l6 : lin ν3 (unitVec r + unitVec s) = -(ν3 p + ν3 q) := by
    rw [lin_add_right, lin_unitVec, lin_unitVec]; linarith
  have e1 := comp_decomp c p q r s ν3 hrows3 (unitVec p + unitVec q)
  have e2 := comp_decomp c p q r s ν3 hrows3 (unitVec r + unitVec s)
  rw [l1, l2, l3] at e1
  rw [l4, l5, l6, neg_neg] at e2
  simp only [neg_zero, r0, mul_zero, zero_add] at e1 e2
  have f1 := C.hΦ (unitVec p + unitVec q)
  have f2 := C.hΦ (unitVec r + unitVec s)
  have v1 : (unitVec p + unitVec q : Point 4) p = 1 := by simp [unitVec, C.hpq, C.hpq.symm, C.hpr, C.hpr.symm, C.hps, C.hps.symm, C.hqr, C.hqr.symm, C.hqs, C.hqs.symm, C.hrs, C.hrs.symm]
  have v2 : (unitVec p + unitVec q : Point 4) q = 1 := by simp [unitVec, C.hpq, C.hpq.symm, C.hpr, C.hpr.symm, C.hps, C.hps.symm, C.hqr, C.hqr.symm, C.hqs, C.hqs.symm, C.hrs, C.hrs.symm]
  have v3 : (unitVec p + unitVec q : Point 4) r = 0 := by simp [unitVec, C.hpq, C.hpq.symm, C.hpr, C.hpr.symm, C.hps, C.hps.symm, C.hqr, C.hqr.symm, C.hqs, C.hqs.symm, C.hrs, C.hrs.symm]
  have v4 : (unitVec p + unitVec q : Point 4) s = 0 := by simp [unitVec, C.hpq, C.hpq.symm, C.hpr, C.hpr.symm, C.hps, C.hps.symm, C.hqr, C.hqr.symm, C.hqs, C.hqs.symm, C.hrs, C.hrs.symm]
  have w1 : (unitVec r + unitVec s : Point 4) p = 0 := by simp [unitVec, C.hpq, C.hpq.symm, C.hpr, C.hpr.symm, C.hps, C.hps.symm, C.hqr, C.hqr.symm, C.hqs, C.hqs.symm, C.hrs, C.hrs.symm]
  have w2 : (unitVec r + unitVec s : Point 4) q = 0 := by simp [unitVec, C.hpq, C.hpq.symm, C.hpr, C.hpr.symm, C.hps, C.hps.symm, C.hqr, C.hqr.symm, C.hqs, C.hqs.symm, C.hrs, C.hrs.symm]
  have w3 : (unitVec r + unitVec s : Point 4) r = 1 := by simp [unitVec, C.hpq, C.hpq.symm, C.hpr, C.hpr.symm, C.hps, C.hps.symm, C.hqr, C.hqr.symm, C.hqs, C.hqs.symm, C.hrs, C.hrs.symm]
  have w4 : (unitVec r + unitVec s : Point 4) s = 1 := by simp [unitVec, C.hpq, C.hpq.symm, C.hpr, C.hpr.symm, C.hps, C.hps.symm, C.hqr, C.hqr.symm, C.hqs, C.hqs.symm, C.hrs, C.hrs.symm]
  rw [v1, v2, v3, v4, max_self, max_self, e1] at f1
  rw [w1, w2, w3, w4, max_self, max_self, e2] at f2
  have hdc := C.hdc
  have key : nt.d c * (K3p nt c p q ν3 + K3m nt c p q ν3) * |ν3 p + ν3 q| = 0 := by
    rcases le_total 0 (ν3 p + ν3 q) with ha | ha
    · rw [relu_of_nonneg ha, relu_of_nonpos (by linarith)] at f1
      rw [relu_of_nonpos (by linarith), relu_of_nonneg (by linarith)] at f2
      rw [abs_of_nonneg ha]
      linear_combination f1 + f2
    · rw [relu_of_nonpos ha, relu_of_nonneg (by linarith)] at f1
      rw [relu_of_nonneg (by linarith), relu_of_nonpos (by linarith)] at f2
      rw [abs_of_nonpos ha]
      linear_combination f1 + f2
  have hab : |ν3 p + ν3 q| ≠ 0 := (abs_pos.2 hα).ne'
  have hsum : K3p nt c p q ν3 + K3m nt c p q ν3 = 0 := by
    rcases mul_eq_zero.1 key with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 hdc.ne'
      · exact h2
    · exact absurd h1 hab
  refine ⟨by linarith, fun h0 => ?_⟩
  have h0' : K3m nt c p q ν3 = 0 := by linarith
  rw [h0, h0'] at f1
  simp at f1

end N0

end MaxCaterpillar.Fiber.WipZ5
