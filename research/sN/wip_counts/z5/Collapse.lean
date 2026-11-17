import research.sN.wip_counts.z5.Path5

/-! # z5 / Collapse: the collapse path

`collapse_component` : the network is joined to `colN 0`, in which the base neurons read only
rows supported on `{r, s}` and the comparison neuron is unchanged.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators Classical MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 MaxCaterpillar.Fiber.WipNormal73z2

lemma relu_mul_pos' {t : ℝ} (ht : 0 ≤ t) (u : ℝ) : relu (t * u) = t * relu u := by
  rcases lt_or_eq_of_le ht with h | h
  · exact relu_mul_pos h u
  · rw [← h, zero_mul, zero_mul, relu_of_nonpos le_rfl]

section Rows

variable {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
  (hqs : q ≠ s) (hrs : r ≠ s) (ν3 : Point 4)

lemma coord_comb2 (l1 l2 : ℝ) (k : Fin 4) :
    (l1 • (unitVec p - unitVec q) + l2 • ν3 : Point 4) k =
      l1 * ((if k = p then 1 else 0) - (if k = q then 1 else 0)) + l2 * ν3 k := by
  simp [unitVec]

lemma Tt_E (hν : ∑ i, ν3 i = 0) (hα : ν3 p + ν3 q ≠ 0) (t : ℝ) (l1 l2 : ℝ) :
    Tt p q r s ν3 t (l1 • (unitVec p - unitVec q) + l2 • ν3) =
      t • (l1 • (unitVec p - unitVec q) + l2 • ν3) := by
  have hs := sum4' p q r s hpq hpr hps hqr hqs hrs ν3
  rw [hν] at hs
  have ep : (l1 • (unitVec p - unitVec q) + l2 • ν3 : Point 4) p = l1 + l2 * ν3 p := by
    rw [coord_comb2]; simp [hpq]
  have eq : (l1 • (unitVec p - unitVec q) + l2 • ν3 : Point 4) q = -l1 + l2 * ν3 q := by
    rw [coord_comb2]; simp [hpq.symm]
  have er : (l1 • (unitVec p - unitVec q) + l2 • ν3 : Point 4) r = l2 * ν3 r := by
    rw [coord_comb2]; simp [hpr.symm, hqr.symm]
  have es : (l1 • (unitVec p - unitVec q) + l2 • ν3 : Point 4) s = l2 * ν3 s := by
    rw [coord_comb2]; simp [hps.symm, hqs.symm]
  have hs' : ν3 s = -(ν3 p + ν3 q) - ν3 r := by linarith
  funext k
  rcases cover4 p q r s hpq hpr hps hqr hqs hrs k with h | h | h | h <;> rw [h]
  · rw [Tt, pt_a, Pi.smul_apply, smul_eq_mul]
  · rw [Tt, pt_b _ _ _ hpq, Pi.smul_apply, smul_eq_mul]
  · rw [Tt, pt_c _ _ _ hpr hqr, Pi.smul_apply, smul_eq_mul, ep, eq, er, dlt, gam]
    field_simp
    ring
  · rw [Tt, pt_d _ _ _ _ hps hqs hrs, Pi.smul_apply, smul_eq_mul, ep, eq, es, dlt, gam, hs']
    field_simp
    ring

lemma Tt_rs (t κ : ℝ) :
    Tt p q r s ν3 t (κ • (unitVec r - unitVec s)) = κ • (unitVec r - unitVec s) := by
  have ep : (κ • (unitVec r - unitVec s) : Point 4) p = 0 := by simp [unitVec, hpr, hps]
  have eq : (κ • (unitVec r - unitVec s) : Point 4) q = 0 := by simp [unitVec, hqr, hqs]
  funext k
  rcases cover4 p q r s hpq hpr hps hqr hqs hrs k with h | h | h | h <;> rw [h]
  · rw [Tt, pt_a, ep, mul_zero]
  · rw [Tt, pt_b _ _ _ hpq, eq, mul_zero]
  · rw [Tt, pt_c _ _ _ hpr hqr, ep, eq]; ring
  · rw [Tt, pt_d _ _ _ _ hps hqs hrs, ep, eq]; ring

lemma Tt_one (A : Point 4) : Tt p q r s ν3 1 A = A := by
  funext k
  rcases cover4 p q r s hpq hpr hps hqr hqs hrs k with h | h | h | h <;> rw [h]
  · rw [Tt, pt_a, one_mul]
  · rw [Tt, pt_b _ _ _ hpq, one_mul]
  · rw [Tt, pt_c _ _ _ hpr hqr, dlt]; ring
  · rw [Tt, pt_d _ _ _ _ hps hqs hrs, dlt]; ring

lemma Nt_r (t : ℝ) (x : Point 4) : Nt p q r s ν3 t x r = x r := by
  rw [Nt, pt_c _ _ _ hpr hqr]

lemma Nt_s (t : ℝ) (x : Point 4) : Nt p q r s ν3 t x s = x s := by
  rw [Nt, pt_d _ _ _ _ hps hqs hrs]

lemma continuous_pt4 {f1 f2 f3 f4 : ℝ → ℝ} (h1 : Continuous f1) (h2 : Continuous f2)
    (h3 : Continuous f3) (h4 : Continuous f4) :
    Continuous fun t => (pt p q r (f1 t) (f2 t) (f3 t) (f4 t) : Point 4) := by
  refine continuous_pi fun k => ?_
  simp only [pt]
  split_ifs
  · exact h1
  · exact h2
  · exact h3
  · exact h4

lemma continuous_Tt (A : Point 4) : Continuous fun t => Tt p q r s ν3 t A := by
  unfold Tt dlt
  refine continuous_pt4 ?_ ?_ ?_ ?_
  · exact continuous_id.mul continuous_const
  · exact continuous_id.mul continuous_const
  · exact continuous_const.add (continuous_const.mul
      ((continuous_id.sub continuous_const).mul continuous_const))
  · exact continuous_const.add (continuous_const.mul ((continuous_const.sub continuous_id).sub
      ((continuous_id.sub continuous_const).mul continuous_const)))

end Rows

variable {nt : ZNet 4 7 3}

/-- The rows read by the comparison neuron in the plane `span(e_p - e_q, ν₃)`. -/
def IsE (nt : ZNet 4 7 3) (c : Fin 3) (p q : Fin 4) (ν3 : Point 4) (j : Fin 7) : Prop :=
  nt.W c j ≠ 0 ∧ ∃ l1 l2 : ℝ, nt.A j = l1 • (unitVec p - unitVec q) + l2 • ν3

/-- **The collapse.** -/
noncomputable def colN (nt : ZNet 4 7 3) (c : Fin 3) (p q r s : Fin 4) (ν3 : Point 4)
    (t : ℝ) : ZNet 4 7 3 :=
  ⟨fun j => if IsE nt c p q ν3 j then nt.A j else Tt p q r s ν3 t (nt.A j),
   fun k j => if k ≠ c ∧ IsE nt c p q ν3 j then t * nt.W k j else nt.W k j,
   nt.d⟩

variable (D : Z5Data nt)

section Exact

variable {c : Fin 3} {p q r s : Fin 4} (C : CompData nt D c p q r s) {ν3 : Point 4}
  (hν : ∑ i, ν3 i = 0) (hα : ν3 p + ν3 q ≠ 0)
  (hrows : ∀ j, nt.W c j ≠ 0 →
    (∃ l1 l2 : ℝ, nt.A j = l1 • (unitVec p - unitVec q) + l2 • ν3) ∨
    (∃ κ : ℝ, nt.A j = κ • (unitVec r - unitVec s)))

lemma colN_preact_c (t : ℝ) (x : Point 4) :
    preact (colN nt c p q r s ν3 t) c x = preact nt c x := by
  unfold preact
  refine Finset.sum_congr rfl fun j _ => ?_
  show (if c ≠ c ∧ IsE nt c p q ν3 j then t * nt.W c j else nt.W c j) *
    relu (lin (if IsE nt c p q ν3 j then nt.A j else Tt p q r s ν3 t (nt.A j)) x) = _
  rw [if_neg (by tauto)]
  by_cases hW : nt.W c j = 0
  · rw [hW, zero_mul, zero_mul]
  by_cases hE : IsE nt c p q ν3 j
  · rw [if_pos hE]
  · rw [if_neg hE]
    rcases hrows j hW with h1 | ⟨κ, hκ⟩
    · exact absurd ⟨hW, h1⟩ hE
    · rw [hκ, Tt_rs C.hpq C.hpr C.hps C.hqr C.hqs C.hrs]

lemma colN_preact_base (t : ℝ) (ht : 0 ≤ t) (k : Fin 3) (hk : k ≠ c) (x : Point 4) :
    preact (colN nt c p q r s ν3 t) k x = preact nt k (Nt p q r s ν3 t x) := by
  unfold preact
  refine Finset.sum_congr rfl fun j _ => ?_
  show (if k ≠ c ∧ IsE nt c p q ν3 j then t * nt.W k j else nt.W k j) *
    relu (lin (if IsE nt c p q ν3 j then nt.A j else Tt p q r s ν3 t (nt.A j)) x) = _
  rw [← lin_Tt ν3 C.hpq C.hpr C.hps C.hqr C.hqs C.hrs]
  by_cases hE : IsE nt c p q ν3 j
  · rw [if_pos ⟨hk, hE⟩, if_pos hE]
    obtain ⟨-, l1, l2, hA⟩ := hE
    rw [hA, Tt_E C.hpq C.hpr C.hps C.hqr C.hqs C.hrs ν3 hν hα, lin_smul_left, relu_mul_pos' ht]
    ring
  · rw [if_neg (fun h => hE h.2), if_neg hE]

end Exact

end MaxCaterpillar.Fiber.WipZ5
