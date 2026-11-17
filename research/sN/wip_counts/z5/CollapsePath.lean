import research.sN.wip_counts.z5.Collapse

/-! # z5 / CollapsePath: exactness of the collapse and the path -/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators Classical MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 MaxCaterpillar.Fiber.WipNormal73z2

variable {nt : ZNet 4 7 3} (D : Z5Data nt)

/-- **Exactness along the collapse.** -/
theorem colN_exact (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3} (hnm : n ≠ m)
    (hnc : n ≠ c) (hmc : m ≠ c) {p q r s : Fin 4} (C : CompData nt D c p q r s)
    {ν3 : Point 4} (hν : ∑ i, ν3 i = 0) (hα : ν3 p + ν3 q ≠ 0)
    (hrows : ∀ j, nt.W c j ≠ 0 →
      (∃ l1 l2 : ℝ, nt.A j = l1 • (unitVec p - unitVec q) + l2 • ν3) ∨
      (∃ κ : ℝ, nt.A j = κ • (unitVec r - unitVec s)))
    (t : ℝ) (ht : 0 ≤ t) : ∀ x, (colN nt c p q r s ν3 t).eval x = Maximum 4 x := by
  intro x
  rw [eval_eq_preact, sum3 _ hnm hnc hmc, colN_preact_base D C hν hα t ht n hnc x,
    colN_preact_base D C hν hα t ht m hmc x, colN_preact_c D C hrows t x]
  have hb := base_identity D h hnm hnc hmc C (Nt p q r s ν3 t x)
  rw [Nt_r C.hpr C.hqr, Nt_s C.hps C.hqs C.hrs] at hb
  have e2 : nt.d c * relu (preact nt c x) = relu (max (x p) (x q) - max (x r) (x s)) := by
    rw [← relu_mul_pos C.hdc, C.hΦ x]
  rw [max_split p q r s C.hpq C.hpr C.hps C.hqr C.hqs C.hrs]
  show nt.d n * relu (preact nt n (Nt p q r s ν3 t x)) +
    nt.d m * relu (preact nt m (Nt p q r s ν3 t x)) + nt.d c * relu (preact nt c x) = _
  linarith

lemma colN_one {c : Fin 3} {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (ν3 : Point 4) : colN nt c p q r s ν3 1 = nt := by
  rcases nt with ⟨A, W, d⟩
  unfold colN
  congr 1
  · funext j
    split_ifs
    · rfl
    · exact Tt_one hpq hpr hps hqr hqs hrs ν3 (A j)
  · funext k j
    split_ifs
    · ring
    · rfl

lemma continuous_colN (c : Fin 3) (p q r s : Fin 4) (ν3 : Point 4) :
    (Continuous fun t => (colN nt c p q r s ν3 t).A) ∧
    (Continuous fun t => (colN nt c p q r s ν3 t).W) ∧
    (Continuous fun t => (colN nt c p q r s ν3 t).d) := by
  refine ⟨continuous_pi fun j => ?_, continuous_pi fun k => continuous_pi fun j => ?_,
    continuous_const⟩
  · show Continuous fun t => if IsE nt c p q ν3 j then nt.A j else Tt p q r s ν3 t (nt.A j)
    split_ifs
    · exact continuous_const
    · exact continuous_Tt ν3 (nt.A j)
  · show Continuous fun t => if k ≠ c ∧ IsE nt c p q ν3 j then t * nt.W k j else nt.W k j
    split_ifs
    · exact continuous_id.mul continuous_const
    · exact continuous_const

/-- **The collapse path.** -/
theorem collapse_component (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3} (hnm : n ≠ m)
    (hnc : n ≠ c) (hmc : m ≠ c) {p q r s : Fin 4} (C : CompData nt D c p q r s)
    {ν3 : Point 4} (hν : ∑ i, ν3 i = 0) (hα : ν3 p + ν3 q ≠ 0)
    (hrows : ∀ j, nt.W c j ≠ 0 →
      (∃ l1 l2 : ℝ, nt.A j = l1 • (unitVec p - unitVec q) + l2 • ν3) ∨
      (∃ κ : ℝ, nt.A j = κ • (unitVec r - unitVec s))) :
    (ConnectedComponents.mk (quotientMk (zfib nt h)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (zfib (colN nt c p q r s ν3 0)
        (colN_exact D h hnm hnc hmc C hν hα hrows 0 le_rfl))) := by
  obtain ⟨hA, hW, hd⟩ := continuous_colN (nt := nt) c p q r s ν3
  have := zpath (fun t => colN nt c p q r s ν3 t) hA hW hd
    (fun t ht _ => colN_exact D h hnm hnc hmc C hν hα hrows t ht)
  rw [this]
  congr 2
  exact (zfib_congr (colN_one D (c := c) C.hpq C.hpr C.hps C.hqr C.hqs C.hrs ν3) _ _).symm

end MaxCaterpillar.Fiber.WipZ5
