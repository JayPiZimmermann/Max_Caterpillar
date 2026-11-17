import research.sN.wip_counts.z5.Struct

/-! # z5 / Struct2: the rows read by the comparison neuron (counting) -/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators Classical MaxCaterpillar MaxCaterpillar.Frontier
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 MaxCaterpillar.Fiber.WipNormal73z2

lemma inj8 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h04 : x0 ≠ x4) (h05 : x0 ≠ x5)
    (h06 : x0 ≠ x6) (h07 : x0 ≠ x7) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h15 : x1 ≠ x5) (h16 : x1 ≠ x6) (h17 : x1 ≠ x7) (h23 : x2 ≠ x3) (h24 : x2 ≠ x4)
    (h25 : x2 ≠ x5) (h26 : x2 ≠ x6) (h27 : x2 ≠ x7) (h34 : x3 ≠ x4) (h35 : x3 ≠ x5)
    (h36 : x3 ≠ x6) (h37 : x3 ≠ x7) (h45 : x4 ≠ x5) (h46 : x4 ≠ x6) (h47 : x4 ≠ x7)
    (h56 : x5 ≠ x6) (h57 : x5 ≠ x7) (h67 : x6 ≠ x7) :
    Function.Injective ![x0, x1, x2, x3, x4, x5, x6, x7] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

lemma no_eight (x0 x1 x2 x3 x4 x5 x6 x7 : Fin 7)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h04 : x0 ≠ x4) (h05 : x0 ≠ x5)
    (h06 : x0 ≠ x6) (h07 : x0 ≠ x7) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h15 : x1 ≠ x5) (h16 : x1 ≠ x6) (h17 : x1 ≠ x7) (h23 : x2 ≠ x3) (h24 : x2 ≠ x4)
    (h25 : x2 ≠ x5) (h26 : x2 ≠ x6) (h27 : x2 ≠ x7) (h34 : x3 ≠ x4) (h35 : x3 ≠ x5)
    (h36 : x3 ≠ x6) (h37 : x3 ≠ x7) (h45 : x4 ≠ x5) (h46 : x4 ≠ x6) (h47 : x4 ≠ x7)
    (h56 : x5 ≠ x6) (h57 : x5 ≠ x7) (h67 : x6 ≠ x7) : False := by
  have := Fintype.card_le_of_injective _ (inj8 x0 x1 x2 x3 x4 x5 x6 x7 h01 h02 h03 h04 h05
    h06 h07 h12 h13 h14 h15 h16 h17 h23 h24 h25 h26 h27 h34 h35 h36 h37 h45 h46 h47 h56 h57 h67)
  rw [Fintype.card_fin, Fintype.card_fin] at this
  exact absurd this (by norm_num)

variable {nt : ZNet 4 7 3} (D : Z5Data nt)

lemma ne_of_rows {j k : Fin 7} (h : nt.A j ≠ nt.A k) : j ≠ k := fun e => h (by rw [e])

/-- **The rows read by the comparison neuron.** -/
theorem comparator_rows {c : Fin 3} {p q r s : Fin 4} (C : CompData nt D c p q r s)
    (hnp : NoProp nt) :
    ∃ ν3 : Point 4, (∑ i, ν3 i = 0) ∧ ν3 p + ν3 q ≠ 0 ∧ ∀ j, nt.W c j ≠ 0 →
      (∃ l1 l2 : ℝ, nt.A j = l1 • (unitVec p - unitVec q) + l2 • ν3) ∨
      (∃ κ : ℝ, nt.A j = κ • (unitVec r - unitVec s)) := by
  obtain ⟨j0, hW0, hf0⟩ := nu_row D C
  have hz : ∀ j, nt.W c j ≠ 0 → j ≠ D.a ∧ j ≠ D.b := fun j hj =>
    ⟨fun e => hj (by rw [e]; exact C.hWa), fun e => hj (by rw [e]; exact C.hWb)⟩
  refine ⟨nt.A j0, D.hz j0 (hz j0 hW0).1 (hz j0 hW0).2, hf0, fun j hW => ?_⟩
  by_cases hr : ∃ κ : ℝ, nt.A j = κ • (unitVec r - unitVec s)
  · exact Or.inr hr
  by_cases hp : ∃ κ : ℝ, nt.A j = κ • (unitVec p - unitVec q)
  · obtain ⟨κ, hκ⟩ := hp
    exact Or.inl ⟨κ, 0, by rw [hκ, zero_smul, add_zero]⟩
  by_cases hν : ∃ κ : ℝ, nt.A j = κ • nt.A j0
  · obtain ⟨κ, hκ⟩ := hν
    exact Or.inl ⟨0, κ, by rw [hκ, zero_smul, zero_add]⟩
  exfalso
  -- coordinates
  have cp : ∀ κ : ℝ, (κ • (unitVec p - unitVec q) : Point 4) p +
      (κ • (unitVec p - unitVec q) : Point 4) q = 0 := by
    intro κ; simp [unitVec, C.hpq, C.hpq.symm]
  have cr : ∀ κ : ℝ, (κ • (unitVec r - unitVec s) : Point 4) p +
      (κ • (unitVec r - unitVec s) : Point 4) q = 0 := by
    intro κ; simp [unitVec, C.hpr, C.hps, C.hqr, C.hqs]
  have hp0 : ¬ ∃ κ : ℝ, nt.A j0 = κ • (unitVec p - unitVec q) := by
    rintro ⟨κ, hκ⟩; apply hf0; rw [hκ]; exact cp κ
  have hr0 : ¬ ∃ κ : ℝ, nt.A j0 = κ • (unitVec r - unitVec s) := by
    rintro ⟨κ, hκ⟩; apply hf0; rw [hκ]; exact cr κ
  obtain ⟨j', hj'j, hW', κ', hκ', hA'⟩ := partner D C hnp j hW hp hr
  obtain ⟨j0', hj0'j0, hW0', κ0, hκ0, hA0'⟩ := partner D C hnp j0 hW0 hp0 hr0
  obtain ⟨jp, hWp, κp, hκp, hAp⟩ := pq_row D C
  obtain ⟨jr, hWr, κr, hκr, hAr⟩ := rs_row D C
  -- separation of the six rows
  have f0' : nt.A j0' p + nt.A j0' q ≠ 0 := by
    rw [hA0']; simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_add]; exact mul_ne_zero hκ0.ne hf0
  have d1 : jp ≠ jr := ne_of_rows fun e => by
    have := congrFun e p
    rw [hAp, hAr] at this
    simp [unitVec, C.hpq, C.hpr, C.hps] at this
    exact hκp this
  have d2 : jp ≠ j0 := ne_of_rows fun e => hf0 (by rw [← e, hAp]; exact cp κp)
  have d3 : jp ≠ j0' := ne_of_rows fun e => f0' (by rw [← e, hAp]; exact cp κp)
  have d4 : jp ≠ j := ne_of_rows fun e => hp ⟨κp, by rw [← e, hAp]⟩
  have d5 : jp ≠ j' := ne_of_rows fun e => hp ⟨κp / κ', by
    have h1 : nt.A j' = κp • (unitVec p - unitVec q) := by rw [← e, hAp]
    rw [hA'] at h1
    have h2 := congrArg (fun v => κ'⁻¹ • v) h1
    simp only [smul_smul, inv_mul_cancel hκ'.ne, one_smul] at h2
    rw [h2, div_eq_inv_mul]⟩
  have d6 : jr ≠ j0 := ne_of_rows fun e => hf0 (by rw [← e, hAr]; exact cr κr)
  have d7 : jr ≠ j0' := ne_of_rows fun e => f0' (by rw [← e, hAr]; exact cr κr)
  have d8 : jr ≠ j := ne_of_rows fun e => hr ⟨κr, by rw [← e, hAr]⟩
  have d9 : jr ≠ j' := ne_of_rows fun e => hr ⟨κr / κ', by
    have h1 : nt.A j' = κr • (unitVec r - unitVec s) := by rw [← e, hAr]
    rw [hA'] at h1
    have h2 := congrArg (fun v => κ'⁻¹ • v) h1
    simp only [smul_smul, inv_mul_cancel hκ'.ne, one_smul] at h2
    rw [h2, div_eq_inv_mul]⟩
  have d10 : j0 ≠ j0' := Ne.symm hj0'j0
  have d11 : j0 ≠ j := ne_of_rows fun e => hν ⟨1, by rw [← e, one_smul]⟩
  have d12 : j0 ≠ j' := ne_of_rows fun e => hν ⟨1 / κ', by
    have h1 : nt.A j' = nt.A j0 := by rw [← e]
    rw [hA'] at h1
    have h2 := congrArg (fun v => κ'⁻¹ • v) h1
    simp only [smul_smul, inv_mul_cancel hκ'.ne, one_smul] at h2
    rw [h2, one_div]⟩
  have d13 : j0' ≠ j := ne_of_rows fun e => hν ⟨κ0, by rw [← e, hA0']⟩
  have d14 : j0' ≠ j' := ne_of_rows fun e => hν ⟨κ0 / κ', by
    have h1 : nt.A j' = κ0 • nt.A j0 := by rw [← e, hA0']
    rw [hA'] at h1
    have h2 := congrArg (fun v => κ'⁻¹ • v) h1
    simp only [smul_smul, inv_mul_cancel hκ'.ne, one_smul] at h2
    rw [h2, div_eq_inv_mul]⟩
  have d15 : j ≠ j' := Ne.symm hj'j
  obtain ⟨a1, b1⟩ := hz jp hWp
  obtain ⟨a2, b2⟩ := hz jr hWr
  obtain ⟨a3, b3⟩ := hz j0 hW0
  obtain ⟨a4, b4⟩ := hz j0' hW0'
  obtain ⟨a5, b5⟩ := hz j hW
  obtain ⟨a6, b6⟩ := hz j' hW'
  exact no_eight jp jr j0 j0' j j' D.a D.b d1 d2 d3 d4 d5 a1 b1 d6 d7 d8 d9 a2 b2 d10 d11 d12
    a3 b3 d13 d14 a4 b4 d15 a5 b5 a6 b6 D.hab

end MaxCaterpillar.Fiber.WipZ5
