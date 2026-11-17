import research.sN.wip_counts.z5.Comp5

/-! # z5 / Comp5b: the comparison neuron (main statement) -/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73

variable {nt : ZNet 4 7 3} (D : Z5Data nt)

lemma preact_decomp (k : Fin 3) (x : Point 4) :
    preact nt k x = nt.W k D.a * relu (lin (nt.A D.a) x) +
      nt.W k D.b * relu (lin (nt.A D.b) x) + hs nt.A (zW nt k) x := by
  unfold preact
  rw [sum_split D, hs_zW D]

lemma max_neg_unit_pair (i p q : Fin 4) (hpq : p ≠ q) :
    max ((-unitVec i : Point 4) p) ((-unitVec i : Point 4) q) = 0 := by
  by_cases hp : p = i
  · subst hp
    simp [unitVec, hpq.symm]
  · by_cases hq : q = i
    · subst hq
      simp [unitVec, hp]
    · simp [unitVec, hp, hq]

lemma not_shallow7 {f : Point 4 → ℝ} (hf : Sh nt f) (hid : ∀ x, Maximum 4 x = f x) : False := by
  obtain ⟨c0, V, hV⟩ := hf
  exact not_shallow nt.A V c0 fun x => by rw [hid, hV]

lemma Wb_zero_of (k : Fin 3) (h0 : nt.negIn.Tp k = 0) : nt.W k D.b = 0 := by
  rw [nTp_eq D] at h0
  rcases mul_eq_zero.1 h0 with e | e
  · exact e
  · exact absurd e (mul_pos D.hκ D.hsa).ne'

lemma Wa_zero_of (k : Fin 3) (h0 : nt.Tp k = 0) : nt.W k D.a = 0 := by
  rw [Tp_eq D] at h0
  rcases mul_eq_zero.1 h0 with e | e
  · exact e
  · exact absurd e D.hsa.ne'

/-- **The comparison neuron in the stratum `(1,5,1)`.** -/
theorem z5_comparator (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3} (hnm : n ≠ m)
    (hnc : n ≠ c) (hmc : m ≠ c) (hTn : 0 < nt.Tp n) (hdn : 0 < nt.d n)
    (hTm : 0 < nt.negIn.Tp m) (hdm : nt.d m < 0) (hTc : nt.Tp c = 0) (hdc : 0 < nt.d c)
    (hor : nt.negIn.Tp c = 0 ∨ nt.negIn.Tp n = 0) :
    nt.W c D.a = 0 ∧ nt.W c D.b = 0 ∧
      ∃ p q r s : Fin 4, p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
        ∀ x, nt.d c * preact nt c x = max (x p) (x q) - max (x r) (x s) := by
  have hWca : nt.W c D.a = 0 := Wa_zero_of D c hTc
  have hGpc : ∀ x, nt.Gp c x = hs nt.A (zW nt c) x := fun x => by
    rw [Gp_decomp D, hWca, zero_mul, zero_add]
  -- the gate identity
  have main : ∃ p q r s : Fin 4, p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
      ∀ x, nt.d c * hs nt.A (zW nt c) x = max (x p) (x q) - max (x r) (x s) := by
    by_cases hTm0 : nt.Tp m = 0
    · have hZn := hinge_n_nonneg D h hnm hnc hmc hTn hdn hdm hTc hTm0.symm.le
      have hβc : nt.negIn.Tp c = 0 := by
        by_contra hβ
        have hβn : nt.negIn.Tp n = 0 := hor.resolve_left hβ
        have hWnb := Wb_zero_of D n hβn
        refine not_shallow7 (nt := nt) (f := fun x => nt.d n * Gm nt n x + nt.d m * Gm nt m x +
          nt.d c * pick (nt.negIn.Tp c) (Gm nt c x) (relu (Gm nt c x))) ?_ fun x => ?_
        · exact (((Sh_Gm D n).smul (nt.d n)).add ((Sh_Gm D m).smul (nt.d m))).add
            (Sh_pick (Sh_Gm D c) hβ (nt.d c))
        · show Maximum 4 x = nt.d n * Gm nt n x + nt.d m * Gm nt m x +
            nt.d c * pick (nt.negIn.Tp c) (Gm nt c x) (relu (Gm nt c x))
          rw [max_eq_minus nt h hnm hnc hmc hTm x, pick_zero hβn]
          have e : Gm nt n x = hs nt.A (zW nt n) x := by
            rw [Gm_decomp D, hWnb, zero_mul, zero_add]
          rw [e, relu_of_nonneg (hZn x)]
      have hWcb := Wb_zero_of D c hβc
      have hGmc : ∀ x, Gm nt c x = hs nt.A (zW nt c) x := fun x => by
        rw [Gm_decomp D, hWcb, zero_mul, zero_add]
      have hnterm : Sh nt (fun x => nt.d n * pick (nt.negIn.Tp n) (Gm nt n x)
          (relu (Gm nt n x))) := by
        by_cases hβn : nt.negIn.Tp n = 0
        · have hWnb := Wb_zero_of D n hβn
          refine ((Sh_hs (zW nt n)).smul (nt.d n)).congr fun x => ?_
          rw [pick_zero hβn, Gm_decomp D, hWnb, zero_mul, zero_add, relu_of_nonneg (hZn x)]
        · exact Sh_pick (Sh_Gm D n) hβn (nt.d n)
      refine gate_of_sh (hnterm.add ((Sh_Gm D m).smul (nt.d m))) hdc c fun x => ?_
      rw [max_eq_minus nt h hnm hnc hmc hTm x, pick_zero hβc, hGmc]
    · refine gate_of_sh (((Sh_Gp D n).smul (nt.d n)).add (Sh_pick (Sh_Gp D m) hTm0 (nt.d m)))
        hdc c fun x => ?_
      rw [max_eq_plus nt h hnm hnc hmc hTn hTc x, hGpc]
  obtain ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, hΦ⟩ := main
  -- the comparison neuron does not read the negative carrier
  have hWcb : nt.W c D.b = 0 := by
    by_cases hβ : nt.negIn.Tp c = 0
    · exact Wb_zero_of D c hβ
    · exfalso
      have hβn : nt.negIn.Tp n = 0 := hor.resolve_left hβ
      have hWnb := Wb_zero_of D n hβn
      obtain ⟨p', q', r', s', hpq', hpr', hps', hqr', hqs', hrs', hΦ'⟩ :=
        gate_of_sh (((Sh_Gm D m).smul (nt.d m)).add (Sh_pick (Sh_Gm D c) hβ (nt.d c)))
          hdn n (f := fun x => nt.d m * Gm nt m x +
            nt.d c * pick (nt.negIn.Tp c) (Gm nt c x) (relu (Gm nt c x))) fun x => by
          rw [max_eq_minus nt h hnm hnc hmc hTm x, pick_zero hβn]
          have e : Gm nt n x = hs nt.A (zW nt n) x := by
            rw [Gm_decomp D, hWnb, zero_mul, zero_add]
          rw [e]
          ring
      rcases lt_or_le (nt.Tp m) 0 with hTm' | hTm'
      · -- `Tp m < 0`: the vertices force `a = 0`
        have hW : 0 < nt.W n D.a := by
          have := hTn
          rw [Tp_eq D n] at this
          by_contra hW
          push_neg at hW
          have := mul_nonpos_of_nonpos_of_nonneg hW D.hsa.le
          linarith
        have hA : ∀ i, nt.A D.a i = 0 := by
          intro i
          have e := max_eq_plus nt h hnm hnc hmc hTn hTc (-unitVec i)
          rw [max_neg_unit, pick_neg hTm', mul_zero, add_zero, hGpc, Gp_decomp D] at e
          have z1 := hΦ (-unitVec i)
          rw [max_neg_unit_pair i p q hpq, max_neg_unit_pair i r s hrs, sub_zero] at z1
          have z2 := hΦ' (-unitVec i)
          rw [max_neg_unit_pair i p' q' hpq', max_neg_unit_pair i r' s' hrs', sub_zero] at z2
          have hc0 : hs nt.A (zW nt c) (-unitVec i) = 0 := by
            rcases mul_eq_zero.1 z1 with e1 | e1
            · exact absurd e1 hdc.ne'
            · exact e1
          rw [hc0, relu_of_nonpos le_rfl, mul_zero, add_zero, lin_neg_right, lin_unitVec,
            mul_add, z2, add_zero] at e
          have : nt.d n * nt.W n D.a * nt.A D.a i = 0 := by linarith
          rcases mul_eq_zero.1 this with e1 | e1
          · exact absurd e1 (mul_pos hdn hW).ne'
          · exact e1
        have : nt.s D.a = 0 := by
          unfold ZNet.s
          simp [hA]
        exact D.hsa.ne' this
      · -- `Tp m ≥ 0`: the hinge part of `n` is nonnegative
        have hZn := hinge_n_nonneg D h hnm hnc hmc hTn hdn hdm hTc hTm' (unitVec r')
        have z := hΦ' (unitVec r')
        have e1 : max ((unitVec r' : Point 4) p') ((unitVec r' : Point 4) q') = 0 := by
          simp [unitVec, hpr', hqr']
        have e2 : max ((unitVec r' : Point 4) r') ((unitVec r' : Point 4) s') = 1 := by
          simp [unitVec, hrs'.symm]
        rw [e1, e2] at z
        have : nt.d n * hs nt.A (zW nt n) (unitVec r') ≥ 0 := mul_nonneg hdn.le hZn
        linarith
  refine ⟨hWca, hWcb, p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, fun x => ?_⟩
  rw [preact_decomp D, hWca, hWcb, zero_mul, zero_mul, zero_add, zero_add]
  exact hΦ x

end MaxCaterpillar.Fiber.WipZ5
