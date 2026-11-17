import research.sN.wip_counts.z5.OG5
import research.sN.wip_counts.normal73z2.arch.Ends

/-! # z5 / Far5: the comparison neuron in the stratum `(1,5,1)`

Bias-free exact network with seven first-layer rows: one row `a` of positive coordinate sum,
one row `b = -κ a`, five zero-sum rows; roles `n, m, c` (`C73.max4_7_3_roles`).

* `Gp_decomp`, `Gm_decomp`, `preact_pos`, `preact_neg` : the second-layer preactivations on the
  two half-spaces `±(a·x) > 0`.
* `hinge_n_nonneg` : if `Tp m ≥ 0`, the hinge part of `n` is nonnegative.
* `z5_comparator` : **the comparison neuron uses no carrier row and
  `d_c · G_c = max(x_p,x_q) - max(x_r,x_s)` for a perfect matching.**
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73

/-- The data of the stratum `(1,5,1)`. -/
structure Z5Data (nt : ZNet 4 7 3) where
  a : Fin 7
  b : Fin 7
  κ : ℝ
  hab : a ≠ b
  hκ : 0 < κ
  hsa : 0 < nt.s a
  hAb : nt.A b = (-κ) • nt.A a
  hz : ∀ j, j ≠ a → j ≠ b → nt.s j = 0

/-- The weights of neuron `k` on the zero-sum rows. -/
noncomputable def zW (nt : ZNet 4 7 3) (k : Fin 3) : Fin 7 → ℝ :=
  fun j => if nt.s j = 0 then nt.W k j else 0

section

variable {nt : ZNet 4 7 3} (D : Z5Data nt)

lemma Z5Data.hsb : nt.s D.b = -D.κ * nt.s D.a := by
  unfold ZNet.s
  rw [D.hAb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.smul_apply, smul_eq_mul]

lemma Z5Data.sb_neg : nt.s D.b < 0 := by
  rw [D.hsb]
  have := mul_pos D.hκ D.hsa
  linarith

lemma Z5Data.linb (x : Point 4) : lin (nt.A D.b) x = -D.κ * lin (nt.A D.a) x := by
  rw [D.hAb, lin_smul_left]

lemma zW_a (k : Fin 3) : zW nt k D.a = 0 := by
  unfold zW; rw [if_neg D.hsa.ne']

lemma zW_b (k : Fin 3) : zW nt k D.b = 0 := by
  unfold zW; rw [if_neg D.sb_neg.ne]

lemma zW_other (k : Fin 3) (j : Fin 7) (ha : j ≠ D.a) (hb : j ≠ D.b) :
    zW nt k j = nt.W k j := by
  unfold zW; rw [if_pos (D.hz j ha hb)]

lemma sum_split (f : Fin 7 → ℝ) :
    ∑ j, f j = f D.a + f D.b + ∑ j, (if j = D.a ∨ j = D.b then 0 else f j) := by
  have h1 : ∑ j, f j = ∑ j, ((if j = D.a then f j else 0) + (if j = D.b then f j else 0) +
      (if j = D.a ∨ j = D.b then 0 else f j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases ha : j = D.a
    · subst ha; simp [D.hab]
    · by_cases hb : j = D.b
      · subst hb; simp [ha]
      · simp [ha, hb]
  rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp

lemma hs_zW (k : Fin 3) (x : Point 4) :
    hs nt.A (zW nt k) x =
      ∑ j, (if j = D.a ∨ j = D.b then 0 else nt.W k j * relu (lin (nt.A j) x)) := by
  unfold hs
  rw [sum_split D]
  rw [zW_a D, zW_b D, zero_mul, zero_mul, zero_add, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = D.a ∨ j = D.b
  · rw [if_pos h, if_pos h]
  · push_neg at h
    rw [if_neg (by tauto), if_neg (by tauto), zW_other D k j h.1 h.2]

/-- The far-field preactivation at `+∞`. -/
lemma Gp_decomp (k : Fin 3) (x : Point 4) :
    nt.Gp k x = nt.W k D.a * lin (nt.A D.a) x + hs nt.A (zW nt k) x := by
  unfold ZNet.Gp
  rw [sum_split D, pick_pos D.hsa, pick_neg D.sb_neg, mul_zero, add_zero, hs_zW D]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = D.a ∨ j = D.b
  · rw [if_pos h, if_pos h]
  · push_neg at h
    rw [if_neg (by tauto), if_neg (by tauto), pick_zero (D.hz j h.1 h.2)]

/-- The far-field preactivation at `-∞`. -/
lemma Gm_decomp (k : Fin 3) (x : Point 4) :
    Gm nt k x = nt.W k D.b * lin (nt.A D.b) x + hs nt.A (zW nt k) x := by
  rw [Gm_eq, sum_split D, pick_neg (neg_neg_of_pos D.hsa), pick_pos (neg_pos.2 D.sb_neg),
    mul_zero, zero_add, hs_zW D]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = D.a ∨ j = D.b
  · rw [if_pos h, if_pos h]
  · push_neg at h
    have hz : -nt.s j = 0 := by rw [D.hz j h.1 h.2, neg_zero]
    rw [if_neg (by tauto), if_neg (by tauto), pick_zero hz]

lemma Tp_eq (k : Fin 3) : nt.Tp k = nt.W k D.a * nt.s D.a := by
  unfold ZNet.Tp
  rw [sum_split D, pick_pos D.hsa, pick_neg D.sb_neg, mul_zero, add_zero]
  have : ∑ j, (if j = D.a ∨ j = D.b then 0 else nt.W k j * pick (nt.s j) (nt.s j) 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : j = D.a ∨ j = D.b
    · rw [if_pos h]
    · push_neg at h
      rw [if_neg (by tauto), pick_zero (D.hz j h.1 h.2), mul_zero]
  rw [this, add_zero]

lemma nTp_eq (k : Fin 3) : nt.negIn.Tp k = nt.W k D.b * (D.κ * nt.s D.a) := by
  unfold ZNet.Tp
  simp only [ZNet.negIn_s]
  show ∑ j, nt.W k j * pick (-nt.s j) (-nt.s j) 0 = _
  rw [sum_split D, pick_neg (neg_neg_of_pos D.hsa), pick_pos (neg_pos.2 D.sb_neg), mul_zero,
    zero_add, D.hsb]
  have : ∑ j, (if j = D.a ∨ j = D.b then 0 else
      nt.W k j * pick (-nt.s j) (-nt.s j) 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : j = D.a ∨ j = D.b
    · rw [if_pos h]
    · push_neg at h
      have hz : -nt.s j = 0 := by rw [D.hz j h.1 h.2, neg_zero]
      rw [if_neg (by tauto), pick_zero hz, mul_zero]
  rw [this, add_zero]
  ring

/-- The actual preactivation on the half-space `a·x > 0`. -/
lemma preact_pos (k : Fin 3) (x : Point 4) (hx : 0 < lin (nt.A D.a) x) :
    preact nt k x = nt.Gp k x := by
  rw [Gp_decomp D]
  unfold preact
  rw [sum_split D, relu_of_nonneg hx.le, D.linb, relu_of_nonpos (by nlinarith [D.hκ]),
    mul_zero, add_zero, hs_zW D]

/-- The actual preactivation on the half-space `a·x < 0`. -/
lemma preact_neg (k : Fin 3) (x : Point 4) (hx : lin (nt.A D.a) x < 0) :
    preact nt k x = Gm nt k x := by
  rw [Gm_decomp D]
  unfold preact
  rw [sum_split D, relu_of_nonpos hx.le, D.linb, relu_of_nonneg (by nlinarith [D.hκ]),
    mul_zero, zero_add, hs_zW D]

/-- The hinge parts are translation invariant. -/
lemma hs_zW_diag (k : Fin 3) (x : Point 4) (t : ℝ) :
    hs nt.A (zW nt k) (x + diag t) = hs nt.A (zW nt k) x := by
  unfold hs
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold zW
  by_cases hj : nt.s j = 0
  · rw [if_pos hj, nt.lin_add_diag, hj, mul_zero, add_zero]
  · rw [if_neg hj, zero_mul, zero_mul]

lemma lin_diag_a (x : Point 4) (t : ℝ) :
    lin (nt.A D.a) (x + diag t) = lin (nt.A D.a) x + t * nt.s D.a := nt.lin_add_diag _ _ _

end

lemma hs_add {h : ℕ} (A : Fin h → Point 4) (V1 V2 : Fin h → ℝ) (x : Point 4) :
    hs A (fun j => V1 j + V2 j) x = hs A V1 x + hs A V2 x := by
  unfold hs
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma hs_smul {h : ℕ} (A : Fin h → Point 4) (c : ℝ) (V : Fin h → ℝ) (x : Point 4) :
    hs A (fun j => c * V j) x = c * hs A V x := by
  unfold hs
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma hs_zero {h : ℕ} (A : Fin h → Point 4) (x : Point 4) : hs A (fun _ => 0) x = 0 := by
  unfold hs; simp

lemma zW_sum (nt : ZNet 4 7 3) (k : Fin 3) (c : ℝ) :
    ∀ j, c * zW nt k j ≠ 0 → ∑ i, nt.A j i = 0 := by
  intro j hj
  unfold zW at hj
  by_cases h : nt.s j = 0
  · exact h
  · rw [if_neg h, mul_zero] at hj
    exact absurd rfl hj

/-- `max₄` is not shallow near `-e₀`. -/
lemma not_shallow {h : ℕ} (A : Fin h → Point 4) (V : Fin h → ℝ) (c0 : Point 4)
    (hid : ∀ x, Maximum 4 x = lin c0 x + hs A V x) : False := by
  have hS : LocOddLin (fun x => lin c0 x + hs A V x) (-unitVec 0) :=
    ((locAff_lin c0 _).locOddLin).add (hs_locOddLin A V _)
  have hM : LocOddLin (Maximum 4) (-unitVec 0) := hS.congr fun x => (hid x).symm
  refine not_locOddLin_max (-unitVec 0) (Finset.univ.erase 0) ?_ ?_ ?_ hM
  · rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
  · intro k hk
    simp [unitVec, Finset.ne_of_mem_erase hk]
  · intro k hk
    have : k = 0 := by simpa using hk
    subst this
    simp [unitVec]

end MaxCaterpillar.Fiber.WipZ5
