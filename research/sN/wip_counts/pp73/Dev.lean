import research.sN.wip_counts.pp73.Defs

/-! # pp73 / Dev: deviation scaling for bias-free `(7,3)` networks

Setting: a bias-free exact network `N` with a row `j0 = ca (e₀ - e₁)` (`ca > 0`) and a neuron `c`
with preactivation `μ (max(x₀,x₁) - max(x₂,x₃))`, `μ > 0`, `d_c μ = 1`.

`devZ t` replaces every other row `A` by `A ∘ T_t`, `T_t x = (x₁ + t (x₀ - x₁), x₁, x₂, x₃)`,
multiplies the weights of the other neurons on `j0` by `t`, and gives `c` the weight
`t W_c j0 + μ (1 - t) / ca` on `j0`. It is exact for `0 ≤ t ≤ 1`, `devZ 1 = N`, and at `t = 0`
no other row reads `x₀` and no other neuron reads `j0` (`dev_component`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPP73

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (preact eval_eq_preact sum3)

def dvRow (t : ℝ) (A : Point 4) : Point 4 := ![t * A 0, A 1 + (1 - t) * A 0, A 2, A 3]

def dv (t : ℝ) (x : Point 4) : Point 4 := ![x 1 + t * (x 0 - x 1), x 1, x 2, x 3]

lemma lin_dvRow (t : ℝ) (A x : Point 4) : lin (dvRow t A) x = lin A (dv t x) := by
  rw [dvRow, lin4, dv, lin_exp, v40, v41, v42, v43]
  ring

noncomputable def devZ (N : ZNet 4 7 3) (j0 : Fin 7) (c : Fin 3) (ca μ t : ℝ) : ZNet 4 7 3 :=
  ⟨fun j => if j = j0 then N.A j else dvRow t (N.A j),
   fun k j => if j = j0 then (if k = c then t * N.W c j0 + μ * (1 - t) / ca else t * N.W k j0)
     else N.W k j,
   N.d⟩

section Dev

variable {N : ZNet 4 7 3} {j0 : Fin 7} {c : Fin 3} {ca μ : ℝ}

lemma devZ_A (t : ℝ) (j : Fin 7) :
    (devZ N j0 c ca μ t).A j = if j = j0 then N.A j else dvRow t (N.A j) := rfl

lemma devZ_W (t : ℝ) (k : Fin 3) (j : Fin 7) :
    (devZ N j0 c ca μ t).W k j = if j = j0 then
      (if k = c then t * N.W c j0 + μ * (1 - t) / ca else t * N.W k j0) else N.W k j := rfl

lemma devZ_d (t : ℝ) : (devZ N j0 c ca μ t).d = N.d := rfl

lemma lin_j0_dv (hA : N.A j0 = ![ca, -ca, 0, 0]) (t : ℝ) (x : Point 4) :
    lin (N.A j0) (dv t x) = t * lin (N.A j0) x := by
  rw [hA, lin4, lin4, dv, v40, v41, v42, v43]
  ring

lemma lin_j0 (hA : N.A j0 = ![ca, -ca, 0, 0]) (x : Point 4) :
    lin (N.A j0) x = ca * (x 0 - x 1) := by
  rw [hA, lin4]
  ring

lemma devZ_preact_other (hA : N.A j0 = ![ca, -ca, 0, 0]) {t : ℝ} (ht : 0 ≤ t) (k : Fin 3)
    (hk : k ≠ c) (x : Point 4) :
    preact (devZ N j0 c ca μ t) k x = preact N k (dv t x) := by
  unfold preact
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [devZ_A, devZ_W]
  by_cases hj : j = j0
  · rw [if_pos hj, if_pos hj, if_neg hk, hj, lin_j0_dv hA t x, rmn ht]
    ring
  · rw [if_neg hj, if_neg hj, lin_dvRow]

lemma devZ_preact_c (hA : N.A j0 = ![ca, -ca, 0, 0]) (hca : 0 < ca) {t : ℝ} (ht : 0 ≤ t)
    (x : Point 4) :
    preact (devZ N j0 c ca μ t) c x =
      preact N c (dv t x) + μ * (1 - t) * relu (x 0 - x 1) := by
  unfold preact
  have hsplit : ∀ j, (devZ N j0 c ca μ t).W c j * relu (lin ((devZ N j0 c ca μ t).A j) x) =
      N.W c j * relu (lin (N.A j) (dv t x)) +
        (if j = j0 then μ * (1 - t) * relu (x 0 - x 1) else 0) := by
    intro j
    rw [devZ_A, devZ_W]
    by_cases hj : j = j0
    · rw [if_pos hj, if_pos hj, if_pos rfl, if_pos hj, hj, lin_j0_dv hA t x, rmn ht,
        lin_j0 hA x, relu_mul_pos hca]
      field_simp
      ring
    · rw [if_neg hj, if_neg hj, if_neg hj, lin_dvRow, add_zero]
  rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _)]

theorem devZ_c (hA : N.A j0 = ![ca, -ca, 0, 0]) (hca : 0 < ca)
    (hc : ∀ x, preact N c x = μ * (max (x 0) (x 1) - max (x 2) (x 3))) {t : ℝ} (ht : 0 ≤ t)
    (x : Point 4) :
    preact (devZ N j0 c ca μ t) c x = μ * (max (x 0) (x 1) - max (x 2) (x 3)) := by
  rw [devZ_preact_c hA hca ht, hc, dv, v40, v41, v42, v43, max_rel (x 1 + t * (x 0 - x 1)) (x 1),
    max_rel (x 0) (x 1), show x 1 + t * (x 0 - x 1) - x 1 = t * (x 0 - x 1) by ring, rmn ht]
  ring

theorem devZ_base (hA : N.A j0 = ![ca, -ca, 0, 0]) {n m : Fin 3} (hnc : n ≠ c) (hmc : m ≠ c)
    (hbase : ∀ x, N.d n * relu (preact N n x) + N.d m * relu (preact N m x) = max (x 2) (x 3))
    {t : ℝ} (ht : 0 ≤ t) (x : Point 4) :
    (devZ N j0 c ca μ t).d n * relu (preact (devZ N j0 c ca μ t) n x) +
      (devZ N j0 c ca μ t).d m * relu (preact (devZ N j0 c ca μ t) m x) = max (x 2) (x 3) := by
  rw [devZ_preact_other hA ht n hnc, devZ_preact_other hA ht m hmc, devZ_d, hbase (dv t x), dv,
    v42, v43]

lemma devZ_one : devZ N j0 c ca μ 1 = N := by
  refine WipZ5.znet_ext (funext fun j => ?_) (funext fun k => funext fun j => ?_) rfl
  · show (if j = j0 then N.A j else dvRow 1 (N.A j)) = N.A j
    split_ifs
    · rfl
    · conv_rhs => rw [vec4_eta (N.A j)]
      simp only [dvRow, one_mul, sub_self, zero_mul, add_zero]
  · show (if j = j0 then (if k = c then 1 * N.W c j0 + μ * (1 - 1) / ca else 1 * N.W k j0)
      else N.W k j) = N.W k j
    split_ifs with h1 h2
    · rw [h1, h2]; ring
    · rw [h1]; ring
    · rfl

lemma devZ_zero_row (j : Fin 7) (hj : j ≠ j0) : (devZ N j0 c ca μ 0).A j 0 = 0 := by
  rw [devZ_A, if_neg hj, dvRow, v40, zero_mul]

lemma devZ_zero_A (j : Fin 7) (hj : j ≠ j0) :
    (devZ N j0 c ca μ 0).A j = ![0, N.A j 1 + N.A j 0, N.A j 2, N.A j 3] := by
  rw [devZ_A, if_neg hj, dvRow]
  simp only [zero_mul, sub_zero, one_mul]

lemma devZ_zero_A0 : (devZ N j0 c ca μ 0).A j0 = N.A j0 := by
  rw [devZ_A, if_pos rfl]

lemma devZ_zero_w (k : Fin 3) (hk : k ≠ c) : (devZ N j0 c ca μ 0).W k j0 = 0 := by
  rw [devZ_W, if_pos rfl, if_neg hk, zero_mul]

lemma devZ_zero_wc : (devZ N j0 c ca μ 0).W c j0 = μ / ca := by
  rw [devZ_W, if_pos rfl, if_pos rfl]
  ring

lemma devZ_zero_W (k : Fin 3) (j : Fin 7) (hj : j ≠ j0) : (devZ N j0 c ca μ 0).W k j = N.W k j := by
  rw [devZ_W, if_neg hj]

lemma continuous_dvRow (A : Point 4) : Continuous fun t : ℝ => dvRow t A :=
  continuous_vec4 (continuous_id.mul continuous_const)
    (continuous_const.add ((continuous_const.sub continuous_id).mul continuous_const))
    continuous_const continuous_const

/-- **Deviation scaling.** -/
theorem dev_component (hex : ∀ x, N.eval x = Maximum 4 x) (hA : N.A j0 = ![ca, -ca, 0, 0])
    (hca : 0 < ca) (hμ : 0 < μ) (hd : N.d c * μ = 1)
    (hc : ∀ x, preact N c x = μ * (max (x 0) (x 1) - max (x 2) (x 3))) {n m : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) :
    ∃ hex0 : ∀ x, (devZ N j0 c ca μ 0).eval x = Maximum 4 x,
      (ConnectedComponents.mk (quotientMk (WipZ5.zfib N hex)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
        ConnectedComponents.mk (quotientMk (WipZ5.zfib (devZ N j0 c ca μ 0) hex0)) := by
  have hbase := base_of_exact N hnm hnc hmc hμ hd hex hc
  have hex' : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x, (devZ N j0 c ca μ t).eval x = Maximum 4 x :=
    fun t ht _ x => exact_of_parts (devZ N j0 c ca μ t) hnm hnc hmc hμ
      (by rw [devZ_d]; exact hd) (devZ_base hA hnc hmc hbase ht) (devZ_c hA hca hc ht) x
  refine ⟨hex' 0 le_rfl zero_le_one, ?_⟩
  have hp := WipZ5.zpath (fun t => devZ N j0 c ca μ t) ?_ ?_ continuous_const hex'
  · have e1 : WipZ5.zfib N hex = WipZ5.zfib (devZ N j0 c ca μ 1) (hex' 1 zero_le_one le_rfl) :=
      WipZ5.zfib_congr devZ_one.symm hex _
    rw [e1]
    exact hp.symm
  · refine continuous_pi fun j => ?_
    show Continuous fun t : ℝ => (if j = j0 then N.A j else dvRow t (N.A j))
    split_ifs
    · exact continuous_const
    · exact continuous_dvRow _
  · refine continuous_pi fun k => continuous_pi fun j => ?_
    show Continuous fun t : ℝ => (if j = j0 then
      (if k = c then t * N.W c j0 + μ * (1 - t) / ca else t * N.W k j0) else N.W k j)
    split_ifs
    · exact (continuous_id.mul continuous_const).add
        ((continuous_const.mul (continuous_const.sub continuous_id)).div_const _)
    · exact continuous_id.mul continuous_const
    · exact continuous_const

end Dev

end MaxCaterpillar.Fiber.WipPP73
