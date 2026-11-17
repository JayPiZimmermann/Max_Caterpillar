import research.sN.wip_counts.pp73.QScale

/-! # pp73 / COnly: turning the comparison pair into `±(e₁ - e₃)`

Setting (after the planarizing path): the comparison neuron `c` reads `j0 = ca (e₀ - e₁)` with
weight `μ/ca`, the pair `A_a = (0, α, a₂, a₃)`, `A_b = -κ A_a` with weights `μ/α`, `-μ/(ακ)`,
and planar rows; the other two neurons do not read `a, b`.

`coZ t` rotates the pair to `α (e₁ - ((1-t)ℓ + t e₃))` and interpolates the planar weights of `c`
towards `-μ/cb` on `k0 = cb (e₂ - e₃)`. It is exact for all `t` (`coZ_c`, `coZ_base`),
`coZ 0 = N`, and at `t = 1` the neuron `c` reads exactly `j0, a, b, k0` (`co_component`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPP73

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (preact eval_eq_preact sum3)

noncomputable def rotRow (N : ZNet 4 7 3) (a : Fin 7) (t : ℝ) : Point 4 :=
  ![0, N.A a 1, (1 - t) * N.A a 2, (1 - t) * N.A a 3 - t * N.A a 1]

noncomputable def coZ (N : ZNet 4 7 3) (j0 a b k0 : Fin 7) (c : Fin 3) (μ κ cb t : ℝ) :
    ZNet 4 7 3 :=
  ⟨fun j => if j = a then rotRow N a t else if j = b then (-κ) • rotRow N a t else N.A j,
   fun k j => if k = c ∧ ¬(j = j0 ∨ j = a ∨ j = b) then
       (1 - t) * N.W c j + t * (if j = k0 then -(μ / cb) else 0) else N.W k j,
   N.d⟩

section CO

variable {N : ZNet 4 7 3} {j0 a b k0 : Fin 7} {c : Fin 3} {μ κ cb : ℝ}

lemma coZ_A (t : ℝ) (j : Fin 7) : (coZ N j0 a b k0 c μ κ cb t).A j =
    if j = a then rotRow N a t else if j = b then (-κ) • rotRow N a t else N.A j := rfl

lemma coZ_W (t : ℝ) (k : Fin 3) (j : Fin 7) : (coZ N j0 a b k0 c μ κ cb t).W k j =
    if k = c ∧ ¬(j = j0 ∨ j = a ∨ j = b) then
       (1 - t) * N.W c j + t * (if j = k0 then -(μ / cb) else 0) else N.W k j := rfl

lemma coZ_d (t : ℝ) : (coZ N j0 a b k0 c μ κ cb t).d = N.d := rfl

lemma coZ_preact_other (hWo : ∀ k, k ≠ c → N.W k a = 0 ∧ N.W k b = 0) (t : ℝ) (k : Fin 3)
    (hk : k ≠ c) (x : Point 4) :
    preact (coZ N j0 a b k0 c μ κ cb t) k x = preact N k x := by
  unfold preact
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coZ_A, coZ_W, if_neg (fun h => hk h.1)]
  by_cases hja : j = a
  · rw [hja, (hWo k hk).1, zero_mul, zero_mul]
  by_cases hjb : j = b
  · rw [hjb, (hWo k hk).2, zero_mul, zero_mul]
  rw [if_neg hja, if_neg hjb]

/-- The planar part of the comparison neuron. -/
theorem planar_id {ca : ℝ} (h0a : j0 ≠ a) (h0b : j0 ≠ b) (hab : a ≠ b)
    (hA : N.A j0 = ![ca, -ca, 0, 0]) (hca : 0 < ca) (hAa0 : N.A a 0 = 0) (hα : N.A a 1 ≠ 0)
    (hAb : N.A b = (-κ) • N.A a) (hκ : 0 < κ) (hWc0 : N.W c j0 = μ / ca)
    (hWa : N.W c a = μ / N.A a 1) (hWb : N.W c b = -(μ / (N.A a 1 * κ)))
    (hc : ∀ x, preact N c x = μ * (max (x 0) (x 1) - max (x 2) (x 3))) (x : Point 4) :
    ∑ j, (if j = j0 ∨ j = a ∨ j = b then 0 else N.W c j * relu (lin (N.A j) x)) =
      -(μ / N.A a 1) * (N.A a 2 * x 2 + N.A a 3 * x 3) - μ * max (x 2) (x 3) := by
  have h := hc x
  unfold preact at h
  rw [sum_split3 _ h0a h0b hab, hWc0, hWa, hWb] at h
  have T0 : μ / ca * relu (lin (N.A j0) x) = μ * relu (x 0 - x 1) := by
    rw [hA, lin4, show ca * x 0 + -ca * x 1 + 0 * x 2 + 0 * x 3 = ca * (x 0 - x 1) by ring,
      relu_mul_pos hca]
    field_simp
    ring
  have TP : μ / N.A a 1 * relu (lin (N.A a) x) + -(μ / (N.A a 1 * κ)) * relu (lin (N.A b) x) =
      μ * x 1 + μ / N.A a 1 * (N.A a 2 * x 2 + N.A a 3 * x 3) := by
    rw [hAb, lin_smul_left, show -κ * lin (N.A a) x = κ * -lin (N.A a) x by ring,
      relu_mul_pos hκ]
    have e : relu (lin (N.A a) x) - relu (-lin (N.A a) x) =
        N.A a 1 * x 1 + N.A a 2 * x 2 + N.A a 3 * x 3 := by
      rw [relu_sub_relu_neg, lin_exp, hAa0]; ring
    have hκ1 : κ * κ⁻¹ = 1 := mul_inv_cancel hκ.ne'
    have hα1 : N.A a 1 * (N.A a 1)⁻¹ = 1 := mul_inv_cancel hα
    linear_combination (μ / N.A a 1) * e - (μ / N.A a 1 * relu (-lin (N.A a) x)) * hκ1 +
      (μ * x 1) * hα1
  have hm := max_rel (x 0) (x 1)
  linear_combination h - T0 - TP + μ * hm

theorem coZ_c {ca : ℝ} (h0a : j0 ≠ a) (h0b : j0 ≠ b) (hab : a ≠ b) (hk0 : k0 ≠ j0)
    (hka : k0 ≠ a) (hkb : k0 ≠ b) (hA : N.A j0 = ![ca, -ca, 0, 0]) (hca : 0 < ca)
    (hAk : N.A k0 = ![0, 0, cb, -cb]) (hcb : 0 < cb) (hAa0 : N.A a 0 = 0) (hα : N.A a 1 ≠ 0)
    (hAb : N.A b = (-κ) • N.A a) (hκ : 0 < κ) (hWc0 : N.W c j0 = μ / ca)
    (hWa : N.W c a = μ / N.A a 1) (hWb : N.W c b = -(μ / (N.A a 1 * κ)))
    (hc : ∀ x, preact N c x = μ * (max (x 0) (x 1) - max (x 2) (x 3))) (t : ℝ) (x : Point 4) :
    preact (coZ N j0 a b k0 c μ κ cb t) c x = μ * (max (x 0) (x 1) - max (x 2) (x 3)) := by
  unfold preact
  rw [sum_split3 _ h0a h0b hab]
  have w0 : (coZ N j0 a b k0 c μ κ cb t).W c j0 = μ / ca := by
    rw [coZ_W, if_neg (fun h => h.2 (Or.inl rfl)), hWc0]
  have a0 : (coZ N j0 a b k0 c μ κ cb t).A j0 = N.A j0 := by
    rw [coZ_A, if_neg h0a, if_neg h0b]
  have wa : (coZ N j0 a b k0 c μ κ cb t).W c a = μ / N.A a 1 := by
    rw [coZ_W, if_neg (fun h => h.2 (Or.inr (Or.inl rfl))), hWa]
  have aa : (coZ N j0 a b k0 c μ κ cb t).A a = rotRow N a t := by
    rw [coZ_A, if_pos rfl]
  have wb : (coZ N j0 a b k0 c μ κ cb t).W c b = -(μ / (N.A a 1 * κ)) := by
    rw [coZ_W, if_neg (fun h => h.2 (Or.inr (Or.inr rfl))), hWb]
  have ab : (coZ N j0 a b k0 c μ κ cb t).A b = (-κ) • rotRow N a t := by
    rw [coZ_A, if_neg hab.symm, if_pos rfl]
  have hterm : ∀ j, (if j = j0 ∨ j = a ∨ j = b then 0 else
      (coZ N j0 a b k0 c μ κ cb t).W c j * relu (lin ((coZ N j0 a b k0 c μ κ cb t).A j) x)) =
      (1 - t) * (if j = j0 ∨ j = a ∨ j = b then 0 else N.W c j * relu (lin (N.A j) x)) +
        t * (if j = k0 then -(μ / cb) * relu (lin (N.A k0) x) else 0) := by
    intro j
    by_cases hj : j = j0 ∨ j = a ∨ j = b
    · have hjk : j ≠ k0 := by
        rintro rfl
        rcases hj with h | h | h
        · exact hk0 h
        · exact hka h
        · exact hkb h
      rw [if_pos hj, if_pos hj, if_neg hjk]
      ring
    · have hja : j ≠ a := fun h => hj (Or.inr (Or.inl h))
      have hjb : j ≠ b := fun h => hj (Or.inr (Or.inr h))
      rw [if_neg hj, if_neg hj, coZ_W, if_pos ⟨rfl, hj⟩, coZ_A, if_neg hja, if_neg hjb]
      by_cases hjk : j = k0
      · rw [if_pos hjk, if_pos hjk, hjk]
        ring
      · rw [if_neg hjk, if_neg hjk]
        ring
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
    planar_id h0a h0b hab hA hca hAa0 hα hAb hκ hWc0 hWa hWb hc x, w0, a0, wa, aa, wb, ab]
  have T0 : μ / ca * relu (lin (N.A j0) x) = μ * relu (x 0 - x 1) := by
    rw [hA, lin4, show ca * x 0 + -ca * x 1 + 0 * x 2 + 0 * x 3 = ca * (x 0 - x 1) by ring,
      relu_mul_pos hca]
    field_simp
    ring
  have TK : -(μ / cb) * relu (lin (N.A k0) x) = -(μ * relu (x 2 - x 3)) := by
    rw [hAk, lin4, show 0 * x 0 + 0 * x 1 + cb * x 2 + -cb * x 3 = cb * (x 2 - x 3) by ring,
      relu_mul_pos hcb]
    field_simp
    ring
  have TP : μ / N.A a 1 * relu (lin (rotRow N a t) x) +
      -(μ / (N.A a 1 * κ)) * relu (lin ((-κ) • rotRow N a t) x) =
      μ * x 1 + (1 - t) * (μ / N.A a 1) * (N.A a 2 * x 2 + N.A a 3 * x 3) - t * μ * x 3 := by
    rw [lin_smul_left, show -κ * lin (rotRow N a t) x = κ * -lin (rotRow N a t) x by ring,
      relu_mul_pos hκ]
    have e : relu (lin (rotRow N a t) x) - relu (-lin (rotRow N a t) x) =
        N.A a 1 * x 1 + (1 - t) * N.A a 2 * x 2 + ((1 - t) * N.A a 3 - t * N.A a 1) * x 3 := by
      rw [relu_sub_relu_neg, rotRow, lin4]; ring
    have hκ1 : κ * κ⁻¹ = 1 := mul_inv_cancel hκ.ne'
    have hα1 : N.A a 1 * (N.A a 1)⁻¹ = 1 := mul_inv_cancel hα
    linear_combination (μ / N.A a 1) * e -
      (μ / N.A a 1 * relu (-lin (rotRow N a t) x)) * hκ1 + (μ * x 1 - t * μ * x 3) * hα1
  have hm1 := max_rel (x 0) (x 1)
  have hm2 := max_rel (x 2) (x 3)
  linear_combination T0 + TP + t * TK - μ * hm1 + t * μ * hm2

theorem coZ_base (hWo : ∀ k, k ≠ c → N.W k a = 0 ∧ N.W k b = 0) {n m : Fin 3} (hnc : n ≠ c)
    (hmc : m ≠ c)
    (hbase : ∀ x, N.d n * relu (preact N n x) + N.d m * relu (preact N m x) = max (x 2) (x 3))
    (t : ℝ) (x : Point 4) :
    (coZ N j0 a b k0 c μ κ cb t).d n * relu (preact (coZ N j0 a b k0 c μ κ cb t) n x) +
      (coZ N j0 a b k0 c μ κ cb t).d m * relu (preact (coZ N j0 a b k0 c μ κ cb t) m x) =
        max (x 2) (x 3) := by
  rw [coZ_preact_other hWo t n hnc, coZ_preact_other hWo t m hmc, coZ_d, hbase]

lemma coZ_zero (hAa0 : N.A a 0 = 0) (hAb : N.A b = (-κ) • N.A a) (hab : a ≠ b) :
    coZ N j0 a b k0 c μ κ cb 0 = N := by
  have hra : rotRow N a 0 = N.A a := by
    conv_rhs => rw [vec4_eta (N.A a), hAa0]
    simp only [rotRow, one_mul, sub_zero, zero_mul]
  refine WipZ5.znet_ext (funext fun j => ?_) (funext fun k => funext fun j => ?_) rfl
  · rw [coZ_A]
    split_ifs with h1 h2
    · rw [h1, hra]
    · rw [h2, hra, hAb]
    · rfl
  · rw [coZ_W]
    by_cases h1 : k = c ∧ ¬(j = j0 ∨ j = a ∨ j = b)
    · rw [if_pos h1, h1.1]
      ring
    · rw [if_neg h1]

lemma continuous_rotRow (N : ZNet 4 7 3) (a : Fin 7) : Continuous fun t : ℝ => rotRow N a t :=
  continuous_vec4 continuous_const continuous_const
    ((continuous_const.sub continuous_id).mul continuous_const)
    (((continuous_const.sub continuous_id).mul continuous_const).sub
      (continuous_id.mul continuous_const))

/-- **The comparison move.** -/
theorem co_component {ca : ℝ} {n m : Fin 3} (hex : ∀ x, N.eval x = Maximum 4 x)
    (h0a : j0 ≠ a) (h0b : j0 ≠ b) (hab : a ≠ b) (hk0 : k0 ≠ j0)
    (hka : k0 ≠ a) (hkb : k0 ≠ b) (hA : N.A j0 = ![ca, -ca, 0, 0]) (hca : 0 < ca)
    (hAk : N.A k0 = ![0, 0, cb, -cb]) (hcb : 0 < cb) (hAa0 : N.A a 0 = 0) (hα : N.A a 1 ≠ 0)
    (hAb : N.A b = (-κ) • N.A a) (hκ : 0 < κ) (hWc0 : N.W c j0 = μ / ca)
    (hWa : N.W c a = μ / N.A a 1) (hWb : N.W c b = -(μ / (N.A a 1 * κ)))
    (hWo : ∀ k, k ≠ c → N.W k a = 0 ∧ N.W k b = 0) (hμ : 0 < μ) (hd : N.d c * μ = 1)
    (hc : ∀ x, preact N c x = μ * (max (x 0) (x 1) - max (x 2) (x 3)))
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) :
    ∃ hex1 : ∀ x, (coZ N j0 a b k0 c μ κ cb 1).eval x = Maximum 4 x,
      (ConnectedComponents.mk (quotientMk (WipZ5.zfib N hex)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
        ConnectedComponents.mk (quotientMk (WipZ5.zfib (coZ N j0 a b k0 c μ κ cb 1) hex1)) := by
  have hbase := base_of_exact N hnm hnc hmc hμ hd hex hc
  have hex' : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x, (coZ N j0 a b k0 c μ κ cb t).eval x =
      Maximum 4 x :=
    fun t _ _ x => exact_of_parts (coZ N j0 a b k0 c μ κ cb t) hnm hnc hmc hμ
      (by rw [coZ_d]; exact hd) (coZ_base hWo hnc hmc hbase t)
      (coZ_c h0a h0b hab hk0 hka hkb hA hca hAk hcb hAa0 hα hAb hκ hWc0 hWa hWb hc t) x
  refine ⟨hex' 1 zero_le_one le_rfl, ?_⟩
  have hp := WipZ5.zpath (fun t => coZ N j0 a b k0 c μ κ cb t) ?_ ?_ continuous_const hex'
  · have e1 : WipZ5.zfib N hex =
        WipZ5.zfib (coZ N j0 a b k0 c μ κ cb 0) (hex' 0 le_rfl zero_le_one) :=
      WipZ5.zfib_congr (coZ_zero hAa0 hAb hab).symm hex _
    rw [e1]
    exact hp
  · refine continuous_pi fun j => ?_
    show Continuous fun t : ℝ =>
      (if j = a then rotRow N a t else if j = b then (-κ) • rotRow N a t else N.A j)
    split_ifs
    · exact continuous_rotRow N a
    · exact (continuous_rotRow N a).const_smul _
    · exact continuous_const
  · refine continuous_pi fun k => continuous_pi fun j => ?_
    show Continuous fun t : ℝ => (if k = c ∧ ¬(j = j0 ∨ j = a ∨ j = b) then
       (1 - t) * N.W c j + t * (if j = k0 then -(μ / cb) else 0) else N.W k j)
    split_ifs
    · exact ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    · exact ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    · exact continuous_const

/-! ## The network at `t = 1` -/

lemma coZ1_Aa : (coZ N j0 a b k0 c μ κ cb 1).A a = ![0, N.A a 1, 0, -N.A a 1] := by
  rw [coZ_A, if_pos rfl, rotRow]
  simp only [sub_self, zero_mul, one_mul, zero_sub]

lemma coZ1_Ab (hab : a ≠ b) :
    (coZ N j0 a b k0 c μ κ cb 1).A b = (-κ) • (coZ N j0 a b k0 c μ κ cb 1).A a := by
  rw [coZ_A, coZ_A, if_neg hab.symm, if_pos rfl, if_pos rfl]

lemma coZ1_A_other (j : Fin 7) (hja : j ≠ a) (hjb : j ≠ b) :
    (coZ N j0 a b k0 c μ κ cb 1).A j = N.A j := by
  rw [coZ_A, if_neg hja, if_neg hjb]

lemma coZ1_Wc_other (j : Fin 7) (hj : ¬(j = j0 ∨ j = a ∨ j = b)) (hjk : j ≠ k0) :
    (coZ N j0 a b k0 c μ κ cb 1).W c j = 0 := by
  rw [coZ_W, if_pos ⟨rfl, hj⟩, if_neg hjk]
  ring

lemma coZ1_Wck (hk0 : k0 ≠ j0) (hka : k0 ≠ a) (hkb : k0 ≠ b) :
    (coZ N j0 a b k0 c μ κ cb 1).W c k0 = -(μ / cb) := by
  have hj : ¬(k0 = j0 ∨ k0 = a ∨ k0 = b) := by
    rintro (h | h | h)
    · exact hk0 h
    · exact hka h
    · exact hkb h
  rw [coZ_W, if_pos ⟨rfl, hj⟩, if_pos rfl]
  ring

lemma coZ1_W_keep (k : Fin 3) (j : Fin 7) (h : k ≠ c ∨ (j = j0 ∨ j = a ∨ j = b)) :
    (coZ N j0 a b k0 c μ κ cb 1).W k j = N.W k j := by
  rw [coZ_W, if_neg]
  rintro ⟨h1, h2⟩
  rcases h with h | h
  · exact h h1
  · exact h2 h

end CO

end MaxCaterpillar.Fiber.WipPP73
