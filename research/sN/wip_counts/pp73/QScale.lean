import research.sN.wip_counts.pp73.Pair

/-! # pp73 / QScale: making the remaining rows planar

Setting: after deviation scaling, the comparison neuron `c` reads an opposite pair
`A_a = (0, α, a₂, a₃)` (`α ≠ 0`), `A_b = -κ A_a` (`κ > 0`); write `A_a = α (e₁ - ℓ)`,
`ℓ = ℓ₂ e₂ + ℓ₃ e₃`. The map `S_λ x = (x₀, λ x₁ + (1 - λ) ℓ(x), x₂, x₃)` is applied to every row
except `j0, a, b`; the weights of the other neurons on `a, b` are multiplied by `λ`, and the
weights of `c` on `a, b` are corrected through the pair. The network stays exact for
`0 ≤ λ ≤ 1` (`qsZ_exact`), `qsZ 1 = N`, and at `λ = 0` the rows other than `j0, a, b` read
neither `x₀` nor `x₁` and the other neurons do not read the pair (`qs_component`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPP73

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (preact eval_eq_preact sum3)

def qsRow (u2 u3 lam : ℝ) (A : Point 4) : Point 4 :=
  ![A 0, lam * A 1, A 2 + (1 - lam) * A 1 * u2, A 3 + (1 - lam) * A 1 * u3]

def qs (u2 u3 lam : ℝ) (x : Point 4) : Point 4 :=
  ![x 0, lam * x 1 + (1 - lam) * (u2 * x 2 + u3 * x 3), x 2, x 3]

lemma lin_qsRow (u2 u3 lam : ℝ) (A x : Point 4) :
    lin (qsRow u2 u3 lam A) x = lin A (qs u2 u3 lam x) := by
  rw [qsRow, lin4, qs, lin_exp, v40, v41, v42, v43]
  ring

noncomputable def qsZ (N : ZNet 4 7 3) (j0 a b : Fin 7) (c : Fin 3) (μ κ lam : ℝ) :
    ZNet 4 7 3 :=
  ⟨fun j => if j = j0 ∨ j = a ∨ j = b then N.A j else
     qsRow (-(N.A a 2) / N.A a 1) (-(N.A a 3) / N.A a 1) lam (N.A j),
   fun k j => if k = c then
       (if j = a then lam * N.W c a + μ * (1 - lam) / N.A a 1
        else if j = b then lam * N.W c b - μ * (1 - lam) / (N.A a 1 * κ) else N.W c j)
     else (if j = a ∨ j = b then lam * N.W k j else N.W k j),
   N.d⟩

section QS

variable {N : ZNet 4 7 3} {j0 a b : Fin 7} {c : Fin 3} {μ κ : ℝ}

lemma qsZ_A (lam : ℝ) (j : Fin 7) : (qsZ N j0 a b c μ κ lam).A j =
    if j = j0 ∨ j = a ∨ j = b then N.A j else
      qsRow (-(N.A a 2) / N.A a 1) (-(N.A a 3) / N.A a 1) lam (N.A j) := rfl

lemma qsZ_W (lam : ℝ) (k : Fin 3) (j : Fin 7) : (qsZ N j0 a b c μ κ lam).W k j =
    if k = c then
       (if j = a then lam * N.W c a + μ * (1 - lam) / N.A a 1
        else if j = b then lam * N.W c b - μ * (1 - lam) / (N.A a 1 * κ) else N.W c j)
     else (if j = a ∨ j = b then lam * N.W k j else N.W k j) := rfl

lemma qsZ_d (lam : ℝ) : (qsZ N j0 a b c μ κ lam).d = N.d := rfl

lemma lin_a_qs (hα : N.A a 1 ≠ 0) (hAa0 : N.A a 0 = 0) (lam : ℝ) (x : Point 4) :
    lin (N.A a) (qs (-(N.A a 2) / N.A a 1) (-(N.A a 3) / N.A a 1) lam x) =
      lam * lin (N.A a) x := by
  rw [lin_exp, lin_exp, hAa0, qs, v40, v41, v42, v43]
  field_simp
  ring

lemma lin_b_qs (hα : N.A a 1 ≠ 0) (hAa0 : N.A a 0 = 0) (hAb : N.A b = (-κ) • N.A a)
    (lam : ℝ) (x : Point 4) :
    lin (N.A b) (qs (-(N.A a 2) / N.A a 1) (-(N.A a 3) / N.A a 1) lam x) =
      lam * lin (N.A b) x := by
  rw [hAb, lin_smul_left, lin_smul_left, lin_a_qs hα hAa0]
  ring

lemma qsZ_preact_other (h0a : j0 ≠ a) (h0b : j0 ≠ b) (hα : N.A a 1 ≠ 0) (hAa0 : N.A a 0 = 0)
    (hAb : N.A b = (-κ) • N.A a) (hW0 : ∀ k, k ≠ c → N.W k j0 = 0) {lam : ℝ} (hl : 0 ≤ lam)
    (k : Fin 3) (hk : k ≠ c) (x : Point 4) :
    preact (qsZ N j0 a b c μ κ lam) k x =
      preact N k (qs (-(N.A a 2) / N.A a 1) (-(N.A a 3) / N.A a 1) lam x) := by
  unfold preact
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [qsZ_A, qsZ_W, if_neg hk]
  by_cases hj0 : j = j0
  · have h1 : ¬(j = a ∨ j = b) := by
      rintro (h | h)
      · exact h0a (hj0 ▸ h)
      · exact h0b (hj0 ▸ h)
    rw [if_neg h1, if_pos (Or.inl hj0), hj0, hW0 k hk, zero_mul, zero_mul]
  by_cases hja : j = a
  · rw [if_pos (Or.inl hja), if_pos (Or.inr (Or.inl hja)), hja, lin_a_qs hα hAa0, rmn hl]
    ring
  by_cases hjb : j = b
  · rw [if_pos (Or.inr hjb), if_pos (Or.inr (Or.inr hjb)), hjb, lin_b_qs hα hAa0 hAb, rmn hl]
    ring
  have h1 : ¬(j = a ∨ j = b) := by rintro (h | h) <;> contradiction
  have h2 : ¬(j = j0 ∨ j = a ∨ j = b) := by rintro (h | h | h) <;> contradiction
  rw [if_neg h1, if_neg h2, lin_qsRow]

theorem qsZ_c {ca : ℝ} (h0a : j0 ≠ a) (h0b : j0 ≠ b) (hab : a ≠ b) (hα : N.A a 1 ≠ 0)
    (hAa0 : N.A a 0 = 0) (hAb : N.A b = (-κ) • N.A a) (hκ : 0 < κ)
    (hA : N.A j0 = ![ca, -ca, 0, 0]) (hca : 0 < ca) (hWc : N.W c j0 = μ / ca)
    (hc : ∀ x, preact N c x = μ * (max (x 0) (x 1) - max (x 2) (x 3))) {lam : ℝ} (hl : 0 ≤ lam)
    (x : Point 4) :
    preact (qsZ N j0 a b c μ κ lam) c x = μ * (max (x 0) (x 1) - max (x 2) (x 3)) := by
  have hrest := rest_of hA hca hWc hc
  set S := qs (-(N.A a 2) / N.A a 1) (-(N.A a 3) / N.A a 1) lam with hS
  have hterm : ∀ j, (if j = j0 then 0 else (qsZ N j0 a b c μ κ lam).W c j *
      relu (lin ((qsZ N j0 a b c μ κ lam).A j) x)) =
      (if j = j0 then 0 else N.W c j * relu (lin (N.A j) (S x))) +
        ((if j = a then μ * (1 - lam) / N.A a 1 * relu (lin (N.A a) x) else 0) +
         (if j = b then -(μ * (1 - lam) / N.A a 1 * relu (-lin (N.A a) x)) else 0)) := by
    intro j
    rw [qsZ_A, qsZ_W, if_pos rfl]
    by_cases hj0 : j = j0
    · have h1 : j ≠ a := fun h => h0a (hj0 ▸ h)
      have h2 : j ≠ b := fun h => h0b (hj0 ▸ h)
      rw [if_pos hj0, if_pos hj0, if_neg h1, if_neg h2]
      ring
    by_cases hja : j = a
    · have h2 : j ≠ b := fun h => hab (hja ▸ h)
      rw [if_neg hj0, if_neg hj0, if_pos hja, if_pos (Or.inr (Or.inl hja)), if_pos hja,
        if_neg h2, hja, hS, lin_a_qs hα hAa0, rmn hl]
      ring
    by_cases hjb : j = b
    · rw [if_neg hj0, if_neg hj0, if_neg hja, if_pos hjb, if_pos (Or.inr (Or.inr hjb)),
        if_neg hja, if_pos hjb, hjb, hS, lin_b_qs hα hAa0 hAb, rmn hl, hAb, lin_smul_left,
        show -κ * lin (N.A a) x = κ * -lin (N.A a) x by ring, relu_mul_pos hκ]
      field_simp
      ring
    · have h2 : ¬(j = j0 ∨ j = a ∨ j = b) := by rintro (h | h | h) <;> contradiction
      rw [if_neg hj0, if_neg hj0, if_neg hja, if_neg hjb, if_neg h2, if_neg hja, if_neg hjb,
        lin_qsRow]
      ring
  unfold preact
  rw [show ∑ j, (qsZ N j0 a b c μ κ lam).W c j * relu (lin ((qsZ N j0 a b c μ κ lam).A j) x) =
      (qsZ N j0 a b c μ κ lam).W c j0 * relu (lin ((qsZ N j0 a b c μ κ lam).A j0) x) +
      ∑ j, (if j = j0 then 0 else (qsZ N j0 a b c μ κ lam).W c j *
        relu (lin ((qsZ N j0 a b c μ κ lam).A j) x)) by rw [sum_if_ne]; ring]
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
    if_pos (Finset.mem_univ _), hrest (S x)]
  have e1 : (qsZ N j0 a b c μ κ lam).W c j0 = μ / ca := by
    rw [qsZ_W, if_pos rfl, if_neg h0a, if_neg h0b, hWc]
  have e2 : (qsZ N j0 a b c μ κ lam).A j0 = N.A j0 := by
    rw [qsZ_A, if_pos (Or.inl rfl)]
  rw [e1, e2, hA, lin4, show ca * x 0 + -ca * x 1 + 0 * x 2 + 0 * x 3 = ca * (x 0 - x 1) by ring,
    relu_mul_pos hca, hS, qs, v41, v42, v43, max_rel (x 0) (x 1)]
  have e3 : relu (lin (N.A a) x) - relu (-lin (N.A a) x) =
      N.A a 1 * x 1 + N.A a 2 * x 2 + N.A a 3 * x 3 := by
    rw [relu_sub_relu_neg, lin_exp, hAa0]; ring
  have hα1 : N.A a 1 * (N.A a 1)⁻¹ = 1 := mul_inv_cancel hα
  have hca1 : ca * ca⁻¹ = 1 := mul_inv_cancel hca.ne'
  linear_combination (μ * (1 - lam) / N.A a 1) * e3 + (μ * relu (x 0 - x 1)) * hca1 +
    (μ * (1 - lam) * x 1) * hα1

theorem qsZ_base (h0a : j0 ≠ a) (h0b : j0 ≠ b) (hα : N.A a 1 ≠ 0) (hAa0 : N.A a 0 = 0)
    (hAb : N.A b = (-κ) • N.A a) (hW0 : ∀ k, k ≠ c → N.W k j0 = 0) {n m : Fin 3} (hnc : n ≠ c)
    (hmc : m ≠ c)
    (hbase : ∀ x, N.d n * relu (preact N n x) + N.d m * relu (preact N m x) = max (x 2) (x 3))
    {lam : ℝ} (hl : 0 ≤ lam) (x : Point 4) :
    (qsZ N j0 a b c μ κ lam).d n * relu (preact (qsZ N j0 a b c μ κ lam) n x) +
      (qsZ N j0 a b c μ κ lam).d m * relu (preact (qsZ N j0 a b c μ κ lam) m x) =
        max (x 2) (x 3) := by
  rw [qsZ_preact_other h0a h0b hα hAa0 hAb hW0 hl n hnc,
    qsZ_preact_other h0a h0b hα hAa0 hAb hW0 hl m hmc, qsZ_d, hbase, qs, v42, v43]

lemma qsZ_one (h0a : j0 ≠ a) (h0b : j0 ≠ b) (hα : N.A a 1 ≠ 0) :
    qsZ N j0 a b c μ κ 1 = N := by
  refine WipZ5.znet_ext (funext fun j => ?_) (funext fun k => funext fun j => ?_) rfl
  · rw [qsZ_A]
    split_ifs
    · rfl
    · conv_rhs => rw [vec4_eta (N.A j)]
      simp only [qsRow, one_mul, sub_self, zero_mul, add_zero]
  · rw [qsZ_W]
    split_ifs with h1 h2 h3 h4
    · rw [h1, h2]; ring
    · rw [h1, h3]; ring
    · rw [h1]
    · ring
    · rfl

lemma continuous_qsRow (u2 u3 : ℝ) (A : Point 4) : Continuous fun lam : ℝ => qsRow u2 u3 lam A :=
  continuous_vec4 continuous_const (continuous_id.mul continuous_const)
    (continuous_const.add (((continuous_const.sub continuous_id).mul continuous_const).mul
      continuous_const))
    (continuous_const.add (((continuous_const.sub continuous_id).mul continuous_const).mul
      continuous_const))

/-- **The planarizing path.** -/
theorem qs_component {ca : ℝ} (hex : ∀ x, N.eval x = Maximum 4 x) (h0a : j0 ≠ a)
    (h0b : j0 ≠ b) (hab : a ≠ b) (hα : N.A a 1 ≠ 0) (hAa0 : N.A a 0 = 0)
    (hAb : N.A b = (-κ) • N.A a) (hκ : 0 < κ) (hA : N.A j0 = ![ca, -ca, 0, 0]) (hca : 0 < ca)
    (hWc : N.W c j0 = μ / ca) (hW0 : ∀ k, k ≠ c → N.W k j0 = 0) (hμ : 0 < μ)
    (hd : N.d c * μ = 1)
    (hc : ∀ x, preact N c x = μ * (max (x 0) (x 1) - max (x 2) (x 3))) {n m : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) :
    ∃ hex0 : ∀ x, (qsZ N j0 a b c μ κ 0).eval x = Maximum 4 x,
      (ConnectedComponents.mk (quotientMk (WipZ5.zfib N hex)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
        ConnectedComponents.mk (quotientMk (WipZ5.zfib (qsZ N j0 a b c μ κ 0) hex0)) := by
  have hbase := base_of_exact N hnm hnc hmc hμ hd hex hc
  have hex' : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x, (qsZ N j0 a b c μ κ t).eval x = Maximum 4 x :=
    fun t ht _ x => exact_of_parts (qsZ N j0 a b c μ κ t) hnm hnc hmc hμ
      (by rw [qsZ_d]; exact hd) (qsZ_base h0a h0b hα hAa0 hAb hW0 hnc hmc hbase ht)
      (qsZ_c h0a h0b hab hα hAa0 hAb hκ hA hca hWc hc ht) x
  refine ⟨hex' 0 le_rfl zero_le_one, ?_⟩
  have hp := WipZ5.zpath (fun t => qsZ N j0 a b c μ κ t) ?_ ?_ continuous_const hex'
  · have e1 : WipZ5.zfib N hex = WipZ5.zfib (qsZ N j0 a b c μ κ 1) (hex' 1 zero_le_one le_rfl) :=
      WipZ5.zfib_congr (qsZ_one h0a h0b hα).symm hex _
    rw [e1]
    exact hp.symm
  · refine continuous_pi fun j => ?_
    show Continuous fun t : ℝ => (if j = j0 ∨ j = a ∨ j = b then N.A j else
      qsRow (-(N.A a 2) / N.A a 1) (-(N.A a 3) / N.A a 1) t (N.A j))
    split_ifs
    · exact continuous_const
    · exact continuous_qsRow _ _ _
  · refine continuous_pi fun k => continuous_pi fun j => ?_
    show Continuous fun t : ℝ => (if k = c then
       (if j = a then t * N.W c a + μ * (1 - t) / N.A a 1
        else if j = b then t * N.W c b - μ * (1 - t) / (N.A a 1 * κ) else N.W c j)
     else (if j = a ∨ j = b then t * N.W k j else N.W k j))
    split_ifs
    · exact (continuous_id.mul continuous_const).add
        ((continuous_const.mul (continuous_const.sub continuous_id)).div_const _)
    · exact (continuous_id.mul continuous_const).sub
        ((continuous_const.mul (continuous_const.sub continuous_id)).div_const _)
    · exact continuous_const
    · exact continuous_id.mul continuous_const
    · exact continuous_const

/-! ## The network at `λ = 0` -/

lemma qsZ0_A_other (j : Fin 7) (hj : ¬(j = j0 ∨ j = a ∨ j = b)) :
    (qsZ N j0 a b c μ κ 0).A j = ![N.A j 0, 0, N.A j 2 + N.A j 1 * (-(N.A a 2) / N.A a 1),
      N.A j 3 + N.A j 1 * (-(N.A a 3) / N.A a 1)] := by
  rw [qsZ_A, if_neg hj, qsRow]
  simp only [zero_mul, sub_zero, one_mul]

lemma qsZ0_A_keep (j : Fin 7) (hj : j = j0 ∨ j = a ∨ j = b) :
    (qsZ N j0 a b c μ κ 0).A j = N.A j := by
  rw [qsZ_A, if_pos hj]

lemma qsZ0_Wa (k : Fin 3) (hk : k ≠ c) : (qsZ N j0 a b c μ κ 0).W k a = 0 := by
  rw [qsZ_W, if_neg hk, if_pos (Or.inl rfl), zero_mul]

lemma qsZ0_Wb (k : Fin 3) (hk : k ≠ c) : (qsZ N j0 a b c μ κ 0).W k b = 0 := by
  rw [qsZ_W, if_neg hk, if_pos (Or.inr rfl), zero_mul]

lemma qsZ0_Wca : (qsZ N j0 a b c μ κ 0).W c a = μ / N.A a 1 := by
  rw [qsZ_W, if_pos rfl, if_pos rfl]
  ring

lemma qsZ0_Wcb (hab : a ≠ b) : (qsZ N j0 a b c μ κ 0).W c b = -(μ / (N.A a 1 * κ)) := by
  rw [qsZ_W, if_pos rfl, if_neg hab.symm, if_pos rfl]
  ring

lemma qsZ0_W_other (k : Fin 3) (j : Fin 7) (hja : j ≠ a) (hjb : j ≠ b) :
    (qsZ N j0 a b c μ κ 0).W k j = N.W k j := by
  rw [qsZ_W]
  by_cases h1 : k = c
  · rw [if_pos h1, if_neg hja, if_neg hjb, h1]
  · have h2 : ¬(j = a ∨ j = b) := by rintro (h | h) <;> contradiction
    rw [if_neg h1, if_neg h2]

end QS

end MaxCaterpillar.Fiber.WipPP73
