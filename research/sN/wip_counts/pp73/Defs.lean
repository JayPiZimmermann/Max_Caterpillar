import research.sN.wip_counts.z5.CaseB

/-! # pp73 / Defs: the comparator form and basic facts on bias-free `(7,3)` networks

* `CForm` : the shared interface of the `(7,3)` packages (copied verbatim).
* `base_of_exact`, `exact_of_parts` : for an exact network whose neuron `c` has preactivation
  `μ (max(x₀,x₁) - max(x₂,x₃))` with `d_c μ = 1`, the two other neurons compute `max(x₂,x₃)`,
  and conversely.
* `base_signs` : the two base neurons have output weights of opposite signs.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPP73

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber

def CForm (net : Network 4 7 3) : Prop :=
  net.HasZeroBiases ∧ ∃ (c : Fin 3) (j0 k0 : Fin 7) (ca cb μ : ℝ), 0 < ca ∧ 0 < cb ∧ 0 < μ ∧
    net.W₁ j0 = ![ca, -ca, 0, 0] ∧ net.W₁ k0 = ![0, 0, cb, -cb] ∧ net.w₃ c * μ = 1 ∧
    ∀ x : Fin 4 → ℝ, (∑ j, net.W₂ c j * relu (∑ i, net.W₁ j i * x i)) =
      μ * (max (x 0) (x 1) - max (x 2) (x 3))

open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (preact eval_eq_preact sum3)

/-! ## Vectors of length four -/

lemma v40 (a b c d : ℝ) : (![a, b, c, d] : Point 4) 0 = a := rfl
lemma v41 (a b c d : ℝ) : (![a, b, c, d] : Point 4) 1 = b := rfl
lemma v42 (a b c d : ℝ) : (![a, b, c, d] : Point 4) 2 = c := rfl
lemma v43 (a b c d : ℝ) : (![a, b, c, d] : Point 4) 3 = d := rfl

lemma lin_exp (A x : Point 4) : lin A x = A 0 * x 0 + A 1 * x 1 + A 2 * x 2 + A 3 * x 3 := by
  simp only [lin, Fin.sum_univ_four]

lemma lin4 (a b c d : ℝ) (x : Point 4) :
    lin ![a, b, c, d] x = a * x 0 + b * x 1 + c * x 2 + d * x 3 := by
  rw [lin_exp]; rfl

lemma vec4_eta (A : Point 4) : A = ![A 0, A 1, A 2, A 3] := by
  funext i
  fin_cases i <;> rfl

lemma vec4_ext {A : Point 4} {a b c d : ℝ} (h0 : A 0 = a) (h1 : A 1 = b) (h2 : A 2 = c)
    (h3 : A 3 = d) : A = ![a, b, c, d] := by
  rw [vec4_eta A, h0, h1, h2, h3]

lemma continuous_vec4 {f0 f1 f2 f3 : ℝ → ℝ} (h0 : Continuous f0) (h1 : Continuous f1)
    (h2 : Continuous f2) (h3 : Continuous f3) :
    Continuous fun t => (![f0 t, f1 t, f2 t, f3 t] : Point 4) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  exacts [h0, h1, h2, h3]

/-! ## ReLU facts -/

lemma rmn {t : ℝ} (ht : 0 ≤ t) (u : ℝ) : relu (t * u) = t * relu u := by
  rcases eq_or_lt_of_le ht with h | h
  · rw [← h, zero_mul, zero_mul, relu_of_nonpos le_rfl]
  · exact relu_mul_pos h u

lemma relu_of_mu {d μ : ℝ} (hμ : 0 < μ) (hd : d * μ = 1) (z : ℝ) : d * relu (μ * z) = relu z := by
  rw [relu_mul_pos hμ, ← mul_assoc, hd, one_mul]

lemma max_rel (p q : ℝ) : max p q = q + relu (p - q) := by
  have := relu_sub_add q p
  rw [max_comm]
  linarith

lemma relu_abs' (u : ℝ) : relu u + relu (-u) = |u| := by
  rcases le_total 0 u with h | h
  · rw [relu_of_nonneg h, relu_of_nonpos (by linarith), abs_of_nonneg h]; ring
  · rw [relu_of_nonpos h, relu_of_nonneg (by linarith), abs_of_nonpos h]; ring

/-! ## Base identity -/

theorem base_of_exact (N : ZNet 4 7 3) {n m c : Fin 3} (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c)
    {μ : ℝ} (hμ : 0 < μ) (hd : N.d c * μ = 1) (hex : ∀ x, N.eval x = Maximum 4 x)
    (hc : ∀ x, preact N c x = μ * (max (x 0) (x 1) - max (x 2) (x 3))) (x : Point 4) :
    N.d n * relu (preact N n x) + N.d m * relu (preact N m x) = max (x 2) (x 3) := by
  have e := hex x
  rw [eval_eq_preact, sum3 _ hnm hnc hmc, hc x, relu_of_mu hμ hd, Maximum_four] at e
  have e2 := max_rel (max (x 0) (x 1)) (max (x 2) (x 3))
  linarith

theorem exact_of_parts (N : ZNet 4 7 3) {n m c : Fin 3} (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c)
    {μ : ℝ} (hμ : 0 < μ) (hd : N.d c * μ = 1)
    (hbase : ∀ x, N.d n * relu (preact N n x) + N.d m * relu (preact N m x) = max (x 2) (x 3))
    (hc : ∀ x, preact N c x = μ * (max (x 0) (x 1) - max (x 2) (x 3))) (x : Point 4) :
    N.eval x = Maximum 4 x := by
  rw [eval_eq_preact, sum3 _ hnm hnc hmc, hc x, relu_of_mu hμ hd, hbase x, Maximum_four]
  have e2 := max_rel (max (x 0) (x 1)) (max (x 2) (x 3))
  linarith

lemma exists_nm (c : Fin 3) : ∃ n m : Fin 3, n ≠ m ∧ n ≠ c ∧ m ≠ c := by
  fin_cases c
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

theorem base_signs (N : ZNet 4 7 3) {n m : Fin 3}
    (hbase : ∀ x, N.d n * relu (preact N n x) + N.d m * relu (preact N m x) = max (x 2) (x 3)) :
    (0 < N.d n ∧ N.d m < 0) ∨ (0 < N.d m ∧ N.d n < 0) := by
  have e1 := hbase (![0, 0, 1, 0] : Point 4)
  have e2 := hbase (![0, 0, -1, -1] : Point 4)
  rw [v42, v43, max_eq_left zero_le_one] at e1
  rw [v42, v43, max_self] at e2
  have r1 := relu_nonneg (preact N n (![0, 0, 1, 0] : Point 4))
  have r2 := relu_nonneg (preact N m (![0, 0, 1, 0] : Point 4))
  have r3 := relu_nonneg (preact N n (![0, 0, -1, -1] : Point 4))
  have r4 := relu_nonneg (preact N m (![0, 0, -1, -1] : Point 4))
  have hpos : 0 < N.d n ∨ 0 < N.d m := by
    by_contra h
    push_neg at h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h.1 r1, mul_nonpos_of_nonpos_of_nonneg h.2 r2]
  have hneg : N.d n < 0 ∨ N.d m < 0 := by
    by_contra h
    push_neg at h
    nlinarith [mul_nonneg h.1 r3, mul_nonneg h.2 r4]
  rcases hpos with hp | hp <;> rcases hneg with hn | hn
  · linarith
  · exact Or.inl ⟨hp, hn⟩
  · exact Or.inr ⟨hp, hn⟩
  · linarith

/-! ## Sums over the seven rows -/

lemma sum_split3 (f : Fin 7 → ℝ) {j0 a b : Fin 7} (h0a : j0 ≠ a) (h0b : j0 ≠ b) (hab : a ≠ b) :
    ∑ j, f j = f j0 + f a + f b + ∑ j, (if j = j0 ∨ j = a ∨ j = b then 0 else f j) := by
  have e : ∀ j, f j = (if j = j0 then f j0 else 0) + (if j = a then f a else 0) +
      (if j = b then f b else 0) + (if j = j0 ∨ j = a ∨ j = b then 0 else f j) := by
    intro j
    by_cases e1 : j = j0
    · subst e1; simp [h0a, h0b]
    by_cases e2 : j = a
    · subst e2; simp [e1, hab]
    by_cases e3 : j = b
    · subst e3; simp [e1, e2]
    simp [e1, e2, e3]
  conv_lhs => rw [Finset.sum_congr rfl fun j _ => e j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end MaxCaterpillar.Fiber.WipPP73
