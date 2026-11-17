import MaxCaterpillar.Frontier.Basic

/-! # The two-neuron base identity

Pure real analysis. For positively homogeneous `N1 N2` and a nonzero linear `X` on a real
module, the identity
`relu (N1 e + α1 q + γ1 r) - relu (N2 e + α2 q + γ2 r) = r + X e` for all `q r ≥ 0`
forces the signed form or the split/hybrid form. Converses are pointwise lemmas.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.C63

open MaxCaterpillar.Frontier

lemma relu_eq_of_pos {a : ℝ} (h : 0 < relu a) : relu a = a := by
  rcases le_total 0 a with h' | h'
  · exact relu_of_nonneg h'
  · rw [relu_of_nonpos h'] at h
    exact absurd h (lt_irrefl 0)

lemma nonpos_of_relu_eq_zero {a : ℝ} (h : relu a = 0) : a ≤ 0 := by
  by_contra hn
  push_neg at hn
  rw [relu_of_nonneg hn.le] at h
  linarith

lemma le_relu (a : ℝ) : a ≤ relu a := le_max_right _ _

/-! ## Converse pointwise identities -/

lemma signed_pointwise (x n r : ℝ) (h1 : x < 0 → n = -x) (h2 : 0 ≤ x → n ≤ 0)
    (hr : 0 ≤ r) : relu (x + r) - relu (n - r) = r + x := by
  rcases lt_or_le x 0 with hx | hx
  · rw [h1 hx]
    have h := relu_sub_relu_neg (x + r)
    have e : -(x + r) = -x - r := by ring
    rw [e] at h
    linarith
  · have hn := h2 hx
    rw [relu_of_nonneg (by linarith), relu_of_nonpos (by linarith)]
    ring

lemma split_pointwise (n1 n2 A g q r : ℝ) (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2) (hA : 0 ≤ A)
    (hg : 0 ≤ g) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    relu (n1 + A * q + (1 + g) * r) - relu (n2 + A * q + g * r) = r + (n1 - n2) := by
  have h1 : 0 ≤ A * q := mul_nonneg hA hq
  have h2 : 0 ≤ g * r := mul_nonneg hg hr
  rw [relu_of_nonneg (by nlinarith), relu_of_nonneg (by nlinarith)]
  ring

lemma hybrid_pointwise (x n1 n2 r : ℝ) (h : n1 = x + relu n2) (hn1 : 0 ≤ n1) (hr : 0 ≤ r) :
    relu (n1 + r) - relu n2 = r + x := by
  rw [relu_of_nonneg (by linarith)]
  linarith

/-! ## Classification -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The signed form of a base pair. -/
def SignedBase (N1 N2 X : E → ℝ) (α1 γ1 α2 γ2 : ℝ) : Prop :=
  γ2 = -1 ∧ γ1 = 1 ∧ α1 = 0 ∧ α2 = 0 ∧ (∀ e, N1 e = X e) ∧
    (∀ e, X e < 0 → N2 e = -X e) ∧ (∀ e, 0 ≤ X e → N2 e ≤ 0)

/-- The split/hybrid form of a base pair. -/
def SplitBase (N1 N2 X : E → ℝ) (α1 γ1 α2 γ2 : ℝ) : Prop :=
  0 ≤ γ2 ∧ γ1 = 1 + γ2 ∧ α1 = α2 ∧ 0 ≤ α2 ∧ (∀ e, 0 ≤ N1 e) ∧
    (∀ e, N1 e = X e + relu (N2 e)) ∧ ((∀ e, 0 ≤ N2 e) ∨ (γ2 = 0 ∧ α2 = 0))

theorem base_classification (N1 N2 X : E → ℝ) (α1 γ1 α2 γ2 : ℝ)
    (hN1 : ∀ c : ℝ, 0 ≤ c → ∀ e, N1 (c • e) = c * N1 e)
    (hN2 : ∀ c : ℝ, 0 ≤ c → ∀ e, N2 (c • e) = c * N2 e)
    (hX : ∀ (c : ℝ) (e : E), X (c • e) = c * X e)
    (hX0 : ∃ e, X e ≠ 0)
    (hid : ∀ e q r, 0 ≤ q → 0 ≤ r →
      relu (N1 e + α1 * q + γ1 * r) - relu (N2 e + α2 * q + γ2 * r) = r + X e) :
    SignedBase N1 N2 X α1 γ1 α2 γ2 ∨ SplitBase N1 N2 X α1 γ1 α2 γ2 := by
  have z1 : N1 0 = 0 := by
    have h := hN1 0 le_rfl 0
    rw [zero_smul, zero_mul] at h
    exact h
  have z2 : N2 0 = 0 := by
    have h := hN2 0 le_rfl 0
    rw [zero_smul, zero_mul] at h
    exact h
  have zX : X 0 = 0 := by
    have h := hX 0 0
    rw [zero_smul, zero_mul] at h
    exact h
  have hg : relu γ1 - relu γ2 = 1 := by
    have h := hid 0 0 1 le_rfl zero_le_one
    rw [z1, z2, zX] at h
    simpa using h
  obtain ⟨e0, he0⟩ := hX0
  -- a point with `X = -1` and one with `X = 1`
  let em : E := (-(1 / X e0)) • e0
  let ep : E := (1 / X e0) • e0
  have hem : X em = -1 := by
    show X ((-(1 / X e0)) • e0) = -1
    rw [hX]
    field_simp
  have hep : X ep = 1 := by
    show X ((1 / X e0) • e0) = 1
    rw [hX]
    field_simp
  -- specializations with `q = 0`
  have hid0 : ∀ e r, 0 ≤ r → relu (N1 e + γ1 * r) - relu (N2 e + γ2 * r) = r + X e := by
    intro e r hr
    have h := hid e 0 r le_rfl hr
    simpa using h
  have hid00 : ∀ e, relu (N1 e) - relu (N2 e) = X e := by
    intro e
    have h := hid0 e 0 le_rfl
    simpa using h
  have hidq : ∀ e q, 0 ≤ q → relu (N1 e + α1 * q) - relu (N2 e + α2 * q) = X e := by
    intro e q hq
    have h := hid e q 0 hq le_rfl
    simpa using h
  rcases lt_or_le γ2 0 with hγ | hγ
  · -- signed case
    left
    have hγ1 : γ1 = 1 := by
      rw [relu_of_nonpos hγ.le, sub_zero] at hg
      have hp : 0 < relu γ1 := by rw [hg]; exact one_pos
      rw [relu_eq_of_pos hp] at hg
      exact hg
    have hA1 : ∀ e, N1 e = X e := by
      intro e
      let r : ℝ := max 0 (N2 e / (-γ2)) + |X e| + 1
      have hm0 : 0 ≤ max 0 (N2 e / (-γ2)) := le_max_left _ _
      have hm1 : N2 e / (-γ2) ≤ max 0 (N2 e / (-γ2)) := le_max_right _ _
      have habs : 0 ≤ |X e| := abs_nonneg _
      have habs' : -X e ≤ |X e| := neg_le_abs_self _
      have hr0 : 0 ≤ r := by
        show 0 ≤ max 0 (N2 e / (-γ2)) + |X e| + 1
        linarith
      have hrge : N2 e / (-γ2) ≤ r := by
        show N2 e / (-γ2) ≤ max 0 (N2 e / (-γ2)) + |X e| + 1
        linarith
      have hneg : N2 e + γ2 * r ≤ 0 := by
        have h := (div_le_iff (neg_pos.mpr hγ)).mp hrge
        linarith
      have hrX : 0 < r + X e := by
        show 0 < max 0 (N2 e / (-γ2)) + |X e| + 1 + X e
        linarith
      have h := hid0 e r hr0
      rw [relu_of_nonpos hneg, sub_zero, hγ1, one_mul] at h
      have hp : 0 < relu (N1 e + r) := by rw [h]; exact hrX
      rw [relu_eq_of_pos hp] at h
      linarith
    have hNm : N2 em = 1 := by
      have h := hid00 em
      rw [hA1 em, hem, relu_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)] at h
      have hp : 0 < relu (N2 em) := by linarith
      rw [relu_eq_of_pos hp] at h
      linarith
    have hγ2 : γ2 = -1 := by
      have h := hid0 em (1 / 2) (by norm_num)
      rw [hA1 em, hem, hNm, hγ1] at h
      rw [relu_of_nonpos (by norm_num : (-1 : ℝ) + 1 * (1 / 2) ≤ 0)] at h
      have hp : 0 < relu (1 + γ2 * (1 / 2)) := by linarith
      rw [relu_eq_of_pos hp] at h
      linarith
    have hA3a : ∀ e, X e < 0 → N2 e = -X e := by
      intro e hx
      have h := hid00 e
      rw [hA1 e, relu_of_nonpos hx.le] at h
      have hp : 0 < relu (N2 e) := by linarith
      rw [relu_eq_of_pos hp] at h
      linarith
    have hA3b : ∀ e, 0 ≤ X e → N2 e ≤ 0 := by
      intro e hx
      have h := hid00 e
      rw [hA1 e, relu_of_nonneg hx] at h
      exact nonpos_of_relu_eq_zero (by linarith)
    have hα2 : α2 = 0 := by
      let c : ℝ := |α1| + |α2| + 1
      have hc0 : 0 ≤ c := by
        show 0 ≤ |α1| + |α2| + 1
        positivity
      have hc1 : α1 < c := by
        show α1 < |α1| + |α2| + 1
        linarith [le_abs_self α1, abs_nonneg α2]
      have hc2 : -α2 < c := by
        show -α2 < |α1| + |α2| + 1
        linarith [neg_le_abs_self α2, abs_nonneg α1]
      have hXe : X (c • em) = -c := by rw [hX, hem]; ring
      have hN2e : N2 (c • em) = c := by rw [hN2 c hc0, hNm]; ring
      have h := hidq (c • em) 1 zero_le_one
      rw [hA1, hXe, hN2e, mul_one, mul_one, relu_of_nonpos (by linarith),
        relu_of_nonneg (by linarith)] at h
      linarith
    have hα1le : α1 ≤ 0 := by
      have h := hidq 0 1 zero_le_one
      rw [z1, z2, zX, hα2] at h
      simp only [zero_add, mul_one, mul_zero] at h
      have h0 : relu (0 : ℝ) = 0 := relu_of_nonneg le_rfl
      rw [h0, sub_zero] at h
      exact nonpos_of_relu_eq_zero h
    have hα1 : α1 = 0 := by
      let c : ℝ := |α1| + 1
      have hc0 : 0 ≤ c := by
        show 0 ≤ |α1| + 1
        positivity
      have hc1 : 0 ≤ c + α1 := by
        show 0 ≤ |α1| + 1 + α1
        linarith [neg_le_abs_self α1]
      have hXe : X (c • ep) = c := by rw [hX, hep]; ring
      have hN2e : N2 (c • ep) ≤ 0 := hA3b _ (by rw [hXe]; exact hc0)
      have h := hidq (c • ep) 1 zero_le_one
      rw [hA1, hXe, hα2, mul_one, zero_mul, add_zero, relu_of_nonpos hN2e,
        relu_of_nonneg hc1] at h
      linarith
    exact ⟨hγ2, hγ1, hα1, hα2, hA1, hA3a, hA3b⟩
  · -- split / hybrid case
    right
    have hγ1 : γ1 = 1 + γ2 := by
      rw [relu_of_nonneg hγ] at hg
      have hp : 0 < relu γ1 := by linarith
      rw [relu_eq_of_pos hp] at hg
      linarith
    have hγ1pos : 0 < γ1 := by linarith
    have hB0 : ∀ e, 0 ≤ N1 e := by
      intro e
      by_contra hn
      push_neg at hn
      let r : ℝ := -N1 e / γ1
      have hr : 0 < r := div_pos (by linarith) hγ1pos
      have hz : N1 e + γ1 * r = 0 := by
        show N1 e + γ1 * (-N1 e / γ1) = 0
        rw [mul_div_cancel' _ hγ1pos.ne']
        ring
      have h00 := hid00 e
      rw [relu_of_nonpos hn.le] at h00
      have h := hid0 e r hr.le
      rw [hz, relu_of_nonneg le_rfl] at h
      have hnn : 0 ≤ relu (N2 e + γ2 * r) := relu_nonneg _
      have hpos : 0 < relu (N2 e) := by linarith
      have hN2 : relu (N2 e) = N2 e := relu_eq_of_pos hpos
      have hN2pos : 0 < N2 e := by rw [← hN2]; exact hpos
      have hgr : 0 ≤ γ2 * r := mul_nonneg hγ hr.le
      rw [relu_of_nonneg (by linarith)] at h
      rw [hN2] at h00
      nlinarith
    have hstar : ∀ e, N1 e = X e + relu (N2 e) := by
      intro e
      have h := hid00 e
      rw [relu_of_nonneg (hB0 e)] at h
      linarith
    -- behaviour at a point with `X = -c`
    have hminus : ∀ c : ℝ, 0 < c → N2 (c • em) = N1 (c • em) + c := by
      intro c hc
      have h := hstar (c • em)
      have hXe : X (c • em) = -c := by rw [hX, hem]; ring
      rw [hXe] at h
      have hp : 0 < relu (N2 (c • em)) := by linarith [hB0 (c • em)]
      rw [relu_eq_of_pos hp] at h
      linarith
    have hα : α1 = α2 := by
      rcases eq_or_lt_of_le hγ with h0 | hpos
      · -- γ2 = 0
        have hγ2 : γ2 = 0 := h0.symm
        have hγ11 : γ1 = 1 := by rw [hγ1, hγ2, add_zero]
        have hα1 : α1 = relu α2 := by
          let R : ℝ := |α1| + 1
          have hR : 0 ≤ R := by
            show 0 ≤ |α1| + 1
            positivity
          have hR1 : 0 ≤ α1 + R := by
            show 0 ≤ α1 + (|α1| + 1)
            linarith [neg_le_abs_self α1]
          have h := hid 0 1 R zero_le_one hR
          rw [z1, z2, zX, hγ2, hγ11] at h
          simp only [zero_add, mul_one, zero_mul, add_zero, one_mul] at h
          rw [relu_of_nonneg hR1] at h
          have hRdef : R = |α1| + 1 := rfl
          linarith
        have hα1nn : 0 ≤ α1 := by rw [hα1]; exact relu_nonneg _
        let c : ℝ := |α1| + |α2| + 1
        have hc : 0 < c := by
          show 0 < |α1| + |α2| + 1
          positivity
        have hc2 : -α2 < c := by
          show -α2 < |α1| + |α2| + 1
          linarith [neg_le_abs_self α2, abs_nonneg α1]
        have hN := hminus c hc
        have hXe : X (c • em) = -c := by rw [hX, hem]; ring
        have h := hidq (c • em) 1 zero_le_one
        have hnn := hB0 (c • em)
        rw [hN, hXe, mul_one, mul_one, relu_of_nonneg (by linarith),
          relu_of_nonneg (by linarith)] at h
        linarith
      · let R : ℝ := (|α1| + |α2|) / γ2
        have hR : 0 ≤ R := div_nonneg (by positivity) hpos.le
        have hRg : γ2 * R = |α1| + |α2| := by
          show γ2 * ((|α1| + |α2|) / γ2) = |α1| + |α2|
          rw [mul_div_cancel' _ hpos.ne']
        have h := hid 0 1 R zero_le_one hR
        rw [z1, z2, zX] at h
        simp only [zero_add, mul_one, add_zero] at h
        have e1 : γ1 * R = R + (|α1| + |α2|) := by rw [hγ1, add_mul, one_mul, hRg]
        rw [relu_of_nonneg (by rw [e1]; linarith [neg_le_abs_self α1, abs_nonneg α2]),
          relu_of_nonneg (by rw [hRg]; linarith [neg_le_abs_self α2, abs_nonneg α1])] at h
        rw [e1, hRg] at h
        linarith
    have hα2 : 0 ≤ α2 := by
      by_contra hn
      push_neg at hn
      have hN := hminus 1 one_pos
      have hnn := hB0 ((1 : ℝ) • em)
      have hXe : X ((1 : ℝ) • em) = -1 := by rw [hX, hem]; ring
      let q : ℝ := N2 ((1 : ℝ) • em) / (-α2)
      have hq : 0 ≤ q := div_nonneg (by linarith) (by linarith)
      have hz : N2 ((1 : ℝ) • em) + α2 * q = 0 := by
        show N2 ((1 : ℝ) • em) + α2 * (N2 ((1 : ℝ) • em) / (-α2)) = 0
        have hne : α2 ≠ 0 := hn.ne
        rw [div_neg, mul_neg, mul_div_cancel' _ hne]
        ring
      have h := hidq ((1 : ℝ) • em) q hq
      rw [hz, hα, relu_of_nonneg le_rfl, relu_of_nonpos (by linarith), hXe] at h
      linarith
    refine ⟨hγ, hγ1, hα, hα2, hB0, hstar, ?_⟩
    by_cases hN : ∀ e, 0 ≤ N2 e
    · exact Or.inl hN
    · right
      push_neg at hN
      obtain ⟨e, he⟩ := hN
      have hs := hstar e
      rw [relu_of_nonpos he.le, add_zero] at hs
      have hγ2 : γ2 = 0 := by
        by_contra hne
        have hpos : 0 < γ2 := lt_of_le_of_ne hγ (Ne.symm hne)
        let r : ℝ := -N2 e / γ2 + 1
        have hr : 0 ≤ r := by
          have : 0 ≤ -N2 e / γ2 := div_nonneg (by linarith) hpos.le
          show 0 ≤ -N2 e / γ2 + 1
          linarith
        have hz : N2 e + γ2 * r = γ2 := by
          show N2 e + γ2 * (-N2 e / γ2 + 1) = γ2
          rw [mul_add, mul_div_cancel' _ hpos.ne']
          ring
        have h := hid0 e r hr
        have hgr : 0 ≤ γ1 * r := mul_nonneg hγ1pos.le hr
        rw [hz, relu_of_nonneg hpos.le, relu_of_nonneg (by linarith [hB0 e]), hγ1, hs] at h
        have hz' : γ2 * r = γ2 - N2 e := by linarith
        nlinarith
      refine ⟨hγ2, ?_⟩
      by_contra hne
      have hpos : 0 < α2 := lt_of_le_of_ne hα2 (Ne.symm hne)
      let q : ℝ := -N2 e / α2
      have hq : 0 < q := div_pos (by linarith) hpos
      have hz : N2 e + α2 * q = 0 := by
        show N2 e + α2 * (-N2 e / α2) = 0
        rw [mul_div_cancel' _ hpos.ne']
        ring
      have h := hidq e q hq.le
      have hαq : 0 < α1 * q := by rw [hα]; exact mul_pos hpos hq
      rw [hz, relu_of_nonneg le_rfl, relu_of_nonneg (by linarith [hB0 e]), hs] at h
      linarith

end MaxCaterpillar.Fiber.C63
