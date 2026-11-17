import research.sN.fiber_counts.c64.Lift

/-! # A configuration with an exact unit comparison neuron joins a signed endpoint -/
set_option autoImplicit false
noncomputable section
namespace MaxCaterpillar.Fiber.C64
open BigOperators Frontier Function
open MaxCaterpillar.Fiber.Count65.Paired

/-- The signed endpoint with comparison `relu (A - B)` and baseline `B`. -/
def Epos (U : Fin 2 → Fin 2 → ℝ) : Cfg 4 :=
  (![comparisonRow U, baselineRow U, -baselineRow U, 0], ![1, 1, -1, 0])

/-- The signed endpoint with comparison `relu (B - A)` and baseline `A`. -/
def Eneg (U : Fin 2 → Fin 2 → ℝ) : Cfg 4 :=
  (![-comparisonRow U, leftEndpointRow U, -leftEndpointRow U, 0], ![1, 1, -1, 0])

lemma target_eq_pos (U : Fin 2 → Fin 2 → ℝ) (φ : Feat) :
    target U φ = relu (dot (comparisonRow U) φ) + dot (baselineRow U) φ := by
  unfold target
  rw [comparisonRow_eq_sub, dot_sub, relu_sub_add, max_comm]

lemma target_eq_neg (U : Fin 2 → Fin 2 → ℝ) (φ : Feat) :
    target U φ = relu (-dot (comparisonRow U) φ) + dot (leftEndpointRow U) φ := by
  unfold target
  rw [comparisonRow_eq_sub, dot_sub, neg_sub, relu_sub_add]

lemma collapse_data (L : Feat) (h3 : L 3 = -L 2) (h5 : L 5 = -L 4)
    (hc : L 2 ≠ 0 ∨ L 4 ≠ 0) :
    ∃ im p : Fin 6, L im < 0 ∧ 0 ≤ L p ∧ p ≠ 0 ∧ p ≠ 1 ∧ KFree im p := by
  by_cases h2 : L 2 = 0
  · have h4 : L 4 ≠ 0 := hc.resolve_left (not_not.mpr h2)
    rcases lt_or_gt_of_ne h4 with h | h
    · exact ⟨4, 5, h, by rw [h5]; linarith, by decide, by decide, kFree_45⟩
    · exact ⟨5, 4, by rw [h5]; linarith, h.le, by decide, by decide, kFree_54⟩
  · rcases lt_or_gt_of_ne h2 with h | h
    · exact ⟨2, 3, h, by rw [h3]; linarith, by decide, by decide, kFree_23⟩
    · exact ⟨3, 2, by rw [h3]; linarith, h.le, by decide, by decide, kFree_32⟩

lemma baseline_code_ne (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) :
    baselineRow U 2 ≠ 0 ∨ baselineRow U 4 ≠ 0 := by
  obtain ⟨h1, h2, _, h4⟩ := inverseCode_rightInverse U hU
  by_contra hc
  push_neg at hc
  obtain ⟨c1, c2⟩ := hc
  change inverseCode U 1 0 = 0 at c1
  change inverseCode U 1 1 = 0 at c2
  rw [c1, mul_zero, add_zero] at h1
  rw [c2, mul_zero, add_zero] at h2 h4
  have hU00 : U 0 0 ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at h1
    norm_num at h1
  have hR : inverseCode U 0 1 = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hU00
    · exact h
  rw [hR, mul_zero] at h4
  norm_num at h4

lemma left_code_ne (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) :
    leftEndpointRow U 2 ≠ 0 ∨ leftEndpointRow U 4 ≠ 0 := by
  obtain ⟨h1, _, h3, h4⟩ := inverseCode_rightInverse U hU
  by_contra hc
  push_neg at hc
  obtain ⟨c1, c2⟩ := hc
  change inverseCode U 0 0 = 0 at c1
  change inverseCode U 0 1 = 0 at c2
  rw [c1, mul_zero, zero_add] at h1 h3
  rw [c2, mul_zero, zero_add] at h4
  have hR : inverseCode U 1 0 ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at h1
    norm_num at h1
  have hU11 : U 1 1 = 0 := by
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · exact absurd h hR
  rw [hU11, zero_mul] at h4
  norm_num at h4

/-- If the leading neuron and a linear form `L` add up to the target, the other three
neurons can be moved to the signed pair `relu L - relu (-L)` and an unused neuron. -/
theorem unit_atom_general (U : Fin 2 → Fin 2 → ℝ) (W : Fin 4 → Feat) (w : Fin 4 → ℝ)
    (hex : ExactK U W w) (L : Feat)
    (hat : ∀ φ, InK φ → w 0 * relu (dot (W 0) φ) + dot L φ = target U φ)
    (ip im p : Fin 6) (hip : ip = 0 ∨ ip = 1) (hLip : 0 < L ip) (hLim : L im < 0)
    (hLp : 0 ≤ L p) (hpip : p ≠ ip) (hfree : KFree im p) :
    Conn U (W, w) (![W 0, L, -L, 0], ![w 0, 1, -1, 0]) := by
  classical
  have hsum : ∀ f : Fin 4 → ℝ, ∑ k in ({1, 2, 3} : Finset (Fin 4)), f k = f 1 + f 2 + f 3 := by
    intro f
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hS : ∀ φ, InK φ →
      ∑ k in ({1, 2, 3} : Finset (Fin 4)), w k * relu (dot (W k) φ) = dot L φ := by
    intro φ hφ
    have h1 := hex φ hφ
    unfold KSum at h1
    rw [Fin.sum_univ_four] at h1
    rw [hsum]
    have h2 := hat φ hφ
    linarith
  have hc := collapse U W w hex {1, 2, 3} L ip im p hip hLip hLim hLp hpip hfree hS
  have hmem : ∀ i : Fin 3, i.succ ∈ ({1, 2, 3} : Finset (Fin 4)) := by decide
  have e1 : (fun k => if k ∈ ({1, 2, 3} : Finset (Fin 4)) then
        colRow L (W k ip / L ip) (W k im / (-L im)) else W k) =
      liftW (W 0) L (fun i => W i.succ ip / L ip) (fun i => W i.succ im / (-L im)) := by
    funext k
    refine Fin.cases ?_ ?_ k
    · rw [if_neg (by decide)]
      rfl
    · intro i
      rw [if_pos (hmem i)]
      rfl
  have e2 : liftw (w 0) (fun i => w i.succ) = w := by
    funext k
    refine Fin.cases ?_ ?_ k
    · rfl
    · intro i
      rfl
  rw [e1] at hc
  have hc' : Conn U (W, w) (liftW (W 0) L (fun i => W i.succ ip / L ip)
      (fun i => W i.succ im / (-L im)), liftw (w 0) (fun i => w i.succ)) := by
    rw [e2]
    exact hc
  have hex' := hc'.exact_iff'.mp hex
  have hsol : Sol2 (fun i => W i.succ ip / L ip) (fun i => W i.succ im / (-L im))
      (fun i => w i.succ) := by
    intro ρ ν hρ hν
    obtain ⟨φ, hφ, h1, h2⟩ := quadrant_point L ip im p hip hLip hLim hpip hfree ρ ν hρ hν
    have h3 := hex' φ hφ
    change KSum (liftW (W 0) L (fun i => W i.succ ip / L ip)
      (fun i => W i.succ im / (-L im))) (liftw (w 0) (fun i => w i.succ)) φ = target U φ at h3
    rw [KSum_lift, h1, h2] at h3
    have h4 := hat φ hφ
    have h5 := dot_posPart_sub L φ
    rw [h1, h2] at h5
    linarith
  have hl := conn_lift U (W 0) (w 0) L hat (sol2_conn_can3 _ _ _ hsol)
  have e3 : liftW (W 0) L can3.1 can3.2.1 = ![W 0, L, -L, 0] := by
    funext k
    refine Fin.cases ?_ ?_ k
    · rfl
    · intro i
      fin_cases i
      · show colRow L 1 (-1) = L
        funext c
        have := posPart_sub_negPart L c
        show 1 * posPart L c + -1 * negPart L c = L c
        linarith
      · show colRow L (-1) 1 = -L
        funext c
        have := posPart_sub_negPart L c
        show -1 * posPart L c + 1 * negPart L c = -L c
        linarith
      · show colRow L 0 0 = 0
        funext c
        show 0 * posPart L c + 0 * negPart L c = 0
        ring
  have e4 : liftw (w 0) can3.2.2 = ![w 0, 1, -1, 0] := by
    funext k
    refine Fin.cases ?_ ?_ k
    · rfl
    · intro i
      fin_cases i <;> rfl
  rw [e3, e4] at hl
  exact hc'.trans hl

lemma scale_first (U : Fin 2 → Fin 2 → ℝ) (r r1 r2 r3 : Feat) (w0 w1 w2 w3 c : ℝ)
    (hc : 0 < c) :
    Conn U (![c • r, r1, r2, r3], ![w0, w1, w2, w3])
      (![r, r1, r2, r3], ![w0 * c, w1, w2, w3]) := by
  have hs : ∀ k : Fin 4, 0 < (![c⁻¹, 1, 1, 1] : Fin 4 → ℝ) k := by
    intro k
    fin_cases k
    · exact inv_pos.mpr hc
    · exact one_pos
    · exact one_pos
    · exact one_pos
  have h := conn_scale U ![c • r, r1, r2, r3] ![w0, w1, w2, w3] ![c⁻¹, 1, 1, 1] hs
  have e1 : (fun k j => (![c⁻¹, 1, 1, 1] : Fin 4 → ℝ) k *
      (![c • r, r1, r2, r3] : Fin 4 → Feat) k j) = ![r, r1, r2, r3] := by
    funext k j
    fin_cases k
    · show c⁻¹ * (c * r j) = r j
      field_simp
      ring
    · show 1 * r1 j = r1 j
      ring
    · show 1 * r2 j = r2 j
      ring
    · show 1 * r3 j = r3 j
      ring
  have e2 : (fun k => (![w0, w1, w2, w3] : Fin 4 → ℝ) k / (![c⁻¹, 1, 1, 1] : Fin 4 → ℝ) k) =
      ![w0 * c, w1, w2, w3] := by
    funext k
    fin_cases k
    · show w0 / c⁻¹ = w0 * c
      rw [div_inv_eq_mul]
    · show w1 / 1 = w1
      rw [div_one]
    · show w2 / 1 = w2
      rw [div_one]
    · show w3 / 1 = w3
      rw [div_one]
  rw [e1, e2] at h
  exact h

theorem unit_atom_pos (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) (W : Fin 4 → Feat)
    (w : Fin 4 → ℝ) (hex : ExactK U W w) (α : ℝ) (hα : 0 < α)
    (h0 : W 0 = α • comparisonRow U) (hw : w 0 * α = 1) :
    Conn U (W, w) (Epos U) := by
  have hat : ∀ φ, InK φ →
      w 0 * relu (dot (W 0) φ) + dot (baselineRow U) φ = target U φ := by
    intro φ _
    rw [h0, dot_smul, relu_mul_pos hα, target_eq_pos]
    linear_combination (relu (dot (comparisonRow U) φ)) * hw
  obtain ⟨im, p, h1, h2, _, h4, h5⟩ :=
    collapse_data (baselineRow U) rfl rfl (baseline_code_ne U hU)
  have hc := unit_atom_general U W w hex (baselineRow U) hat 1 im p (Or.inr rfl)
    (by show (0:ℝ) < 1; exact one_pos) h1 h2 h4 h5
  rw [h0] at hc
  have hs := scale_first U (comparisonRow U) (baselineRow U) (-baselineRow U) 0
    (w 0) 1 (-1) 0 α hα
  rw [hw] at hs
  exact hc.trans hs

theorem unit_atom_neg (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) (W : Fin 4 → Feat)
    (w : Fin 4 → ℝ) (hex : ExactK U W w) (α : ℝ) (hα : α < 0)
    (h0 : W 0 = α • comparisonRow U) (hw : w 0 * (-α) = 1) :
    Conn U (W, w) (Eneg U) := by
  have hat : ∀ φ, InK φ →
      w 0 * relu (dot (W 0) φ) + dot (leftEndpointRow U) φ = target U φ := by
    intro φ _
    have e : α * dot (comparisonRow U) φ = (-α) * (-dot (comparisonRow U) φ) := by ring
    rw [h0, dot_smul, e, relu_mul_pos (neg_pos.mpr hα), target_eq_neg]
    linear_combination (relu (-dot (comparisonRow U) φ)) * hw
  obtain ⟨im, p, h1, h2, h3, _, h5⟩ :=
    collapse_data (leftEndpointRow U) rfl rfl (left_code_ne U hU)
  have hc := unit_atom_general U W w hex (leftEndpointRow U) hat 0 im p (Or.inl rfl)
    (by show (0:ℝ) < 1; exact one_pos) h1 h2 h3 h5
  have e : W 0 = (-α) • (-comparisonRow U) := by rw [h0, neg_smul_neg]
  rw [e] at hc
  have hs := scale_first U (-comparisonRow U) (leftEndpointRow U) (-leftEndpointRow U) 0
    (w 0) 1 (-1) 0 (-α) (neg_pos.mpr hα)
  rw [hw] at hs
  exact hc.trans hs

#print axioms unit_atom_pos
#print axioms unit_atom_neg
end MaxCaterpillar.Fiber.C64
