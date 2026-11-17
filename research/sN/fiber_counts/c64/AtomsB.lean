import research.sN.fiber_counts.c64.AtomsA
import MaxCaterpillar.Fiber.Count65.Paired.ThreeAtoms

/-! # The comparison atoms of an exact (6,4) configuration -/
set_option autoImplicit false
noncomputable section
namespace MaxCaterpillar.Fiber.C64
open BigOperators Frontier Function
open MaxCaterpillar.Fiber.Count65.Paired

variable {m : ℕ}

/-- Anchor coordinates of a cone point. -/
def ca (U : Fin 2 → Fin 2 → ℝ) (φ : Feat) : ℝ :=
  inverseCode U 0 0*(φ 2-φ 3)+inverseCode U 0 1*(φ 4-φ 5)
def cb (U : Fin 2 → Fin 2 → ℝ) (φ : Feat) : ℝ :=
  inverseCode U 1 0*(φ 2-φ 3)+inverseCode U 1 1*(φ 4-φ 5)

/-- The offset of the comparison atom `k` at a cone point. -/
def off (U : Fin 2 → Fin 2 → ℝ) (W : Fin m → Feat) (k : Fin m) (φ : Feat) : ℝ :=
  -(codeIntercept W U (ca U φ) (cb U φ) k+W k 0*((cb U φ)-(ca U φ)))/W k 0

lemma dotX (U : Fin 2 → Fin 2 → ℝ) (φ : Feat) :
    dot (comparisonRow U) φ = φ 0 - φ 1 +
      (inverseCode U 0 0 - inverseCode U 1 0) * (φ 2 - φ 3) +
      (inverseCode U 0 1 - inverseCode U 1 1) * (φ 4 - φ 5) := by
  rw [dot_eq]
  show 1 * φ 0 + (-1) * φ 1 + (inverseCode U 0 0 - inverseCode U 1 0) * φ 2 +
    (-(inverseCode U 0 0 - inverseCode U 1 0)) * φ 3 +
    (inverseCode U 0 1 - inverseCode U 1 1) * φ 4 +
    (-(inverseCode U 0 1 - inverseCode U 1 1)) * φ 5 = _
  ring

lemma codeIntercept_K (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) (W : Fin m → Feat)
    (k : Fin m) (φ : Feat) (hφ : InK φ) :
    codeIntercept W U (ca U φ) (cb U φ) k =
      W k 2 * φ 2 + W k 3 * φ 3 + W k 4 * φ 4 + W k 5 * φ 5 := by
  obtain ⟨e1, e2⟩ := code_rightInverse_eval U (inverseCode U)
    (inverseCode_rightInverse U hU) (φ 2 - φ 3) (φ 4 - φ 5)
  obtain ⟨r1, r2⟩ := relu_sub_of_mul_zero (hφ.1 2) (hφ.1 3) hφ.2.1
  obtain ⟨r3, r4⟩ := relu_sub_of_mul_zero (hφ.1 4) (hφ.1 5) hφ.2.2
  unfold codeIntercept ca cb
  rw [e1, e2, r1, r2, r3, r4]

lemma atom_dot (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) (W : Fin m → Feat)
    (k : Fin m) (hsum : W k 0 + W k 1 = 0) (hα : W k 0 ≠ 0) (φ : Feat) (hφ : InK φ) :
    dot (W k) φ = W k 0 * (dot (comparisonRow U) φ - off U W k φ) := by
  have hoff : W k 0 * off U W k φ =
      -(codeIntercept W U (ca U φ) (cb U φ) k + W k 0*((cb U φ)-(ca U φ))) := by
    unfold off
    exact mul_div_cancel' _ hα
  rw [mul_sub, hoff, codeIntercept_K U hU W k φ hφ, dotX, dot_eq]
  unfold ca cb
  linear_combination (φ 1) * hsum

lemma inK_single (c : Fin 6) : InK (update (0 : Feat) c 1) := by
  fin_cases c
  · exact inK_update01 0 inK_zero 0 (Or.inl rfl) 1 zero_le_one
  · exact inK_update01 0 inK_zero 1 (Or.inr rfl) 1 zero_le_one
  · exact kFree_23 0 inK_zero rfl 1 zero_le_one
  · exact kFree_32 0 inK_zero rfl 1 zero_le_one
  · exact kFree_45 0 inK_zero rfl 1 zero_le_one
  · exact kFree_54 0 inK_zero rfl 1 zero_le_one

lemma row_of_dot (l l' : Feat) (α : ℝ) (h : ∀ φ, InK φ → dot l φ = α * dot l' φ) :
    l = α • l' := by
  funext c
  have h1 := h _ (inK_single c)
  have z1 : dot l 0 = 0 := by simp [dot]
  have z2 : dot l' 0 = 0 := by simp [dot]
  rw [dot_update_right, dot_update_right, z1, z2] at h1
  simp only [Pi.zero_apply] at h1
  show l c = α * l' c
  linarith

/-- The jump of a neuron as a comparison atom (zero unless it is one). -/
def jw (W : Fin 4 → Feat) (w : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  jumpWeights w (fun k => W k 0) (fun k => W k 1) k

lemma jw_ne {W : Fin 4 → Feat} {w : Fin 4 → ℝ} {k : Fin 4} (h : jw W w k ≠ 0) :
    W k 0 + W k 1 = 0 ∧ W k 0 ≠ 0 ∧ w k ≠ 0 :=
  (jumpWeights_ne_zero_iff w _ _ k).mp h

lemma jw_eq (W : Fin 4 → Feat) (w : Fin 4 → ℝ) (k : Fin 4) (hsum : W k 0 + W k 1 = 0) :
    jw W w k = w k * |W k 0| := by
  show (if W k 0 + W k 1 = 0 then w k else 0) * |W k 0| = _
  rw [if_pos hsum]

theorem exists_pos_slope (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) (W : Fin 4 → Feat)
    (w : Fin 4 → ℝ) (hex : ExactK U W w) : ∃ k : Fin 4, 0 < W k 0 + W k 1 := by
  have hnet := (exact_iff U hU W w).mpr hex
  have hb : (cfgNet U W w).HasZeroBiases := ⟨rfl, rfl, rfl⟩
  exact exists_positive_common_slope 0 0 w (codeIntercept W U 0 0) (fun k => W k 0)
    (fun k => W k 1) (network_two_increment_identity (cfgNet U W w) U rfl hb hnet 0 0)

theorem jw_sum (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) (W : Fin 4 → Feat)
    (w : Fin 4 → ℝ) (hex : ExactK U W w) : ∑ k, jw W w k = 1 := by
  have hnet := (exact_iff U hU W w).mpr hex
  have hb : (cfgNet U W w).HasZeroBiases := ⟨rfl, rfl, rfl⟩
  exact atomBalance_sum_weights _ _ (network_atomBalance (cfgNet U W w) U rfl hb hnet 0 0)

/-- The comparison atoms of an exact configuration: all of them are multiples of the
comparison row, or one of them is a unit multiple, or three of them switch. -/
theorem atoms_cases (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) (W : Fin 4 → Feat)
    (w : Fin 4 → ℝ) (hex : ExactK U W w) :
    (∀ k, jw W w k ≠ 0 → W k = (W k 0) • comparisonRow U) ∨
    (∃ k, jw W w k = 1 ∧ W k = (W k 0) • comparisonRow U) ∨
    (∃ k0 k1 k2 : Fin 4, k0 ≠ k1 ∧ k0 ≠ k2 ∧ k1 ≠ k2 ∧
      jw W w k0 = 1 ∧ jw W w k1 = 1 ∧ jw W w k2 = -1 ∧
      ∀ φ, InK φ → ∃ o0 o1 : ℝ, o0 * o1 = 0 ∧
        dot (W k0) φ = W k0 0 * (dot (comparisonRow U) φ - o0) ∧
        dot (W k1) φ = W k1 0 * (dot (comparisonRow U) φ - o1) ∧
        dot (W k2) φ = W k2 0 * (dot (comparisonRow U) φ - (o0 + o1))) := by
  classical
  have hnet := (exact_iff U hU W w).mpr hex
  have hb : (cfgNet U W w).HasZeroBiases := ⟨rfl, rfl, rfl⟩
  have hbal := network_effective_atomBalance (cfgNet U W w) U rfl hb hnet
  have hj : ∀ i : NetworkAtoms (cfgNet U W w), networkAtomJump (cfgNet U W w) i ≠ 0 :=
    fun i => i.property
  have hzero : (∀ a b i, networkAtomOffset (cfgNet U W w) U a b i = 0) →
      ∀ k, jw W w k ≠ 0 → W k = (W k 0) • comparisonRow U := by
    intro hz k hk
    obtain ⟨hsum, hα, _⟩ := jw_ne hk
    apply row_of_dot
    intro φ hφ
    have h0 : off U W k φ = 0 := hz (ca U φ) (cb U φ) ⟨k, hk⟩
    rw [atom_dot U hU W k hsum hα φ hφ, h0, sub_zero]
  obtain ⟨ks, hks⟩ := exists_pos_slope U hU W w hex
  have hlt : Fintype.card (NetworkAtoms (cfgNet U W w)) < Fintype.card (Fin 4) := by
    apply Fintype.card_subtype_lt (x := ks)
    intro h
    have h' : W ks 0 + W ks 1 = 0 := ((jumpWeights_ne_zero_iff _ _ _ _).mp h).1
    linarith
  rw [Fintype.card_fin] at hlt
  by_cases h3 : Fintype.card (NetworkAtoms (cfgNet U W w)) = 3
  · have hc := network_three_atom_cases (cfgNet U W w) U rfl hb hnet
      ((effectiveAtoms_card _ _ _).symm.trans h3)
    rcases hc with hz | ⟨i, hi, hzi⟩ | ⟨e, hjump, hoffs⟩
    · exact Or.inl (hzero hz)
    · right
      left
      refine ⟨i.val, hi, ?_⟩
      obtain ⟨hsum, hα, _⟩ := jw_ne (W := W) (w := w) (k := i.val) i.property
      apply row_of_dot
      intro φ hφ
      have h0 : off U W i.val φ = 0 := hzi (ca U φ) (cb U φ)
      rw [atom_dot U hU W i.val hsum hα φ hφ, h0, sub_zero]
    · right
      right
      have hne : ∀ a b : Fin 3, a ≠ b → (e a).val ≠ (e b).val :=
        fun a b hab h => hab (e.injective (Subtype.ext h))
      refine ⟨(e 0).val, (e 1).val, (e 2).val, hne 0 1 (by decide), hne 0 2 (by decide),
        hne 1 2 (by decide), hjump 0, hjump 1, hjump 2, ?_⟩
      intro φ hφ
      obtain ⟨hmul, hadd⟩ := hoffs (ca U φ) (cb U φ)
      obtain ⟨s0, a0, _⟩ := jw_ne (W := W) (w := w) (k := (e 0).val) (e 0).property
      obtain ⟨s1, a1, _⟩ := jw_ne (W := W) (w := w) (k := (e 1).val) (e 1).property
      obtain ⟨s2, a2, _⟩ := jw_ne (W := W) (w := w) (k := (e 2).val) (e 2).property
      have hadd' : off U W (e 2).val φ = off U W (e 0).val φ + off U W (e 1).val φ := hadd
      refine ⟨off U W (e 0).val φ, off U W (e 1).val φ, hmul,
        atom_dot U hU W (e 0).val s0 a0 φ hφ, atom_dot U hU W (e 1).val s1 a1 φ hφ, ?_⟩
      rw [← hadd']
      exact atom_dot U hU W (e 2).val s2 a2 φ hφ
  · have hle : Fintype.card (NetworkAtoms (cfgNet U W w)) ≤ 2 := by omega
    exact Or.inl (hzero (fun a b i =>
      offsets_zero_of_card_le_two _ _ hj (hbal a b) hle i))

#print axioms atoms_cases
end MaxCaterpillar.Fiber.C64
