import MaxCaterpillar.Fiber.Count65.Paired.PhysicalAtoms
import research.sN.fiber_counts.c63.Forms

/-! # The comparison neuron of an exact (6,3) network over a paired first matrix

Every exact zero-bias `Network 4 6 3` with first matrix `pairedRows U` has a
second-hidden-layer neuron `k0` computing `α * (max(x0,x1) - max(x2,x3))` with
`w₃ k0 * |α| = 1`. No assumption on `U` is needed here.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.C63

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Count65.Paired
  MaxCaterpillar.Fiber.Paired65

section atoms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma atomBalance_exists_zero (j f : ι → ℝ) (h : AtomBalance j f) :
    ∃ i, j i ≠ 0 ∧ f i = 0 := by
  classical
  by_contra hn
  push_neg at hn
  have h0 := h 0
  rw [if_pos rfl] at h0
  have hz : (∑ i in offsetClass f 0, j i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hji
    exact hn i hji ((mem_offsetClass f 0 i).mp hi)
  rw [hz] at h0
  exact zero_ne_one h0

lemma atomBalance_partner (j f : ι → ℝ) (h : AtomBalance j f) (i : ι)
    (hj : j i ≠ 0) (hf : f i ≠ 0) : ∃ i', i' ≠ i ∧ j i' ≠ 0 ∧ f i' = f i := by
  classical
  by_contra hn
  push_neg at hn
  have h0 := h (f i)
  rw [if_neg hf] at h0
  have hs : (∑ i' in offsetClass f (f i), j i') = j i := by
    apply Finset.sum_eq_single i
    · intro b hb hbi
      by_contra hjb
      exact hn b hbi hjb ((mem_offsetClass f (f i) b).mp hb)
    · intro hni
      exact absurd ((mem_offsetClass f (f i) i).mpr rfl) hni
  rw [hs] at h0
  exact hj h0

end atoms

lemma fin3_pigeon : ∀ i i' i'' k : Fin 3, i' ≠ i → i'' ≠ i → i'' ≠ i' →
    k = i ∨ k = i' ∨ k = i'' := by decide

lemma fin3_other : ∀ i i' k b : Fin 3, i ≠ i' → i ≠ k → i' ≠ k → b ≠ k → b = i ∨ b = i' := by
  decide

/-- **Extraction of the comparison neuron.** -/
theorem exists_comparison (n : Network 4 6 3) (U : Code) (hW : n.W₁ = pairedRows U)
    (hb : n.HasZeroBiases) (hex : ∀ x, n.eval x = Maximum 4 x) :
    ∃ k0 : Fin 3, n.W₂ k0 0 ≠ 0 ∧ n.W₂ k0 0 + n.W₂ k0 1 = 0 ∧
      n.w₃ k0 * |n.W₂ k0 0| = 1 ∧
      ∀ a b, codeIntercept n.W₂ U a b k0 = n.W₂ k0 0 * (a - b) := by
  classical
  let d := n.w₃
  let α : Fin 3 → ℝ := fun k => n.W₂ k 0
  let β : Fin 3 → ℝ := fun k => n.W₂ k 1
  let j : Fin 3 → ℝ := fun k => (if α k + β k = 0 then d k else 0) * |α k|
  let f : ℝ → ℝ → Fin 3 → ℝ := fun a b k =>
    -(codeIntercept n.W₂ U a b k + α k * (b - a)) / α k
  have hid := fun a b => network_two_increment_identity n U hW hb hex a b
  have hAB : ∀ a b, AtomBalance j (f a b) := fun a b =>
    atomBalance_of_two_increment_max a b d (codeIntercept n.W₂ U a b) α β (hid a b)
  obtain ⟨ks, hks⟩ := exists_positive_common_slope 0 0 d (codeIntercept n.W₂ U 0 0) α β
    (hid 0 0)
  have hjks : j ks = 0 := by
    show (if α ks + β ks = 0 then d ks else 0) * |α ks| = 0
    rw [if_neg hks.ne', zero_mul]
  have hα_of_j : ∀ i, j i ≠ 0 → α i ≠ 0 := by
    intro i hi h0
    apply hi
    show (if α i + β i = 0 then d i else 0) * |α i| = 0
    rw [h0, abs_zero, mul_zero]
  -- every effective atom has zero offset at every anchor
  have hZ : ∀ a b i, j i ≠ 0 → f a b i = 0 := by
    intro a b i hji
    by_contra hfi
    obtain ⟨i', hne, hji', hfi'⟩ := atomBalance_partner j (f a b) (hAB a b) i hji hfi
    obtain ⟨i'', hji'', hfi''⟩ := atomBalance_exists_zero j (f a b) (hAB a b)
    have h1 : i'' ≠ i := fun e => hfi (e ▸ hfi'')
    have h2 : i'' ≠ i' := fun e => hfi (hfi' ▸ e ▸ hfi'')
    rcases fin3_pigeon i i' i'' ks hne h1 h2 with e | e | e
    · exact hji (e ▸ hjks)
    · exact hji' (e ▸ hjks)
    · exact hji'' (e ▸ hjks)
  have hC : ∀ a b i, j i ≠ 0 → codeIntercept n.W₂ U a b i = α i * (a - b) := by
    intro a b i hji
    have h := hZ a b i hji
    have hα := hα_of_j i hji
    have h' : -(codeIntercept n.W₂ U a b i + α i * (b - a)) / α i = 0 := h
    rw [div_eq_zero_iff] at h'
    rcases h' with h' | h'
    · linarith
    · exact absurd h' hα
  obtain ⟨i0, hji0, -⟩ := atomBalance_exists_zero j (f 0 0) (hAB 0 0)
  have huniq : ∀ i, j i ≠ 0 → i = i0 := by
    intro i hji
    by_contra hne
    have hik : i ≠ ks := fun e => hji (e ▸ hjks)
    have hi0k : i0 ≠ ks := fun e => hji0 (e ▸ hjks)
    have hval : ∀ y : ℝ, d ks * relu (codeIntercept n.W₂ U y y ks) = y := by
      intro y
      have h := hid y y 0 0 le_rfl le_rfl
      have hs : (∑ k, n.w₃ k * relu (codeIntercept n.W₂ U y y k + n.W₂ k 0 * 0 +
          n.W₂ k 1 * 0)) = n.w₃ ks * relu (codeIntercept n.W₂ U y y ks + n.W₂ ks 0 * 0 +
          n.W₂ ks 1 * 0) := by
        apply Finset.sum_eq_single ks
        · intro b _ hbk
          have hjb : j b ≠ 0 := by
            rcases fin3_other i i0 ks b hne hik hi0k hbk with e | e
            · rw [e]; exact hji
            · rw [e]; exact hji0
          have hc := hC y y b hjb
          rw [hc]
          simp [relu]
        · intro hk
          exact absurd (Finset.mem_univ ks) hk
      rw [hs] at h
      simp only [add_zero, mul_zero, max_self] at h
      exact h.symm
    have hp := hval 1
    have hm := hval (-1)
    have hr1 := relu_nonneg (codeIntercept n.W₂ U 1 1 ks)
    have hr2 := relu_nonneg (codeIntercept n.W₂ U (-1) (-1) ks)
    rcases le_total 0 (d ks) with hd | hd
    · nlinarith [mul_nonneg hd hr2]
    · nlinarith [mul_nonneg (neg_nonneg.mpr hd) hr1]
  have hj1 : j i0 = 1 := by
    have h0 := hAB 0 0 0
    rw [if_pos rfl] at h0
    have hs : (∑ i in offsetClass (f 0 0) 0, j i) = j i0 := by
      apply Finset.sum_eq_single i0
      · intro b _ hb
        by_contra hjb
        exact hb (huniq b hjb)
      · intro hni
        exact absurd ((mem_offsetClass (f 0 0) 0 i0).mpr (hZ 0 0 i0 hji0)) hni
    rw [hs] at h0
    exact h0
  have hsum : α i0 + β i0 = 0 := by
    by_contra hne
    apply hji0
    show (if α i0 + β i0 = 0 then d i0 else 0) * |α i0| = 0
    rw [if_neg hne, zero_mul]
  refine ⟨i0, hα_of_j i0 hji0, hsum, ?_, fun a b => hC a b i0 hji0⟩
  have h : (if α i0 + β i0 = 0 then d i0 else 0) * |α i0| = 1 := hj1
  rw [if_pos hsum] at h
  exact h

#print axioms exists_comparison

end MaxCaterpillar.Fiber.C63
