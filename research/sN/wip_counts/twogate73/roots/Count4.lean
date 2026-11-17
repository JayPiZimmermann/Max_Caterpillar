import research.sN.wip_counts.twogate73.roots.Tri4e
import research.sN.wip_counts.twogate73.roots.Net3

/-! # Four translation-invariant rows: the roots contain a perfect matching

`matching_roots_of_four` (ZNet form, unique positive stationary neuron) and the network forms
`max4_h3_matching_roots_of_four` (second width three, any first width) and
`max4_7_3_matching_roots_of_le_four` ((7,3), at most four invariant rows).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73.R1R

open BigOperators
open MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipNormal73z2.C73

variable {h₁ h₂ : ℕ}

/-- No perfect matching of non-free pairs: the non-free pairs lie in a star (three free pairs
avoid a vertex) or form exactly a triangle. -/
lemma prop_four (F01 F02 F03 F12 F13 F23 : Prop)
    (hno : ¬ ((¬ F01 ∧ ¬ F23) ∨ (¬ F02 ∧ ¬ F13) ∨ (¬ F03 ∧ ¬ F12))) :
    (F12 ∧ F13 ∧ F23) ∨ (F02 ∧ F03 ∧ F23) ∨ (F01 ∧ F03 ∧ F13) ∨ (F01 ∧ F02 ∧ F12) ∨
    (¬ F12 ∧ ¬ F13 ∧ ¬ F23 ∧ F01 ∧ F02 ∧ F03) ∨ (¬ F02 ∧ ¬ F03 ∧ ¬ F23 ∧ F01 ∧ F12 ∧ F13) ∨
    (¬ F01 ∧ ¬ F03 ∧ ¬ F13 ∧ F02 ∧ F12 ∧ F23) ∨
    (¬ F01 ∧ ¬ F02 ∧ ¬ F12 ∧ F03 ∧ F13 ∧ F23) := by
  by_cases h01 : F01 <;> by_cases h02 : F02 <;> by_cases h03 : F03 <;>
    by_cases h12 : F12 <;> by_cases h13 : F13 <;> by_cases h23 : F23 <;>
    simp only [h01, h02, h03, h12, h13, h23, not_true, not_false_eq_true, and_self,
      and_true, true_and, and_false, false_and, or_false, or_true, false_or,
      true_or] at hno ⊢

/-- **Four invariant rows: the root pairs contain a perfect matching.** -/
theorem matching_roots_of_four (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (hz : (Finset.univ.filter fun j => net.s j = 0).card = 4) :
    (¬ FreePair net 0 1 2 3 ∧ ¬ FreePair net 2 3 0 1) ∨
    (¬ FreePair net 0 2 1 3 ∧ ¬ FreePair net 1 3 0 2) ∨
    (¬ FreePair net 0 3 1 2 ∧ ¬ FreePair net 1 2 0 3) := by
  by_contra hno
  have c0123 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have c1023 : ∀ i : Fin 4, i = 1 ∨ i = 0 ∨ i = 2 ∨ i = 3 := by decide
  have c2013 : ∀ i : Fin 4, i = 2 ∨ i = 0 ∨ i = 1 ∨ i = 3 := by decide
  have c3012 : ∀ i : Fin 4, i = 3 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have sw := freePair_swap_cd net
  have sa := freePair_swap_ab net
  rcases prop_four _ _ _ _ _ _ hno with ⟨f12, f13, f23⟩ | ⟨f02, f03, f23⟩ | ⟨f01, f03, f13⟩ |
      ⟨f01, f02, f12⟩ | ⟨r12, r13, r23, f01, f02, f03⟩ | ⟨r02, r03, r23, f01, f12, f13⟩ |
      ⟨r01, r03, r13, f02, f12, f23⟩ | ⟨r01, r02, r12, f03, f13, f23⟩
  · exact tr_four net h k0 hk0 hz 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) c0123 f12 f13 f23
  · exact tr_four net h k0 hk0 hz 1 0 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) c1023 f02 f03 (sw 2 3 0 1 f23)
  · exact tr_four net h k0 hk0 hz 2 0 1 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) c2013 f01 (sw 0 3 1 2 f03) (sw 1 3 0 2 f13)
  · exact tr_four net h k0 hk0 hz 3 0 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) c3012 (sw 0 1 2 3 f01) (sw 0 2 1 3 f02) (sw 1 2 0 3 f12)
  · exact tri_four net h k0 hk0 hz 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) c0123 r12 r13 r23 f01 f02 f03
  · exact tri_four net h k0 hk0 hz 1 0 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) c1023 r02 r03 (fun hf => r23 (sw 2 3 1 0 hf))
      (sa 0 1 2 3 f01) f12 f13
  · exact tri_four net h k0 hk0 hz 2 0 1 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) c2013 r01 (fun hf => r03 (sw 0 3 2 1 hf))
      (fun hf => r13 (sw 1 3 2 0 hf)) (sa 0 2 1 3 f02) (sa 1 2 0 3 f12) f23
  · exact tri_four net h k0 hk0 hz 3 0 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) c3012 (fun hf => r01 (sw 0 1 3 2 hf))
      (fun hf => r02 (sw 0 2 3 1 hf)) (fun hf => r12 (sw 1 2 3 0 hf)) (sa 0 3 1 2 f03)
      (sa 1 3 0 2 f13) (sa 2 3 0 1 f23)

/-- **Four invariant rows: two root rows on a perfect matching** (ZNet form). -/
theorem matching_root_rows_of_four (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (hz : (Finset.univ.filter fun j => net.s j = 0).card = 4) :
    ∃ j k : Fin h₁, ∃ p q r s : Fin 4, ∃ ca cb : ℝ,
      j ≠ k ∧ p ≠ q ∧ r ≠ s ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ 0 < ca ∧ 0 < cb ∧
      net.s j = 0 ∧ net.s k = 0 ∧
      (∀ i, net.A j i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0)) ∧
      (∀ i, net.A k i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0)) := by
  rcases matching_roots_of_four net h k0 hk0 hz with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
  · exact matching_rows net 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) r1 r2
  · exact matching_rows net 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) r1 r2
  · exact matching_rows net 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) r1 r2

/-- **Second width three, four invariant rows: two root rows on a perfect matching.** -/
theorem max4_h3_matching_roots_of_four {h₁ : ℕ} (net : Network 4 h₁ 3)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hz4 : (Finset.univ.filter fun j : Fin h₁ => (∑ i, net.W₁ j i) = 0).card = 4) :
    ∃ j k : Fin h₁, ∃ p q r s : Fin 4, ∃ ca cb : ℝ,
      j ≠ k ∧ p ≠ q ∧ r ≠ s ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ 0 < ca ∧ 0 < cb ∧
      (∀ i, net.W₁ j i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0)) ∧
      (∀ i, net.W₁ k i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0)) := by
  have hz := net.toZ_eval_of_max hnet
  have hz4' : (Finset.univ.filter fun j => net.toZ.s j = 0).card = 4 := hz4
  obtain ⟨k0, hk0⟩ := unique_k0_h3 net.toZ hz (by rw [hz4']; norm_num)
  obtain ⟨j, k, p, q, r, s, ca, cb, hjk, h1, h2, h3, h4, h5, h6, hca, hcb, -, -, hj, hk⟩ :=
    matching_root_rows_of_four net.toZ hz k0 hk0 hz4'
  exact ⟨j, k, p, q, r, s, ca, cb, hjk, h1, h2, h3, h4, h5, h6, hca, hcb, hj, hk⟩

/-- **(7,3), at most four invariant rows: two root rows on a perfect matching.** -/
theorem max4_7_3_matching_roots_of_le_four (net : Network 4 7 3)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hz : (Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) = 0).card ≤ 4) :
    ∃ j k : Fin 7, ∃ p q r s : Fin 4, ∃ ca cb : ℝ,
      j ≠ k ∧ p ≠ q ∧ r ≠ s ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ 0 < ca ∧ 0 < cb ∧
      (∀ i, net.W₁ j i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0)) ∧
      (∀ i, net.W₁ k i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0)) := by
  rcases Nat.lt_or_ge (Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) = 0).card 4
    with hlt | hge
  · exact max4_7_3_matching_roots_of_le_three net hnet (Nat.lt_succ_iff.1 hlt)
  · exact max4_h3_matching_roots_of_four net hnet (le_antisymm hz hge)

end MaxCaterpillar.Fiber.WipTwoGate73.R1R
