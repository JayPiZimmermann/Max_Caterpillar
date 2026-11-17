import research.sN.tr_two_layers.Defs
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Fin

/-! # Lane C, step C1: the tail sum `K_m = (m+1)!`

For positive weights `a : Fin m → ℝ`,
`∑_σ ∏_j (1 + a_{σ j} / ∑_{i ≤ j} a_{σ i}) = (m+1)!`
(the tail-order sum of Tallavarjula–Rastegar, §4).  We first prove the reversed (suffix-sum)
version by induction on `m`, conditioning on the first element with
`Equiv.Perm.decomposeFin`, and then reindex `σ ↦ σ ∘ rev`. -/

open BigOperators

namespace MaxCaterpillar.TR

/-- Shifting a suffix sum past position `0`. -/
private lemma suffix_sum_succ {m : ℕ} (f : Fin (m + 1) → ℝ) (j : Fin m) :
    ∑ i in Finset.univ.filter (fun i => Fin.succ j ≤ i), f i =
      ∑ i in Finset.univ.filter (fun i => j ≤ i), f (Fin.succ i) := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  have h0 : ¬ (Fin.succ j ≤ 0) := by
    intro h
    exact Fin.succ_ne_zero j (Fin.le_zero_iff.mp h)
  simp only [h0, if_false, zero_add, Fin.succ_le_succ_iff]

/-- The suffix-sum form of the tail sum. -/
theorem perm_suffix_sum (m : ℕ) (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) :
    ∑ σ : Equiv.Perm (Fin m),
        ∏ j, (1 + a (σ j) / ∑ i in Finset.univ.filter (fun i => j ≤ i), a (σ i)) =
      (Nat.factorial (m + 1) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
    have key : ∀ (p : Fin (m + 1)) (e : Equiv.Perm (Fin m)),
        ∏ j, (1 + a (Equiv.Perm.decomposeFin.symm (p, e) j) /
            ∑ i in Finset.univ.filter (fun i => j ≤ i), a (Equiv.Perm.decomposeFin.symm (p, e) i))
          = (1 + a p / ∑ i, a i) *
            ∏ j : Fin m, (1 + a (Equiv.swap 0 p (e j).succ) /
              ∑ i in Finset.univ.filter (fun i => j ≤ i), a (Equiv.swap 0 p (e i).succ)) := by
      intro p e
      rw [Fin.prod_univ_succ]
      congr 1
      · have hf : Finset.univ.filter (fun i : Fin (m + 1) => (0 : Fin (m + 1)) ≤ i) =
            Finset.univ := Finset.filter_true_of_mem (fun i _ => Fin.zero_le i)
        rw [hf, Equiv.sum_comp (Equiv.Perm.decomposeFin.symm (p, e)) a,
          Equiv.Perm.decomposeFin_symm_apply_zero]
      · refine Finset.prod_congr rfl (fun j _ => ?_)
        rw [suffix_sum_succ, Equiv.Perm.decomposeFin_symm_apply_succ]
        simp only [Equiv.Perm.decomposeFin_symm_apply_succ]
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
    simp only [key]
    have inner : ∀ p : Fin (m + 1),
        ∑ e : Equiv.Perm (Fin m), (1 + a p / ∑ i, a i) *
            ∏ j : Fin m, (1 + a (Equiv.swap 0 p (e j).succ) /
              ∑ i in Finset.univ.filter (fun i => j ≤ i), a (Equiv.swap 0 p (e i).succ))
          = (1 + a p / ∑ i, a i) * (Nat.factorial (m + 1) : ℝ) := by
      intro p
      rw [← Finset.mul_sum]
      congr 1
      exact ih (fun y => a (Equiv.swap 0 p y.succ)) (fun y => ha _)
    simp only [inner]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_div, div_self hs.ne']
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Nat.factorial_succ (m + 1)]
    push_cast
    ring

/-- **C1.** The tail sum `K_m = (m+1)!` (prefix-sum form). -/
theorem perm_prefix_sum (m : ℕ) (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) :
    ∑ σ : Equiv.Perm (Fin m),
        ∏ j, (1 + a (σ j) / ∑ i in Finset.univ.filter (fun i => i ≤ j), a (σ i)) =
      (Nat.factorial (m + 1) : ℝ) := by
  rw [← perm_suffix_sum m a ha, ← Equiv.sum_comp (Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin m)))]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [← Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin m))
    (fun j => 1 + a (σ j) / ∑ i in Finset.univ.filter (fun i => j ≤ i), a (σ i))]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Fin.revPerm_apply]
  congr 2
  rw [Finset.sum_filter, Finset.sum_filter,
    ← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin m))
      (fun i => if Fin.rev j ≤ i then a (σ i) else 0)]
  simp only [Fin.revPerm_apply, Fin.rev_le_rev]

end MaxCaterpillar.TR

#print axioms MaxCaterpillar.TR.perm_suffix_sum
#print axioms MaxCaterpillar.TR.perm_prefix_sum
