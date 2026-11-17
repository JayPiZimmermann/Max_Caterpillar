import research.sN.tr_two_layers.Defs
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.Interval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring

/-! # Lane N, step N2 (part 1): the second-layer index type and its size

The second hidden layer of the Tallavarjula–Rastegar network for `n + 1` inputs has two baseline
units and, for every level `m < n`, one unit for each chain `(π, M)` (a permutation `π` of the
`m + 1` positions and a mask `M` of the tail positions) and each subset `S ⊆ J(π, M)`.
Since a tail position is selected when it is masked or carries a label larger than the root label,
`∑_M 2^|J(π, M)| = 4^h 3^(m − h)` with `h = m − π 0`, and summing over `π` by the root label gives
`m! (4^(m+1) − 3^(m+1))`, the paper's count (1.3).
-/

open BigOperators

namespace MaxCaterpillar.TR

/-- The index type of the second hidden layer: two baseline units and the units
`(m, π, M, S)` with `S ⊆ J(π, M)`. -/
abbrev trIndex (n : ℕ) : Type :=
  Fin 2 ⊕ Σ (m : Fin n), Σ (π : Equiv.Perm (Fin ((m : ℕ) + 1))), Σ (M : Finset (Fin m)),
    {S : Finset (Fin m) // S ⊆ Jset π M}

/-- The number of subsets of a finite set. -/
theorem trN2_card_subset {α : Type*} [DecidableEq α] (J : Finset α)
    [Fintype {S : Finset α // S ⊆ J}] :
    Fintype.card {S : Finset α // S ⊆ J} = 2 ^ J.card := by
  rw [Fintype.card_of_subtype J.powerset (fun _ => Finset.mem_powerset), Finset.card_powerset]

/-- `2^|M ∪ G|` as a product over the mask and its complement. -/
theorem trN2_pow_card_union {m : ℕ} (M G : Finset (Fin m)) :
    2 ^ (M ∪ G).card =
      (∏ _j in M, (2 : ℕ)) * ∏ j in Finset.univ \ M, (if j ∈ G then 2 else 1) := by
  have h1 : ∏ j : Fin m, (if j ∈ M ∪ G then (2 : ℕ) else 1) = 2 ^ (M ∪ G).card := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [← h1, ← Finset.prod_sdiff (Finset.subset_univ M), mul_comm]
  congr 1
  · exact Finset.prod_congr rfl (fun j hj => if_pos (Finset.mem_union_left G hj))
  · refine Finset.prod_congr rfl (fun j hj => ?_)
    have hjM : j ∉ M := (Finset.mem_sdiff.mp hj).2
    by_cases hjG : j ∈ G
    · rw [if_pos (Finset.mem_union_right M hjG), if_pos hjG]
    · rw [if_neg (fun h => (Finset.mem_union.mp h).elim hjM hjG), if_neg hjG]

/-- The mask sum: `∑_M 2^|M ∪ G| = 4^|G| 3^(m − |G|)`. -/
theorem trN2_mask_sum {m : ℕ} (G : Finset (Fin m)) :
    ∑ M : Finset (Fin m), 2 ^ (M ∪ G).card = 4 ^ G.card * 3 ^ (m - G.card) := by
  simp only [trN2_pow_card_union]
  rw [← Finset.powerset_univ, ← Finset.prod_add (fun _ => (2 : ℕ))
    (fun j => if j ∈ G then 2 else 1) Finset.univ]
  have h2 : ∀ j : Fin m, (2 + if j ∈ G then 2 else 1) = (if j ∈ G then (4 : ℕ) else 3) := by
    intro j
    split_ifs <;> rfl
  simp only [h2]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  congr 2
  rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_sdiff (Finset.subset_univ G), Finset.card_univ, Fintype.card_fin]

/-- The number of tail positions whose label exceeds the root label is `m − π 0`. -/
theorem trN2_card_larger {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    (Finset.univ.filter (fun j : Fin m => π 0 < π (Fin.succ j))).card = m - (π 0 : ℕ) := by
  have h1 := Fin.card_filter_univ_succ' (fun i : Fin (m + 1) => π 0 < π i)
  rw [if_neg (lt_irrefl _), zero_add] at h1
  have h2 : (Finset.univ.filter (fun j : Fin m => π 0 < π (Fin.succ j))) =
      Finset.univ.filter ((fun i : Fin (m + 1) => π 0 < π i) ∘ Fin.succ) := rfl
  rw [h2, ← h1, Finset.card_filter]
  rw [Equiv.sum_comp π (fun l => if π 0 < l then 1 else 0), ← Finset.card_filter,
    Finset.filter_lt_eq_Ioi, Fin.card_Ioi, Nat.add_sub_cancel]

/-- The selected set for the chain `(π, M)` is `M ∪ G(π)`. -/
theorem trN2_sum_mask {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    ∑ M : Finset (Fin m), 2 ^ (Jset π M).card = 4 ^ (m - (π 0 : ℕ)) * 3 ^ (π 0 : ℕ) := by
  unfold Jset
  rw [trN2_mask_sum, trN2_card_larger]
  have hle : (π 0 : ℕ) ≤ m := Nat.lt_succ_iff.mp (π 0).isLt
  congr 2
  omega

/-- Summing a function of the root label over all permutations. -/
theorem trN2_sum_perm_root {m : ℕ} (f : Fin (m + 1) → ℕ) :
    ∑ π : Equiv.Perm (Fin (m + 1)), f (π 0) = Nat.factorial m * ∑ r, f r := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  rw [Finset.mul_sum]

/-- The geometric sum `∑_{i ≤ m} 4^i 3^(m−i) + 3^(m+1) = 4^(m+1)`. -/
theorem trN2_geom (m : ℕ) :
    ∑ i in Finset.range (m + 1), 4 ^ i * 3 ^ (m - i) + 3 ^ (m + 1) = 4 ^ (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [Nat.succ_eq_add_one]
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
      have h3 : ∑ i in Finset.range (m + 1), 4 ^ i * 3 ^ (m + 1 - i) =
          3 * ∑ i in Finset.range (m + 1), 4 ^ i * 3 ^ (m - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Nat.succ_sub hi', pow_succ]
        ring
      rw [h3]
      have h4 : (4 : ℕ) ^ (m + 1 + 1) = 4 * 4 ^ (m + 1) := by ring
      rw [h4, ← ih]
      ring

/-- The per-level count `∑_π ∑_M 2^|J(π, M)| = m! (4^(m+1) − 3^(m+1))`. -/
theorem trN2_level_count (m : ℕ) :
    ∑ π : Equiv.Perm (Fin (m + 1)), ∑ M : Finset (Fin m), 2 ^ (Jset π M).card =
      Nat.factorial m * (4 ^ (m + 1) - 3 ^ (m + 1)) := by
  simp only [trN2_sum_mask]
  rw [trN2_sum_perm_root (fun r => 4 ^ (m - (r : ℕ)) * 3 ^ (r : ℕ))]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun r => 4 ^ (m - r) * 3 ^ r) (m + 1)]
  have h1 : ∑ r in Finset.range (m + 1), 4 ^ (m - r) * 3 ^ r =
      ∑ r in Finset.range (m + 1), 4 ^ r * 3 ^ (m - r) := by
    rw [← Finset.sum_range_reflect (fun r => 4 ^ r * 3 ^ (m - r)) (m + 1)]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hr' : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have e1 : m + 1 - 1 - r = m - r := by omega
    have e2 : m - (m - r) = r := by omega
    rw [e1, e2]
  rw [h1]
  exact eq_tsub_of_add_eq (trN2_geom m)

/-- **Width count.** The second hidden layer has `trSecondWidth (n + 1)` units. -/
theorem card_trIndex (n : ℕ) : Fintype.card (trIndex n) = trSecondWidth (n + 1) := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, trN2_card_subset]
  unfold trSecondWidth
  rw [Nat.add_sub_cancel, ← Fin.sum_univ_eq_sum_range
    (fun m => Nat.factorial m * (4 ^ (m + 1) - 3 ^ (m + 1))) n]
  congr 1
  exact Finset.sum_congr rfl (fun m _ => trN2_level_count m)

/-- Sanity check (Table 1 of the paper): three inputs give second width `10`. -/
example : Fintype.card (trIndex 2) = 10 := by
  rw [card_trIndex]
  rfl

end MaxCaterpillar.TR

#print axioms MaxCaterpillar.TR.card_trIndex
