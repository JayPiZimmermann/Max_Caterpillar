import research.sN.tr_two_layers.S_Basics
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.Powerset

/-! # Lane C, step C2: mask factorization and telescoping for one permutation

For a fixed permutation `π` (positions → labels) and `ξ` in the chamber, write
`w = ξ (π 0)`, `β_j = ξ (π (succ j))`, `q_j = ∑_{i ≤ j} β_i`, `p_j = w + q_j` and `s = ∑ ξ`.
The masked chain factors sum to (paper §4, (4.3)–(4.5))
`∑_M (−1)^|M| chainFactor = w^(m−2) ∏_j (a_w(β_j) − a_w(p_j))`, `a_w(t) = 1/(t(w−t))`,
and with `a_w(β_j) − a_w(p_j) = (1 + β_j/q_j) p_{j−1} / (p_j β_j (w − β_j))` the telescoping
`∏_j p_{j−1}/p_j = w/s` gives `w^(m−1) / (s ∏_j β_j (w − β_j)) · ∏_j (1 + β_j/q_j)`.
The prefix sums over positions are `C2_pre ξ π k = ∑_{i ≤ k} ξ (π i)`, so `p_j = C2_pre (succ j)`
and `p_{j−1} = C2_pre (castSucc j)`. -/

open BigOperators

namespace MaxCaterpillar.TR

/-- Prefix sums along the chain positions: `∑_{i ≤ k} ξ (π i)`. -/
noncomputable def C2_pre {m : ℕ} (ξ : Fin (m + 1) → ℝ) (π : Equiv.Perm (Fin (m + 1)))
    (k : Fin (m + 1)) : ℝ :=
  ∑ i in Finset.univ.filter (fun i : Fin (m + 1) => i ≤ k), ξ (π i)

/-- Shifting a prefix sum past position `0`. -/
lemma C2_sum_le_succ {m : ℕ} (f : Fin (m + 1) → ℝ) (j : Fin m) :
    ∑ i in Finset.univ.filter (fun i : Fin (m + 1) => i ≤ Fin.succ j), f i =
      f 0 + ∑ i in Finset.univ.filter (fun i : Fin m => i ≤ j), f (Fin.succ i) := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.zero_le, if_true, Fin.succ_le_succ_iff]

/-- One more step of a prefix sum: `∑_{i ≤ succ j} = ∑_{i ≤ castSucc j} + f (succ j)`. -/
lemma C2_sum_le_succ_eq_castSucc {m : ℕ} (f : Fin (m + 1) → ℝ) (j : Fin m) :
    ∑ i in Finset.univ.filter (fun i : Fin (m + 1) => i ≤ Fin.succ j), f i =
      ∑ i in Finset.univ.filter (fun i : Fin (m + 1) => i ≤ Fin.castSucc j), f i +
        f (Fin.succ j) := by
  have hpt : ∀ i : Fin (m + 1), (if i ≤ Fin.succ j then f i else 0) =
      (if i ≤ Fin.castSucc j then f i else 0) + (if Fin.succ j = i then f i else 0) := by
    intro i
    by_cases h : Fin.succ j = i
    · subst h
      have h1 : ¬ (Fin.succ j ≤ Fin.castSucc j) := not_le.mpr (Fin.castSucc_lt_succ j)
      simp only [le_refl, if_true, h1, if_false, zero_add]
    · have hiff : i ≤ Fin.succ j ↔ i ≤ Fin.castSucc j := by
        rw [Fin.le_castSucc_iff]
        exact ⟨fun h' => lt_of_le_of_ne h' (Ne.symm h), le_of_lt⟩
      simp only [hiff, h, if_false, add_zero]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_congr rfl (fun i _ => hpt i),
    Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]

lemma C2_pre_zero {m : ℕ} (ξ : Fin (m + 1) → ℝ) (π : Equiv.Perm (Fin (m + 1))) :
    C2_pre ξ π 0 = ξ (π 0) := by
  unfold C2_pre
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  simp only [le_refl, if_true, Fin.le_zero_iff, Fin.succ_ne_zero, if_false,
    Finset.sum_const_zero, add_zero]

lemma C2_pre_last {m : ℕ} (ξ : Fin (m + 1) → ℝ) (π : Equiv.Perm (Fin (m + 1))) :
    C2_pre ξ π (Fin.last m) = ∑ i, ξ i := by
  unfold C2_pre
  rw [Finset.filter_true_of_mem (fun i _ => Fin.le_last i)]
  exact Equiv.sum_comp π ξ

lemma C2_pre_succ {m : ℕ} (ξ : Fin (m + 1) → ℝ) (π : Equiv.Perm (Fin (m + 1))) (j : Fin m) :
    C2_pre ξ π (Fin.succ j) =
      ξ (π 0) + ∑ i in Finset.univ.filter (fun i : Fin m => i ≤ j), ξ (π (Fin.succ i)) :=
  C2_sum_le_succ (fun i => ξ (π i)) j

lemma C2_pre_succ_eq {m : ℕ} (ξ : Fin (m + 1) → ℝ) (π : Equiv.Perm (Fin (m + 1))) (j : Fin m) :
    C2_pre ξ π (Fin.succ j) = C2_pre ξ π (Fin.castSucc j) + ξ (π (Fin.succ j)) :=
  C2_sum_le_succ_eq_castSucc (fun i => ξ (π i)) j

/-- The telescoping identity `(∏_j p_{j−1}) · s = w · ∏_j p_j`. -/
lemma C2_telescope {m : ℕ} (ξ : Fin (m + 1) → ℝ) (π : Equiv.Perm (Fin (m + 1))) :
    (∏ j : Fin m, C2_pre ξ π (Fin.castSucc j)) * ∑ i, ξ i =
      ξ (π 0) * ∏ j : Fin m, C2_pre ξ π (Fin.succ j) := by
  rw [← C2_pre_last, ← C2_pre_zero ξ π, ← Fin.prod_univ_castSucc, Fin.prod_univ_succ]

lemma C2_Lmap_zero {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m))
    (ξ : Fin (m + 1) → ℝ) : Lmap π M ξ 0 = ξ (π 0) := by
  simp only [Lmap, Fin.cons_zero]

lemma C2_Lmap_succ {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m))
    (ξ : Fin (m + 1) → ℝ) (j : Fin m) :
    Lmap π M ξ (Fin.succ j) = if j ∈ M then C2_pre ξ π (Fin.succ j) else ξ (π (Fin.succ j)) := by
  simp only [Lmap, Fin.cons_succ, C2_pre]

/-- **C2a (mask factorization).** For one permutation the signed sum over masks factorizes:
`∑_M (−1)^|M| chainFactor = w^(m−2) ∏_j (a_w(β_j) − a_w(p_j))`. -/
lemma C2_mask_factor {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (ξ : Fin (m + 1) → ℝ) :
    ∑ M : Finset (Fin m), (-1 : ℝ) ^ M.card *
        chainFactor m (Lmap π M ξ 0) (fun j => Lmap π M ξ (Fin.succ j)) =
      ξ (π 0) ^ ((m : ℤ) - 2) *
        ∏ j : Fin m, (-(C2_pre ξ π (Fin.succ j) * (ξ (π 0) - C2_pre ξ π (Fin.succ j)))⁻¹ +
          (ξ (π (Fin.succ j)) * (ξ (π 0) - ξ (π (Fin.succ j))))⁻¹) := by
  set w := ξ (π 0)
  set A : Fin m → ℝ := fun j => (C2_pre ξ π (Fin.succ j) * (w - C2_pre ξ π (Fin.succ j)))⁻¹
  set B : Fin m → ℝ := fun j => (ξ (π (Fin.succ j)) * (w - ξ (π (Fin.succ j))))⁻¹
  have hterm : ∀ M : Finset (Fin m), (-1 : ℝ) ^ M.card *
      chainFactor m (Lmap π M ξ 0) (fun j => Lmap π M ξ (Fin.succ j)) =
      w ^ ((m : ℤ) - 2) * ((∏ j in M, (-(A j))) * ∏ j in Finset.univ \ M, B j) := by
    intro M
    unfold chainFactor
    rw [C2_Lmap_zero, div_eq_mul_inv, ← Finset.prod_inv_distrib]
    have hpw : ∀ j, (Lmap π M ξ (Fin.succ j) * (w - Lmap π M ξ (Fin.succ j)))⁻¹ =
        M.piecewise A B j := by
      intro j
      rw [C2_Lmap_succ]
      by_cases hj : j ∈ M
      · rw [Finset.piecewise_eq_of_mem _ _ _ hj, if_pos hj]
      · rw [Finset.piecewise_eq_of_not_mem _ _ _ hj, if_neg hj]
    rw [Finset.prod_congr rfl (fun j _ => hpw j), Finset.prod_piecewise, Finset.univ_inter]
    have hneg : ∏ j in M, (-(A j)) = (-1 : ℝ) ^ M.card * ∏ j in M, A j := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun j _ => by ring)
    rw [hneg]
    ring
  rw [Finset.sum_congr rfl (fun M _ => hterm M), ← Finset.mul_sum, Finset.prod_add,
    Finset.powerset_univ]

/-- **C2b (partial fraction (4.4)).** `a_w(β) − a_w(p) = (1 + β/q) c / (p β (w − β))` when
`p = c + β` and `q = p − w`. -/
lemma C2_partial_fraction (w β c q : ℝ) (hβ : β ≠ 0) (hwβ : w - β ≠ 0) (hq : q ≠ 0)
    (hp : c + β ≠ 0) (hqdef : q = c + β - w) :
    -((c + β) * (w - (c + β)))⁻¹ + (β * (w - β))⁻¹ =
      (1 + β / q) * c / ((c + β) * (β * (w - β))) := by
  subst hqdef
  have hwp : w - (c + β) ≠ 0 := by
    intro h; apply hq; linarith
  field_simp
  ring

/-- **C2 (mask factorization and telescoping for one permutation), eq. (4.5).** -/
theorem mask_sum_eq {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) {ξ : Fin (m + 1) → ℝ}
    (hξ : ξ ∈ chamber m) :
    ∑ M : Finset (Fin m), (-1 : ℝ) ^ M.card *
        chainFactor m (Lmap π M ξ 0) (fun j => Lmap π M ξ (Fin.succ j)) =
      (ξ (π 0)) ^ ((m : ℤ) - 1) /
          ((∑ i, ξ i) * ∏ j, (ξ (π (Fin.succ j)) * (ξ (π 0) - ξ (π (Fin.succ j))))) *
        ∏ j, (1 + ξ (π (Fin.succ j)) /
          ∑ i in Finset.univ.filter (fun i => i ≤ j), ξ (π (Fin.succ i))) := by
  have hpos : ∀ i, 0 < ξ i := chamber_pos hξ
  have hinj := chamber_injective hξ
  have hw : ξ (π 0) ≠ 0 := (hpos _).ne'
  have hβ : ∀ j : Fin m, ξ (π (Fin.succ j)) ≠ 0 := fun j => (hpos _).ne'
  have hwβ : ∀ j : Fin m, ξ (π 0) - ξ (π (Fin.succ j)) ≠ 0 := by
    intro j h
    have h1 : ξ (π 0) = ξ (π (Fin.succ j)) := sub_eq_zero.mp h
    exact (Fin.succ_ne_zero j) (π.injective (hinj h1)).symm
  have hqpos : ∀ j : Fin m,
      0 < ∑ i in Finset.univ.filter (fun i : Fin m => i ≤ j), ξ (π (Fin.succ i)) := by
    intro j
    exact Finset.sum_pos (fun i _ => hpos _)
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl j⟩⟩
  have hppos : ∀ j : Fin m, 0 < C2_pre ξ π (Fin.succ j) := by
    intro j
    rw [C2_pre_succ]
    exact add_pos (hpos _) (hqpos j)
  have hs : (∑ i, ξ i) ≠ 0 := (Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty).ne'
  -- per-position partial fraction
  have hpf : ∀ j : Fin m,
      -(C2_pre ξ π (Fin.succ j) * (ξ (π 0) - C2_pre ξ π (Fin.succ j)))⁻¹ +
          (ξ (π (Fin.succ j)) * (ξ (π 0) - ξ (π (Fin.succ j))))⁻¹ =
        (1 + ξ (π (Fin.succ j)) /
            ∑ i in Finset.univ.filter (fun i => i ≤ j), ξ (π (Fin.succ i))) *
          C2_pre ξ π (Fin.castSucc j) /
          (C2_pre ξ π (Fin.succ j) *
            (ξ (π (Fin.succ j)) * (ξ (π 0) - ξ (π (Fin.succ j))))) := by
    intro j
    have h1 := C2_pre_succ_eq ξ π j
    have h2 := C2_pre_succ ξ π j
    rw [h1]
    rw [h1] at h2
    refine C2_partial_fraction _ _ _ _ (hβ j) (hwβ j) (hqpos j).ne' ?_ (by linarith)
    rw [← h1]; exact (hppos j).ne'
  rw [C2_mask_factor, Finset.prod_congr rfl (fun j _ => hpf j), Finset.prod_div_distrib,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have htel := C2_telescope ξ π
  have hP : (∏ j : Fin m, C2_pre ξ π (Fin.succ j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => (hppos j).ne')
  have hB : (∏ j : Fin m, (ξ (π (Fin.succ j)) * (ξ (π 0) - ξ (π (Fin.succ j))))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => mul_ne_zero (hβ j) (hwβ j))
  have hC : (∏ j : Fin m, C2_pre ξ π (Fin.castSucc j)) =
      ξ (π 0) * (∏ j : Fin m, C2_pre ξ π (Fin.succ j)) / ∑ i, ξ i := by
    rw [eq_div_iff hs]; exact htel
  rw [hC, show ((m : ℤ) - 1) = ((m : ℤ) - 2) + 1 by ring, zpow_add_one₀ hw]
  generalize ξ (π 0) ^ ((m : ℤ) - 2) = W
  generalize (∏ j : Fin m, C2_pre ξ π (Fin.succ j)) = P at hP ⊢
  generalize (∏ j : Fin m, (ξ (π (Fin.succ j)) * (ξ (π 0) - ξ (π (Fin.succ j))))) = B at hB ⊢
  field_simp
  ring

/-- Sanity check at `m = 1`, `π = id`, `ξ = (1, 2)`: both sides equal `−1/3`. -/
example : (∑ M : Finset (Fin 1), (-1 : ℝ) ^ M.card *
    chainFactor 1 (Lmap (1 : Equiv.Perm (Fin 2)) M (![1, 2]) 0)
      (fun j => Lmap (1 : Equiv.Perm (Fin 2)) M (![1, 2]) (Fin.succ j))) = -1 / 3 := by
  have hξ : (![1, 2] : Fin 2 → ℝ) ∈ chamber 1 := by
    refine ⟨by norm_num, fun i => ?_⟩
    fin_cases i
    norm_num
  rw [mask_sum_eq 1 hξ]
  simp [Fin.sum_univ_succ, Finset.filter_singleton]
  norm_num

end MaxCaterpillar.TR

#print axioms MaxCaterpillar.TR.C2_mask_factor
#print axioms MaxCaterpillar.TR.C2_telescope
#print axioms MaxCaterpillar.TR.mask_sum_eq
