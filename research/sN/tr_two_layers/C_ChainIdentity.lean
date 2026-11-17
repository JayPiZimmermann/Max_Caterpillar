import research.sN.tr_two_layers.C_PermPrefixSum
import research.sN.tr_two_layers.C_MaskSum
import Mathlib.LinearAlgebra.Lagrange

/-! # Lane C, step C3: the chain identity (Theorem 8 of Tallavarjula–Rastegar)

For `ξ` in the chamber,
`1 / ((∑ ξ) ∏ ξ) = (1/(m+1)!) ∑_π ∑_M (−1)^|M| chainFactor(L_{π,M} ξ)`.

Route (paper §4): by `mask_sum_eq` (C2) the mask sum for `π` equals
`w^(m−1) / (s ∏_j β_j (w − β_j)) · ∏_j (1 + β_j / q_j)` with `w = ξ (π 0)`,
`β_j = ξ (π (succ j))`.  Group the permutation sum by the root `p = π 0` with
`Equiv.Perm.decomposeFin` (`π (succ j) = swap 0 p (succ (e j))`).  The prefactor depends only on
the root (the product over the tail is the product over all labels `q ≠ p`), and the tail sum
is `(m+1)!` by `perm_prefix_sum` (C1).  What remains is the Lagrange identity
`∑_p ξ_p^m / ∏_{q ≠ p} (ξ_p − ξ_q) = 1` (`lagrange_sum_pow`), obtained by comparing the
coefficient of `X^m` in the Lagrange interpolation of `X^m` at the `m + 1` distinct nodes. -/

open BigOperators

namespace MaxCaterpillar.TR

/-- The leading coefficient of a Lagrange basis polynomial. -/
lemma C3_leadingCoeff_basis {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℝ) (i : ι) :
    (Lagrange.basis s v i).leadingCoeff = ∏ j in s.erase i, (v i - v j)⁻¹ := by
  rw [Lagrange.basis, Polynomial.leadingCoeff_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Lagrange.basisDivisor, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    Polynomial.leadingCoeff_X_sub_C, mul_one]

/-- **Lagrange identity.** For `m + 1` distinct nodes,
`∑_p v_p^m / ∏_{q ≠ p} (v_p − v_q) = 1`. -/
theorem lagrange_sum_pow (m : ℕ) (v : Fin (m + 1) → ℝ) (hv : Function.Injective v) :
    ∑ p, v p ^ m * ∏ q in Finset.univ.erase p, (v p - v q)⁻¹ = 1 := by
  have hdeg : (Polynomial.X ^ m : Polynomial ℝ).degree <
      ((Finset.univ : Finset (Fin (m + 1))).card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_self m
  have h := congrArg (fun f => Polynomial.coeff f m)
    (Lagrange.eq_interpolate (s := Finset.univ) (Set.injOn_of_injective hv _) hdeg)
  simp only [Polynomial.coeff_X_pow_self, Lagrange.interpolate_apply,
    Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.eval_pow,
    Polynomial.eval_X] at h
  refine (Finset.sum_congr rfl (fun p _ => ?_)).trans h.symm
  congr 1
  rw [← C3_leadingCoeff_basis]
  have hnd : (Lagrange.basis Finset.univ v p).natDegree = m := by
    rw [Lagrange.natDegree_basis (Set.injOn_of_injective hv _) (Finset.mem_univ p),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  rw [Polynomial.leadingCoeff, hnd]

/-- The tail labels `swap 0 p (succ k)` of `decomposeFin.symm (p, e)` run over all labels
`q ≠ p`. -/
lemma C3_prod_swap_succ {m : ℕ} {β : Type*} [CommMonoid β] (p : Fin (m + 1))
    (g : Fin (m + 1) → β) :
    ∏ k : Fin m, g (Equiv.swap 0 p k.succ) = ∏ q in Finset.univ.erase p, g q := by
  have h1 : ∏ q in Finset.univ.erase p, g q = ∏ q, (if q = p then 1 else g q) := by
    rw [← Finset.prod_erase Finset.univ (f := fun q => if q = p then 1 else g q)
      (show (if p = p then 1 else g p) = 1 by simp)]
    refine Finset.prod_congr rfl (fun q hq => ?_)
    simp only [Finset.ne_of_mem_erase hq, if_false]
  rw [h1, ← Equiv.prod_comp (Equiv.swap 0 p) (fun q => if q = p then 1 else g q),
    Fin.prod_univ_succ]
  simp only [Equiv.swap_apply_left, if_true, one_mul]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  have hne : Equiv.swap 0 p k.succ ≠ p := by
    intro h
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
    exact Fin.succ_ne_zero k h
  rw [if_neg hne]

/-- **C3 (Theorem 8, the chain identity).** -/
theorem chain_identity (m : ℕ) {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ chamber m) :
    1 / ((∑ i, ξ i) * ∏ i, ξ i) =
      (1 / (Nat.factorial (m + 1) : ℝ)) * ∑ π : Equiv.Perm (Fin (m + 1)), ∑ M : Finset (Fin m),
        (-1 : ℝ) ^ M.card * chainFactor m (Lmap π M ξ 0) (fun j => Lmap π M ξ (Fin.succ j)) := by
  have hpos : ∀ i, 0 < ξ i := chamber_pos hξ
  have hinj : Function.Injective ξ := chamber_injective hξ
  have hs : (∑ i, ξ i) ≠ 0 := (Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty).ne'
  have hP : (∏ i, ξ i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (hpos i).ne')
  have hfact : (Nat.factorial (m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Finset.sum_congr rfl (fun π _ => mask_sum_eq π hξ)]
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  have hkey : ∀ p : Fin (m + 1),
      ∑ e : Equiv.Perm (Fin m),
        (ξ (Equiv.Perm.decomposeFin.symm (p, e) 0)) ^ ((m : ℤ) - 1) /
            ((∑ i, ξ i) * ∏ j, (ξ (Equiv.Perm.decomposeFin.symm (p, e) (Fin.succ j)) *
              (ξ (Equiv.Perm.decomposeFin.symm (p, e) 0) -
                ξ (Equiv.Perm.decomposeFin.symm (p, e) (Fin.succ j))))) *
          ∏ j, (1 + ξ (Equiv.Perm.decomposeFin.symm (p, e) (Fin.succ j)) /
            ∑ i in Finset.univ.filter (fun i => i ≤ j),
              ξ (Equiv.Perm.decomposeFin.symm (p, e) (Fin.succ i)))
        = ξ p ^ ((m : ℤ) - 1) / ((∑ i, ξ i) * ∏ q in Finset.univ.erase p, (ξ q * (ξ p - ξ q))) *
            (Nat.factorial (m + 1) : ℝ) := by
    intro p
    simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
    have hc : ∀ e : Equiv.Perm (Fin m),
        ∏ j, (ξ (Equiv.swap 0 p (e j).succ) * (ξ p - ξ (Equiv.swap 0 p (e j).succ))) =
          ∏ q in Finset.univ.erase p, (ξ q * (ξ p - ξ q)) := fun e =>
      (Equiv.prod_comp e
        (fun k => ξ (Equiv.swap 0 p k.succ) * (ξ p - ξ (Equiv.swap 0 p k.succ)))).trans
        (C3_prod_swap_succ p (fun q => ξ q * (ξ p - ξ q)))
    simp only [hc]
    rw [← Finset.mul_sum]
    congr 1
    exact perm_prefix_sum m (fun k => ξ (Equiv.swap 0 p k.succ)) (fun k => hpos _)
  simp only [hkey]
  have hterm : ∀ p : Fin (m + 1),
      ξ p ^ ((m : ℤ) - 1) / ((∑ i, ξ i) * ∏ q in Finset.univ.erase p, (ξ q * (ξ p - ξ q))) =
        1 / ((∑ i, ξ i) * ∏ i, ξ i) * (ξ p ^ m * ∏ q in Finset.univ.erase p, (ξ p - ξ q)⁻¹) := by
    intro p
    have hp := (hpos p).ne'
    have hA : (∏ q in Finset.univ.erase p, ξ q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q _ => (hpos q).ne')
    have hB : (∏ q in Finset.univ.erase p, (ξ p - ξ q)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q hq =>
        sub_ne_zero.mpr (fun h => Finset.ne_of_mem_erase hq (hinj h).symm))
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib,
      ← Finset.mul_prod_erase Finset.univ ξ (Finset.mem_univ p), zpow_sub_one₀ hp, zpow_ofNat]
    field_simp
    ring
  rw [← Finset.sum_mul, Finset.sum_congr rfl (fun p _ => hterm p), ← Finset.mul_sum,
    lagrange_sum_pow m ξ hinj, mul_one]
  field_simp

/-- Sanity check of the Lagrange identity at `m = 1`, nodes `(1, 2)`: `1/(1−2) + 2/(2−1) = 1`. -/
example : ∑ p, (![1, 2] : Fin 2 → ℝ) p ^ 1 *
    ∏ q in Finset.univ.erase p, ((![1, 2] : Fin 2 → ℝ) p - (![1, 2] : Fin 2 → ℝ) q)⁻¹ = 1 := by
  have hξ : (![1, 2] : Fin 2 → ℝ) ∈ chamber 1 := by
    refine ⟨by norm_num, fun i => ?_⟩
    fin_cases i
    norm_num
  exact lagrange_sum_pow 1 _ (chamber_injective hξ)

/-- Sanity check at `m = 1`, `ξ = (1, 2)`: the chain sum equals `1/6`
(`π = id` contributes `−1/3`, the transposition `2/3`, and `(−1/3 + 2/3)/2! = 1/6`). -/
example : (1 / (Nat.factorial 2 : ℝ)) * ∑ π : Equiv.Perm (Fin 2), ∑ M : Finset (Fin 1),
    (-1 : ℝ) ^ M.card * chainFactor 1 (Lmap π M (![1, 2]) 0)
      (fun j => Lmap π M (![1, 2]) (Fin.succ j)) = 1 / 6 := by
  have hξ : (![1, 2] : Fin 2 → ℝ) ∈ chamber 1 := by
    refine ⟨by norm_num, fun i => ?_⟩
    fin_cases i
    norm_num
  rw [← chain_identity 1 hξ]
  simp [Fin.sum_univ_succ, Fin.prod_univ_succ]
  norm_num

end MaxCaterpillar.TR

#print axioms MaxCaterpillar.TR.lagrange_sum_pow
#print axioms MaxCaterpillar.TR.C3_prod_swap_succ
#print axioms MaxCaterpillar.TR.chain_identity
