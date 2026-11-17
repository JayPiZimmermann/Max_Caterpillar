import research.sN.tr_two_layers.S_Basics
import research.sN.tr_two_layers.T_LaplaceFd
import research.sN.tr_two_layers.T_LaplaceChain
import research.sN.tr_two_layers.C_ChainIdentity
import research.sN.tr_two_layers.U_Uniqueness

/-! # Lane F: the shallow identity (5.2)

`Fd m = shallowSum m` on all of `ℝ^{m+1}`.  Both sides are continuous (S1).  On the open,
nonempty chamber `chamber m` the transform of `Fd m` is `1 / ((∑ ξ) ∏ ξ)` (T1, Lemma 4), the
transform of each chain source `chainSource π M` is its chain factor (T3, Lemma 9), and by
linearity of the integral the transform of `shallowSum m` is the right side of the chain identity
(C3, Theorem 8).  Hence the difference has vanishing transform on the chamber, and the uniqueness
theorem (U3) shows that it vanishes identically.
-/

open BigOperators MeasureTheory

namespace MaxCaterpillar.TR

/-- The integrand of the transform of `Fd m − shallowSum m`, written by linearity as the
integrand of `Fd m` minus the weighted integrands of the chain sources. -/
theorem F_integrand_split (m : ℕ) (ξ : Fin (m + 1) → ℝ) :
    (fun y : Fin (m + 1) → ℝ => Real.exp (∑ i, ξ i * y i) * (Fd m y - shallowSum m y)) =
      fun y => Real.exp (∑ i, ξ i * y i) * Fd m y -
        (1 / (Nat.factorial (m + 1) : ℝ)) * ∑ π : Equiv.Perm (Fin (m + 1)), ∑ M : Finset (Fin m),
          (-1 : ℝ) ^ M.card * (Real.exp (∑ i, ξ i * y i) * chainSource π M y) := by
  funext y
  rw [mul_sub, shallowSum]
  congr 1
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun M _ => ?_
  ring

/-- On the chamber, `Fd m − shallowSum m` has an absolutely convergent transform, equal to `0`. -/
theorem F_laplace_sub_eq_zero (m : ℕ) {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ chamber m) :
    LaplaceIntegrable (fun y => Fd m y - shallowSum m y) ξ ∧
      laplace (fun y => Fd m y - shallowSum m y) ξ = 0 := by
  have hFd := laplace_Fd m ξ (chamber_pos hξ)
  have hF1 : Integrable (fun y : Fin (m + 1) → ℝ => Real.exp (∑ i, ξ i * y i) * Fd m y) := by
    exact hFd.1
  have hF2 : ∫ y, Real.exp (∑ i, ξ i * y i) * Fd m y = 1 / ((∑ i, ξ i) * ∏ i, ξ i) := by
    exact hFd.2
  have hI : ∀ (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m)),
      Integrable (fun y : Fin (m + 1) → ℝ =>
        (-1 : ℝ) ^ M.card * (Real.exp (∑ i, ξ i * y i) * chainSource π M y)) := by
    intro π M
    have h : Integrable (fun y : Fin (m + 1) → ℝ =>
        Real.exp (∑ i, ξ i * y i) * chainSource π M y) := by
      exact (laplace_chainSource π M hξ).1
    exact h.const_mul _
  have hIπ : ∀ π : Equiv.Perm (Fin (m + 1)),
      Integrable (fun y : Fin (m + 1) → ℝ => ∑ M : Finset (Fin m),
        (-1 : ℝ) ^ M.card * (Real.exp (∑ i, ξ i * y i) * chainSource π M y)) :=
    fun π => integrable_finset_sum _ (fun M _ => hI π M)
  have hIS : Integrable (fun y : Fin (m + 1) → ℝ =>
      ∑ π : Equiv.Perm (Fin (m + 1)), ∑ M : Finset (Fin m),
        (-1 : ℝ) ^ M.card * (Real.exp (∑ i, ξ i * y i) * chainSource π M y)) :=
    integrable_finset_sum _ (fun π _ => hIπ π)
  have hterm : ∀ (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m)),
      ∫ y, (-1 : ℝ) ^ M.card * (Real.exp (∑ i, ξ i * y i) * chainSource π M y) =
        (-1 : ℝ) ^ M.card * chainFactor m (Lmap π M ξ 0) (fun j => Lmap π M ξ (Fin.succ j)) := by
    intro π M
    rw [integral_mul_left]
    congr 1
    exact (laplace_chainSource π M hξ).2
  have hsum : ∫ y, ∑ π : Equiv.Perm (Fin (m + 1)), ∑ M : Finset (Fin m),
        (-1 : ℝ) ^ M.card * (Real.exp (∑ i, ξ i * y i) * chainSource π M y) =
      ∑ π : Equiv.Perm (Fin (m + 1)), ∑ M : Finset (Fin m),
        (-1 : ℝ) ^ M.card * chainFactor m (Lmap π M ξ 0) (fun j => Lmap π M ξ (Fin.succ j)) := by
    rw [integral_finset_sum _ (fun π _ => hIπ π)]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [integral_finset_sum _ (fun M _ => hI π M)]
    exact Finset.sum_congr rfl fun M _ => hterm π M
  have hA : Integrable (fun y : Fin (m + 1) → ℝ =>
      Real.exp (∑ i, ξ i * y i) * (Fd m y - shallowSum m y)) := by
    rw [F_integrand_split m ξ]
    exact hF1.sub (hIS.const_mul _)
  have hB : ∫ y, Real.exp (∑ i, ξ i * y i) * (Fd m y - shallowSum m y) = 0 := by
    rw [F_integrand_split m ξ, integral_sub hF1 (hIS.const_mul _), integral_mul_left, hsum, hF2,
      chain_identity m hξ, sub_self]
  exact ⟨hA, hB⟩

/-- **Shallow identity (5.2).** The incremental maximum `F_{m+1}` equals the signed average
`(1/(m+1)!) ∑_π ∑_M (−1)^|M| g_{π,M}` of the chain sources, everywhere on `ℝ^{m+1}`. -/
theorem shallow_identity (m : ℕ) (x : Fin (m + 1) → ℝ) : Fd m x = shallowSum m x := by
  have key : Fd m x - shallowSum m x = 0 :=
    laplace_uniqueness (fun y => Fd m y - shallowSum m y)
      ((continuous_Fd m).sub (continuous_shallowSum m)) (isOpen_chamber m) (chamber_nonempty m)
      (fun ξ hξ => (F_laplace_sub_eq_zero m hξ).1) (fun ξ hξ => (F_laplace_sub_eq_zero m hξ).2) x
  exact sub_eq_zero.1 key

/-! Sanity instance (`m = 1`, the example of SPEC section 1): at `x = (−1, 2)` the incremental
maximum is `relu (−2) = 0`, and the identity specializes to `Fd 1 x = shallowSum 1 x`. -/
example : Fd 1 ![-1, 2] = shallowSum 1 ![-1, 2] := shallow_identity 1 _

#print axioms F_integrand_split
#print axioms F_laplace_sub_eq_zero
#print axioms shallow_identity

end MaxCaterpillar.TR
