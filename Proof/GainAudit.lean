import Proof.Gain
open BigOperators
namespace MaxWidth
theorem raw_mixed {n a b : ℕ} [NeZero n]
    (A : Fin a → Fin n → ℝ) (u : Fin a → ℝ)
    (B : Fin b → Fin a → ℝ) (v w : Fin b → ℝ) (d : ℝ)
    (h : ∀ x : Fin n → ℝ, ∃ i, (∀ j, x j ≤ x i) ∧
       (∑ k, w k * max 0 ((∑ j, B k j * max 0 ((∑ t, A j t * x t) + u j)) + v k)) + d = x i)
    (ha : a ≤ n^2) (hn : 2^13100 ≤ n) :
    Real.sqrt n * (Real.log n - 532*Real.log 2)*525/11264 < Real.log b := by
  let net : Network n a b := ⟨A,u,B,v,w,d⟩
  have he : ∀ x, net.eval x = Maximum n x := by
    intro x
    obtain ⟨i,hi,hw⟩ := h x
    exact hw.trans (le_antisymm (Finset.le_sup' x (Finset.mem_univ i))
      (Finset.sup'_le _ _ (fun j _ => hi j)))
  exact quadratic_log_mixed net he ha hn
end MaxWidth

#print axioms MaxWidth.raw_mixed
