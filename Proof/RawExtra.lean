import Proof.Sizes
import Proof.RawAudit

/-! Quantify the two extensions directly over the six arrays and the input labels. -/
open MaxWidth Filter Asymptotics Finset BigOperators
open Exchange.Counting.Perm.Strong.Density
open scoped Classical
namespace RawSupports

theorem subset (T : ℕ → ℕ)
    (ht : (fun m => (T m : ℝ)) =o[atTop] (fun m => (m : ℝ)^3)) (K p d : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero m] (n : ℕ) [NeZero n] (a b : ℕ)
      (A : Fin a → Fin n → ℝ) (u : Fin a → ℝ)
      (B : Fin b → Fin a → ℝ) (v w : Fin b → ℝ) (c : ℝ)
      (f : Fin m ↪ Fin n), n ≤ m^p →
      let occurs := fun R : Finset (Fin n) => ∃ j, (∑ i, A j i) = 0 ∧
        (univ.filter fun i => A j i ≠ 0) = R
      (∀ x : Fin n → ℝ,
        (∑ k, w k * max 0 ((∑ j, B k j * max 0 ((∑ i, A j i * x i) + u j)) + v k)) + c =
          univ.sup' ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, mem_univ _⟩ x) →
      ((univ.filter fun R : Finset (Fin n) => 4 ≤ R.card ∧ occurs R).filter
        (· ⊆ univ.map f)).card ≤ K*m^3 →
      ((univ.filter fun R : Finset (Fin n) => R.card = 3 ∧ occurs R).filter
        (· ⊆ univ.map f)).card ≤ T m → n^d < b := by
  filter_upwards [superpolynomial_on_subset T ht K p d] with m h _ n _ a b A u B v w c f hp
  let net : Network n a b := ⟨A,u,B,v,w,c⟩
  have H := h n a b net f hp
  rw [(raw net).1,(raw net).2] at H
  exact H

theorem sizes (T : ℕ → ℕ)
    (ht : (fun n => (T n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3)) {p : ℕ} (hp : 0 < p) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (a b : ℕ)
      (A : Fin a → Fin n → ℝ) (u : Fin a → ℝ)
      (B : Fin b → Fin a → ℝ) (v w : Fin b → ℝ) (c : ℝ),
      let occurs := fun R : Finset (Fin n) => ∃ j, (∑ i, A j i) = 0 ∧
        (univ.filter fun i => A j i ≠ 0) = R
      (∀ x : Fin n → ℝ,
        (∑ k, w k * max 0 ((∑ j, B k j * max 0 ((∑ i, A j i * x i) + u j)) + v k)) + c =
          univ.sup' ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, mem_univ _⟩ x) →
      (univ.filter fun R : Finset (Fin n) => R.card = 3 ∧ occurs R).card ≤ T n →
      (∀ k : ℕ, 4 ≤ k →
        (univ.filter fun R : Finset (Fin n) => R.card = k ∧ occurs R).card^p*n^(k-3) ≤ (n^k)^p) →
      n^d < b := by
  filter_upwards [superpolynomial_by_size T ht hp d] with n h _ a b A u B v w c occurs he hs hk
  let net : Network n a b := ⟨A,u,B,v,w,c⟩
  apply h a b net he
  · rw [(raw net).2]; exact hs
  intro k h4
  have eq : ((large net).filter fun R => R.card = k) =
      (univ.filter fun R : Finset (Fin n) => R.card = k ∧ occurs R) := by
    rw [(raw net).1]
    ext R
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.symm ▸ h4,h.2⟩,h.1⟩⟩
  rw [eq]
  exact hk _ h4

#print axioms subset
#print axioms sizes
end RawSupports
