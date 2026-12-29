import Proof.Supports

open MaxWidth Filter Asymptotics Finset BigOperators
open Exchange.Counting.Perm.Strong.Density
open scoped Classical

namespace RawSupports
variable {n a b : ℕ} [NeZero n]

lemma raw (net : Network n a b) :
    let occurs := fun R : Finset (Fin n) => ∃ j, (∑ i, net.W₁ j i) = 0 ∧
      (univ.filter fun i => net.W₁ j i ≠ 0) = R
    large net = univ.filter (fun R : Finset (Fin n) => 4 ≤ R.card ∧ occurs R) ∧
    triples net = univ.filter (fun R : Finset (Fin n) => R.card = 3 ∧ occurs R) := by
  intro occurs
  constructor <;> ext R <;> simp only [large, triples, mem_filter, mem_univ, true_and] <;> rfl

theorem density (K D q : ℕ) (hq : 0 < q)
    (A : Fin a → Fin n → ℝ) (u : Fin a → ℝ)
    (B : Fin b → Fin a → ℝ) (v w : Fin b → ℝ) (c : ℝ)
    (he : ∀ x : Fin n → ℝ,
      (∑ k, w k * max 0 ((∑ j, B k j * max 0 ((∑ i, A j i * x i) + u j)) + v k)) + c =
        univ.sup' ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, mem_univ _⟩ x)
    (hb : b ≤ n^D) :
    let r := D+1
    let P := 6*((2*r+2).choose 2)
    let m := 2*r+2+2*r*(2*q)*P
    let C := 2*q*P+2
    let Q := 32*(m+2*r)+4*C*(K*(4096*(r*m^2+m^4)))+1
    let occurs := fun R : Finset (Fin n) => ∃ j, (∑ i, A j i) = 0 ∧
      (univ.filter fun i => A j i ≠ 0) = R
    Q+4*C*(6+m^(2*r)*Q^r) ≤ n →
    (univ.filter fun R : Finset (Fin n) => 4 ≤ R.card ∧ occurs R).card ≤ K*n^3 →
    q*n^3 ≤ (q*(12*D^2+42*D+36)+1)*
      (univ.filter fun R : Finset (Fin n) => R.card = 3 ∧ occurs R).card := by
  intro r P m C Q occurs hn ha
  let net : Network n a b := ⟨A,u,B,v,w,c⟩
  have H := tripleDensityLarge (K := K) (D := D) hq net he
  rw [(raw net).1,(raw net).2] at H
  exact H ha hb hn

theorem eventual (T : ℕ → ℕ)
    (ht : (fun n => (T n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3)) (K D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (a b : ℕ)
      (A : Fin a → Fin n → ℝ) (u : Fin a → ℝ)
      (B : Fin b → Fin a → ℝ) (v w : Fin b → ℝ) (c : ℝ),
      let occurs := fun R : Finset (Fin n) => ∃ j, (∑ i, A j i) = 0 ∧
        (univ.filter fun i => A j i ≠ 0) = R
      (∀ x : Fin n → ℝ,
        (∑ k, w k * max 0 ((∑ j, B k j * max 0 ((∑ i, A j i * x i) + u j)) + v k)) + c =
          univ.sup' ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, mem_univ _⟩ x) →
      (univ.filter fun R : Finset (Fin n) => 4 ≤ R.card ∧ occurs R).card ≤ K*n^3 →
      (univ.filter fun R : Finset (Fin n) => R.card = 3 ∧ occurs R).card ≤ T n →
      n^D < b := by
  filter_upwards [superpolynomial_of_triples T ht K D] with n H inst a b A u B v w c
  let net : Network n a b := ⟨A,u,B,v,w,c⟩
  have h := H a b net
  rw [(raw net).1,(raw net).2] at h
  exact h

#print axioms survives
#print axioms noFour
#print axioms density_cover
#print axioms densityFinite
#print axioms densityAux
#print axioms tripleDensityLarge
#print axioms superpolynomial_of_triples
#print axioms raw
#print axioms density
#print axioms eventual
end RawSupports
