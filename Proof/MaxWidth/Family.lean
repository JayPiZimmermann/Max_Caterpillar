import Proof.MaxWidth.Fan

/-! A support seen many times needs only one entry in the sampling list. -/
open MaxWidth MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open BigOperators Finset
namespace Exchange
variable {n a b h : ℕ} {net : Network n a b} {R : Fin h → Finset (Fin n)}

def Lists (net : Network n a b) (R : Fin h → Finset (Fin n)) : Prop :=
  ∀ i, ∑ j, net.W₁ i j = 0 → 3 ≤ (rowSupport (net.W₁ i)).card →
    ∃ t, rowSupport (net.W₁ i) = R t

lemma Lists.all (net : Network n a b) : Lists net (fun i => rowSupport (net.W₁ i)) :=
  fun i _ _ => ⟨i,rfl⟩

variable {N : Fan n a b}

lemma Lists.fan (hR : Lists net R) (hz : ∀ i, ∑ j, N.A i j = 0)
    (rows : ∀ i, N.A i = net.W₁ i ∨ N.A i = 0) (i : Fin a) :
    (rowSupport (N.A i)).card ≤ 2 ∨ ∃ j, rowSupport (N.A i) = R j := by
  rcases rows i with e|e
  · rw [e]
    by_cases h : (rowSupport (net.W₁ i)).card ≤ 2
    · exact .inl h
    · exact .inr (hR i (by rw [← e]; exact hz i) (by omega))
  · left; simp [e,rowSupport]

lemma Lists.small (hR : Lists net R) (hz : ∀ i, ∑ j, N.A i j = 0)
    (rows : ∀ i, N.A i = net.W₁ i ∨ N.A i = 0) (T : Finset (Fin n))
    (ht : ∀ j, R j ⊆ T → (R j).card ≤ 2) (i : Fin a) :
    rowSupport (N.A i) ⊆ T → (rowSupport (N.A i)).card ≤ 2 := by
  rcases hR.fan hz rows i with hi|⟨j,e⟩
  · exact fun _ => hi
  · rw [e]; exact ht j

end Exchange
