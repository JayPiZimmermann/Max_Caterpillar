import MaxCaterpillar.Exponential.Assembly
import MaxCaterpillar.Exponential.Compiler
import MaxCaterpillar.Exponential.Family
import MaxCaterpillar.Exponential.Sum

/-!
# Exact maximum with two hidden ReLU layers

Each nonempty subset specifies a water level. Ordered trees give a finite
family of second hidden layer inputs for that level. Take the union of
these families and use inclusion-exclusion to recover the maximum.
-/

open BigOperators
namespace MaxCaterpillar.Exponential
noncomputable section

private theorem readout_mono {N : ℕ} {U V : Finset (Fn N)} (h : U ⊆ V) :
    readout (U : Set (Fn N)) ≤ readout (V : Set (Fn N)) :=
  sup_le_sup_left (Submodule.span_mono (Set.image_subset _ (Finset.coe_subset.mpr h))) _

set_option maxHeartbeats 800000 in
private theorem expansion (N : ℕ) [NeZero N] :
    ∃ V : Finset (Fn N),
      (V.card : ℝ) ≤ (Real.sqrt 17 - 1) / 8 * (((71 + 17 * Real.sqrt 17) / 16)^N -
        ((109 + 27 * Real.sqrt 17) / 32)^N) ∧
      (∀ f ∈ V, f ∈ shallow N) ∧ Maximum N ∈ readout V := by
  classical
  letI : DecidableEq (Fn N) := Classical.decEq _
  let Q : Finset (Fin N) := Finset.univ
  let I := Q.powerset.erase ∅
  have hn : ∀ l : I, l.val.Nonempty := fun l =>
    Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase l.property)
  choose U hU hsh hA using fun l : I => family l.val (hn l)
  let V := Finset.univ.biUnion U
  refine ⟨V, ?_, ?_, ?_⟩
  · have hcard : V.card ≤ ∑ l : I, (U l).card := Finset.card_biUnion_le
    refine le_trans (Nat.cast_le.mpr hcard) ?_
    rw [Nat.cast_sum]
    refine le_trans (Finset.sum_le_sum (fun l _ => hU l)) ?_
    rw [Finset.sum_coe_sort I (fun L => τ * s * (z⁻¹)^(N - L.card) * (s^2)^L.card)]
    exact le_of_eq (sum_bound Q (by simp [Q]))
  · intro f hf
    obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.mp hf
    exact hsh l f hl
  · refine assemble (N := N) (readout (V : Set (Fn N))) ?_
    intro L hL
    have hLI : L ∈ I := Finset.mem_erase.mpr
      ⟨hL.ne_empty, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
    let l : I := ⟨L,hLI⟩
    have hu : U l ⊆ V := fun _ h => Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, h⟩
    exact readout_mono hu (hA l)

end
end MaxCaterpillar.Exponential

namespace MaxCaterpillar
open Exponential

/-- For every positive arity, a rational zero-bias network computes the
coordinate maximum everywhere. The two hidden layers have widths
`firstWidth N` and `h₂`. The output is linear and there are no skip connections. -/
theorem exponential_max (N : ℕ) [NeZero N] :
    ∃ h₂ : ℕ, (h₂ : ℝ) ≤ 2 + (Real.sqrt 17 - 1) / 8 *
        (((71 + 17 * Real.sqrt 17) / 16)^N - ((109 + 27 * Real.sqrt 17) / 32)^N) ∧
      ∃ net : Network N (firstWidth N) h₂,
        (∀ x, net.eval x = Maximum N x) ∧ net.HasRationalWeights ∧ net.HasZeroBiases := by
  obtain ⟨V,hcard,hsh,hm⟩ := expansion N
  refine ⟨V.card + 2, ?_, compile V hsh hm⟩
  push_cast
  rw [add_comm]
  exact add_le_add_left hcard _

end MaxCaterpillar
