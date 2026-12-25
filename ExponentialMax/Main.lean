module

public import ExponentialMax.Assembly
public import ExponentialMax.Compiler
public import ExponentialMax.Family
public import ExponentialMax.Sum

@[expose] public section

namespace ExponentialMax

noncomputable section

private theorem readout_mono {N : ℕ} {U V : Finset (Fn N)} (h : U ⊆ V) :
    readout (U : Set (Fn N)) ≤ readout (V : Set (Fn N)) := by
  refine sup_le_sup_left (Submodule.span_mono ?_) _
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, h hg, rfl⟩

set_option maxHeartbeats 800000 in
private theorem expansion (N : ℕ) [NeZero N] :
    ∃ V : Finset (Fn N),
      (V.card : ℝ) ≤ (Real.sqrt 17 - 1) / 8 * (((71 + 17 * Real.sqrt 17) / 16) ^ N -
        ((109 + 27 * Real.sqrt 17) / 32) ^ N) ∧
      (∀ f ∈ V, f ∈ shallow N) ∧ Maximum N ∈ readout (V : Set (Fn N)) := by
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
    rw [Finset.sum_coe_sort I (fun L => τ * s * (z⁻¹) ^ (N - L.card) * (s ^ 2) ^ L.card)]
    exact le_of_eq (sum_bound Q (by simp [Q]))
  · intro f hf
    obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.mp hf
    exact hsh l f hl
  · refine assemble (N := N) (readout (V : Set (Fn N))) ?_
    intro L hL
    have hLI : L ∈ I := Finset.mem_erase.mpr
      ⟨hL.ne_empty, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
    let l : I := ⟨L, hLI⟩
    have hu : U l ⊆ V := fun _ h => Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, h⟩
    exact readout_mono hu (hA l)

/-- Main exponential width theorem in `Network` form. -/
theorem exponential_max_main (N : ℕ) [NeZero N] :
    ∃ h₂ : ℕ, (h₂ : ℝ) ≤ 2 + (Real.sqrt 17 - 1) / 8 *
        (((71 + 17 * Real.sqrt 17) / 16) ^ N - ((109 + 27 * Real.sqrt 17) / 32) ^ N) ∧
      ∃ net : Network N (firstWidth N) h₂,
        (∀ x, net.eval x = Maximum N x) ∧
          net.HasRationalWeights ∧ net.HasZeroBiases := by
  obtain ⟨V, hcard, hsh, hm⟩ := expansion N
  refine ⟨V.card + 2, ?_, compile V hsh hm⟩
  push_cast
  linarith [hcard]

/-- Pure-Mathlib rational matrix form of the main exponential width theorem. -/
theorem exponential_max_rat_matrices_main (N : ℕ) (hN : 0 < N) :
    ∃ (h₂ : ℕ)
      (W₁ : Fin (N.choose 2 + N + 1) → Fin N → ℚ)
      (W₂ : Fin h₂ → Fin (N.choose 2 + N + 1) → ℚ)
      (w₃ : Fin h₂ → ℚ),
      (h₂ : ℝ) ≤ 2 + (Real.sqrt 17 - 1) / 8 *
        (((71 + 17 * Real.sqrt 17) / 16) ^ N - ((109 + 27 * Real.sqrt 17) / 32) ^ N) ∧
      ∀ (x : Fin N → ℝ) (i₀ : Fin N),
        (∀ i : Fin N, x i ≤ x i₀) →
        (∑ k : Fin h₂, (w₃ k : ℝ) * max (0 : ℝ)
          (∑ j : Fin (N.choose 2 + N + 1), (W₂ k j : ℝ) * max (0 : ℝ)
            (∑ i : Fin N, (W₁ j i : ℝ) * x i))) = x i₀ := by
  haveI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨h₂, hbound, net, heval, ⟨hW₁, hW₂, hw₃⟩, ⟨hb₁, hb₂, hb₃⟩⟩ := exponential_max_main N
  choose W₁ hW₁_eq using hW₁
  choose W₂ hW₂_eq using hW₂
  choose w₃ hw₃_eq using hw₃
  refine ⟨h₂, W₁, W₂, w₃, hbound, fun x i₀ hi₀ => ?_⟩
  have hmax : Maximum N x = x i₀ := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i _ => hi₀ i
    · exact Finset.le_sup' x (Finset.mem_univ i₀)
  rw [← hmax, ← heval x]
  unfold Network.eval relu firstWidth at *
  simp [hb₁, hb₂, hb₃, hW₁_eq, hW₂_eq, hw₃_eq]

end
end ExponentialMax
