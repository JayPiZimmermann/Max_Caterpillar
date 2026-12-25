import MaxCaterpillar.Exponential.Recurrence
import MaxCaterpillar.Exponential.Count
import MaxCaterpillar.Exponential.Decode

namespace MaxCaterpillar.Exponential
noncomputable section

/-- All terminal comparisons for one nonempty subset. -/
theorem family {N : ℕ} (L : Finset (Fin N)) (hL : L.Nonempty) :
    ∃ V : Finset (Fn N),
      (V.card : ℝ) ≤ τ * s * (z⁻¹)^(N - L.card) * (s^2)^L.card ∧
      (∀ f ∈ V, f ∈ shallow N) ∧
      fixed (Finset.univ \ L) L.card (offset L) ∈ readout V := by
  classical
  letI : DecidableEq (Fn N) := Classical.decEq _
  let M := (Finset.univ \ L).toList
  have hm : M.length = N - L.card := by
    simp [M, Finset.card_sdiff (Finset.subset_univ _)]
  have hr := Finset.card_pos.mpr hL
  obtain ⟨K,hK,hcount⟩ := forest_bound M.length L.card hr
  obtain ⟨U,hU,hsh,hbank⟩ := bank M L.card K hK
  let V := U.image (fun g => offset L + g)
  have hoff : offset L ∈ shallow N :=
    (shallow N).neg_mem ((shallow N).sum_mem fun i _ => coord_mem i)
  refine ⟨V, ?_, ?_, ?_⟩
  · rw [hm] at hcount
    exact le_trans (Nat.cast_le.mpr (Finset.card_image_le.trans hU)) hcount
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    exact (shallow N).add_mem hoff (hsh g hg)
  · have hW : ∀ g, Has .forest M L.card g →
        (fun x => relu ((offset L + g) x)) ∈ readout V := by
      intro g hg
      exact Submodule.mem_sup_right
        (Submodule.subset_span ⟨offset L + g,
          Finset.mem_image_of_mem _ (hbank g hg), rfl⟩)
    have ht : offset L + 0 ∈ readout V := by
      rw [add_zero]
      exact Submodule.mem_sup_left hoff
    have hex := (Pack.start M).expand (offset L) (readout V) le_sup_left M L.card
      hW (Finset.nodup_toList _) (Nat.zero_add _) ht
    simpa [M] using hex.2 hr.ne'

end
end MaxCaterpillar.Exponential
