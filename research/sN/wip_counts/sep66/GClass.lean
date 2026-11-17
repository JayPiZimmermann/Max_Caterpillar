import research.sN.wip_counts.sep66.GZ2
import research.sN.wip_counts.sep66.GTwo
import research.sN.wip_counts.sep66.GThree
import research.sN.wip_counts.sep66.GFour

/-! # T3: first-matrix classification of exact Max4 networks of first width six,
for every second width

Every exact `Network 4 6 h₂` (arbitrary real weights and biases) has a paired, mixed,
star, star-nonroot (`SNForm`) or inward-fork (`ForkForm`) first matrix.  The first three
are the library forms; the last two are exactly the forms that the library excludes at
`h₂ = 5` by the residual gate count `≤ h₂ - 2 = 3` (`StarNonroot.network_excluded`,
`ForkExclusion.not_exact_network`).  `SNForm` is inhabited at `h₂ = 6`
(`SNMain.lean`), so the disjunct cannot be dropped for `h₂ ≥ 6`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipSep66

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Count65
open MaxCaterpillar.Fiber.Count65.FrameTransport

variable {h₂ : ℕ}

/-- **T3, four-invariant-row version.** -/
theorem max4_six_four_invariant_form (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hz : (Finset.univ.filter fun j => (∑ i, net.W₁ j i) = 0).card = 4) :
    PairedForm net ∨ MixedForm net ∨ StarForm net ∨ SNForm net ∨ ForkForm net := by
  classical
  have hcard : (invRows net).card = 4 := hz
  let e : Fin 4 ≃ invRows net := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, hcard])
  rcases enum_root_card_cases net hnet hcard e with h2 | h3 | h4
  · exact Or.inr (Or.inr (Or.inr (Or.inr (network_two_root_forkG net hnet e h2))))
  · rcases network_three_root_count_formsG net hnet e h3 with hm | hs | hsn
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr (Or.inl hs))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hsn)))
  · rcases four_root_formsG net hnet hcard (all_invariant_roots_of_card_fourG net e h4)
      with hp | hs
    · exact Or.inl hp
    · exact Or.inr (Or.inr (Or.inl hs))

/-- **T3.** Five first-matrix forms exhaust the exact Max4 networks of first width six,
for every second width `h₂`, arbitrary real weights and biases. -/
theorem max4_six_first_matrix_forms (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x) :
    PairedForm net ∨ MixedForm net ∨ StarForm net ∨ SNForm net ∨ ForkForm net := by
  rcases max4_six_invariant_row_count net hnet with h2 | h4
  · exact Or.inl (pairedForm_of_two_invariantG net hnet h2)
  · exact max4_six_four_invariant_form net hnet h4

#print axioms max4_six_four_invariant_form
#print axioms max4_six_first_matrix_forms
end MaxCaterpillar.Fiber.WipSep66
