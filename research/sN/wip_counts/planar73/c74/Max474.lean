import research.sN.wip_counts.planar73.c74.Reduce
import research.sN.fiber_padding.Max4General

/-! # The Max4 fiber at widths (7,4): reducible components and the conditional count

All statements concern the genuine symmetry quotient `SymmetryQuotient 4 7 4` of the exact
fiber. `IsReducibleComponent` (from `research/sN/fiber_padding/Paths.lean`) means: the
component contains an exact network having a removable hidden neuron.

Unconditional:
* `max4_7_4_reducible_iff` : reducible components are exactly the padding images of the
  components at (6,4) and at (7,3).
* `max4_7_3_reducible_iff` : at (7,3) reducible components are exactly the padding images of
  the components at (6,3).
* `max4_7_4_exists_reducible`, `max4_7_4_count_pos`.
* `max4_7_4_card_reducible_le`.

Conditional on `HasComponentCount 4 6 4 1` and on reducibility of every (7,3) component:
* `max4_7_4_reducible_unique`, `max4_7_4_count_one_iff`, `max4_7_4_count_eq`.

NOT proved here: `HasComponentCount 4 7 4 n` for any `n`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73.C74

open MaxCaterpillar.Fiber.Padding

/-- With three second-hidden-layer neurons no component is second-reducible. -/
theorem max4_three_not_secondReducible {h₁ : ℕ}
    (C : ConnectedComponents (SymmetryQuotient 4 h₁ 3)) : ¬ IsSecondReducible C := by
  rintro ⟨net, ⟨k, hk⟩, -⟩
  exact not_secondRemovable_of_exact net.val net.property k hk

/-- At widths (7,3) a component is reducible iff it is the padding image of a (6,3)
component. -/
theorem max4_7_3_reducible_iff (C : ConnectedComponents (SymmetryQuotient 4 7 3)) :
    IsReducibleComponent C ↔ C ∈ Set.range (padFC (N := 4) (h₁ := 6) (h₂ := 3)) := by
  rw [isReducibleComponent_iff_first_or_second, ← isFirstReducible_iff_range]
  exact ⟨fun h => h.resolve_right (max4_three_not_secondReducible C), Or.inl⟩

/-- **Reducible components at (7,4).** A component of the (7,4) symmetry quotient contains an
exact network with a removable hidden neuron iff it is the padding image of a (6,4)
component or of a (7,3) component. -/
theorem max4_7_4_reducible_iff (C : ConnectedComponents (SymmetryQuotient 4 7 4)) :
    IsReducibleComponent C ↔
      C ∈ Set.range (padFC (N := 4) (h₁ := 6) (h₂ := 4)) ∨
      C ∈ Set.range (padSC (N := 4) (h₁ := 7) (h₂ := 3)) :=
  isReducibleComponent_iff_range C

theorem max4_7_4_exists_reducible :
    ∃ C : ConnectedComponents (SymmetryQuotient 4 7 4), IsReducibleComponent C :=
  max4_exists_reducible_component_succ_second (h₁ := 7) (h₂ := 3) (by norm_num) le_rfl

/-- Any exact component count at (7,4) is positive. -/
theorem max4_7_4_count_pos {n : ℕ} (h : HasComponentCount 4 7 4 n) : 1 ≤ n := by
  obtain ⟨e⟩ := h
  obtain ⟨C, -⟩ := max4_7_4_exists_reducible
  exact Nat.succ_le_of_lt (Fin.pos (e C))

/-- The number of reducible (7,4) components is at most the number of (6,4) components plus
the number of (7,3) components. -/
theorem max4_7_4_card_reducible_le {a b : ℕ} (h64 : HasComponentCount 4 6 4 a)
    (h73 : HasComponentCount 4 7 3 b) :
    Nat.card {C : ConnectedComponents (SymmetryQuotient 4 7 4) // IsReducibleComponent C} ≤
      a + b :=
  card_reducible_le h64 h73

/-- **Conditional uniqueness of the reducible component.** If the (6,4) quotient is
connected and every (7,3) component is reducible, then the (7,4) quotient has exactly one
reducible component. -/
theorem max4_7_4_reducible_unique (h64 : HasComponentCount 4 6 4 1)
    (h73 : ∀ E : ConnectedComponents (SymmetryQuotient 4 7 3), IsReducibleComponent E) :
    ∃! C : ConnectedComponents (SymmetryQuotient 4 7 4), IsReducibleComponent C := by
  obtain ⟨e⟩ := h64
  have hF : Subsingleton (ConnectedComponents (SymmetryQuotient 4 6 4)) := e.subsingleton
  have hS : ∀ E : ConnectedComponents (SymmetryQuotient 4 7 3), IsFirstReducible E := fun E =>
    ((isReducibleComponent_iff_first_or_second E).1 (h73 E)).resolve_right
      (max4_three_not_secondReducible E)
  obtain ⟨C, hC⟩ := max4_7_4_exists_reducible
  exact ⟨C, hC, fun C' hC' => reducible_eq_of_subsingleton hF hS hC' hC⟩

/-- **Conditional criterion for connectedness of the (7,4) quotient.** Under the same two
hypotheses, the (7,4) quotient is connected iff every one of its components is reducible. -/
theorem max4_7_4_count_one_iff (h64 : HasComponentCount 4 6 4 1)
    (h73 : ∀ E : ConnectedComponents (SymmetryQuotient 4 7 3), IsReducibleComponent E) :
    HasComponentCount 4 7 4 1 ↔
      ∀ C : ConnectedComponents (SymmetryQuotient 4 7 4), IsReducibleComponent C := by
  obtain ⟨C₀, hC₀, huniq⟩ := max4_7_4_reducible_unique h64 h73
  constructor
  · rintro ⟨e⟩ C
    haveI : Subsingleton (ConnectedComponents (SymmetryQuotient 4 7 4)) := e.subsingleton
    rw [Subsingleton.elim C C₀]
    exact hC₀
  · intro hall
    haveI : Inhabited (ConnectedComponents (SymmetryQuotient 4 7 4)) := ⟨C₀⟩
    haveI : Subsingleton (ConnectedComponents (SymmetryQuotient 4 7 4)) :=
      ⟨fun C C' => (huniq C (hall C)).trans (huniq C' (hall C')).symm⟩
    haveI : Unique (ConnectedComponents (SymmetryQuotient 4 7 4)) := Unique.mk' _
    exact ⟨Equiv.equivOfUnique _ _⟩

/-- **Conditional count.** Under the same two hypotheses, any exact component count at
(7,4) equals one plus the number of components containing no exact network with a removable
hidden neuron. -/
theorem max4_7_4_count_eq (h64 : HasComponentCount 4 6 4 1)
    (h73 : ∀ E : ConnectedComponents (SymmetryQuotient 4 7 3), IsReducibleComponent E)
    {n : ℕ} (h : HasComponentCount 4 7 4 n) :
    n = 1 + Nat.card {C : ConnectedComponents (SymmetryQuotient 4 7 4) //
      ¬ IsReducibleComponent C} := by
  classical
  obtain ⟨C₀, hC₀, huniq⟩ := max4_7_4_reducible_unique h64 h73
  obtain ⟨e⟩ := h
  haveI : Finite (ConnectedComponents (SymmetryQuotient 4 7 4)) := Finite.of_equiv _ e.symm
  haveI : Unique {C : ConnectedComponents (SymmetryQuotient 4 7 4) // IsReducibleComponent C} :=
    { default := ⟨C₀, hC₀⟩
      uniq := fun C => Subtype.ext (huniq C.val C.property) }
  have hn : Nat.card (ConnectedComponents (SymmetryQuotient 4 7 4)) = n := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsum := Nat.card_congr (Equiv.sumCompl
    (fun C : ConnectedComponents (SymmetryQuotient 4 7 4) => IsReducibleComponent C))
  rw [Nat.card_sum, Nat.card_unique, hn] at hsum
  exact hsum.symm

end MaxCaterpillar.Fiber.WipPlanar73.C74
