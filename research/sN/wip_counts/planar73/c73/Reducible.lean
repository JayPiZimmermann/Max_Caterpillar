import research.sN.wip_counts.planar73.c73.Families
import research.sN.wip_counts.planar73.c74.Max474

/-! # Reducible components of the (7,3) and (8,3) symmetry quotients

Uses the quotient-level padding map `C74.padFC` of the sibling directory
`research/sN/fiber_counts/c74` (zero neuron inserted at index `0`) and relates it to
`padFiber 1` (zero neuron appended at the end).

Unconditional: the padding map `padFC : π₀ Q(6,3) → π₀ Q(7,3)` identifies the classes of the
signed and of the split network (`padFC_sgn63_eq_spl63`), and the same at (8,3).

Conditional (hypotheses are stated explicitly and are NOT proved here): if the classes of
`sgn63` and `spl63` exhaust `π₀ Q(6,3)`, there is exactly one reducible component at (7,3),
and the (7,3) quotient is connected iff every component is reducible.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73.C73

open BigOperators Frontier MaxCaterpillar.Fiber.Padding MaxCaterpillar.Fiber.WipPlanar73.C74

section Generic

variable {N h₁ h₂ : ℕ}

theorem removeFirst_padFirst (net : Network N h₁ h₂) :
    removeFirst (net.padFirst 1) (Fin.last h₁) = net := by
  apply net_ext
  · funext j'
    show Fin.append net.W₁ (fun _ _ => 0) ((Fin.last h₁).succAbove j') = net.W₁ j'
    rw [Fin.succAbove_last]
    exact Fin.append_left _ _ j'
  · funext j'
    show Fin.append net.b₁ (fun _ => 0) ((Fin.last h₁).succAbove j') = net.b₁ j'
    rw [Fin.succAbove_last]
    exact Fin.append_left _ _ j'
  · funext k j'
    show Fin.append (net.W₂ k) (fun _ => 0) ((Fin.last h₁).succAbove j') = net.W₂ k j'
    rw [Fin.succAbove_last]
    exact Fin.append_left _ _ j'
  · rfl
  · rfl
  · rfl

theorem padFirst_last_outDead (net : Network N h₁ h₂) :
    FirstOutDead (net.padFirst 1) (Fin.last h₁) := by
  intro k
  have hlast : Fin.last h₁ = Fin.natAdd h₁ (0 : Fin 1) := by
    apply Fin.ext; simp
  show Fin.append (net.W₂ k) (fun _ => 0) (Fin.last h₁) = 0
  rw [hlast, Fin.append_right]

variable [NeZero N]

/-- Appending a zero neuron at the end and inserting one at index `0` give the same
component of the symmetry quotient. -/
theorem mk_padFiber_eq_padFC (a : ExactFiber N h₁ h₂) :
    (ConnectedComponents.mk (quotientMk (padFiber 1 a)) :
        ConnectedComponents (SymmetryQuotient N (h₁ + 1) h₂)) =
      padFC (ConnectedComponents.mk (quotientMk a)) := by
  have hrem : FirstRemovable (padFiber 1 a).val (Fin.last h₁) :=
    Or.inl (padFirst_last_outDead a.val)
  rw [component_eq_padFC_of_firstRemovable (padFiber 1 a) (Fin.last h₁) hrem]
  have e : removeFirstFiber (padFiber 1 a) (Fin.last h₁) hrem = a :=
    Subtype.ext (removeFirst_padFirst a.val)
  rw [e]

/-- Networks whose paddings are joined in the larger exact fiber have the same image under
the padding map on components. -/
theorem padFC_eq_of_joined_pad {a b : ExactFiber N h₁ h₂}
    (h : Joined (padFiber 1 a) (padFiber 1 b)) :
    (padFC (ConnectedComponents.mk (quotientMk a)) :
        ConnectedComponents (SymmetryQuotient N (h₁ + 1) h₂)) =
      padFC (ConnectedComponents.mk (quotientMk b)) := by
  rw [← mk_padFiber_eq_padFC, ← mk_padFiber_eq_padFC]
  exact component_mk_eq_of_joined h

/-- If there is exactly one reducible component, the quotient has exactly one component iff
every component is reducible. -/
theorem count_one_iff_of_unique_reducible
    (hu : ∃! C : ConnectedComponents (SymmetryQuotient N h₁ h₂), IsReducibleComponent C) :
    HasComponentCount N h₁ h₂ 1 ↔
      ∀ C : ConnectedComponents (SymmetryQuotient N h₁ h₂), IsReducibleComponent C := by
  obtain ⟨C₀, hC₀, huniq⟩ := hu
  constructor
  · rintro ⟨e⟩ C
    haveI : Subsingleton (ConnectedComponents (SymmetryQuotient N h₁ h₂)) := e.subsingleton
    rw [Subsingleton.elim C C₀]
    exact hC₀
  · intro hall
    haveI : Inhabited (ConnectedComponents (SymmetryQuotient N h₁ h₂)) := ⟨C₀⟩
    haveI : Subsingleton (ConnectedComponents (SymmetryQuotient N h₁ h₂)) :=
      ⟨fun C C' => (huniq C (hall C)).trans (huniq C' (hall C')).symm⟩
    haveI : Unique (ConnectedComponents (SymmetryQuotient N h₁ h₂)) := Unique.mk' _
    exact ⟨Equiv.equivOfUnique _ _⟩

end Generic

/-! ## Widths (7,3) -/

/-- **The signed and the split (6,3) component have the same padding at (7,3).** -/
theorem padFC_sgn63_eq_spl63 :
    (padFC (ConnectedComponents.mk (quotientMk sgn63)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      padFC (ConnectedComponents.mk (quotientMk spl63)) :=
  padFC_eq_of_joined_pad joined_pad_sgn_spl

/-- Every member of the three explicit (6,3) families has the same padding image at (7,3)
as `maxFourNet`. -/
theorem padFC_family (a : ExactFiber 4 6 3) (ha : InFamily a.val) :
    (padFC (ConnectedComponents.mk (quotientMk a)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      padFC (ConnectedComponents.mk (quotientMk sgn63)) :=
  padFC_eq_of_joined_pad (joined_pad_family a ha)

/-- If the two classes are different at (6,3), the padding map on components is not
injective. -/
theorem padFC_not_injective_of_ne
    (hne : (ConnectedComponents.mk (quotientMk sgn63) :
        ConnectedComponents (SymmetryQuotient 4 6 3)) ≠ ConnectedComponents.mk (quotientMk spl63)) :
    ¬ Function.Injective (padFC (N := 4) (h₁ := 6) (h₂ := 3)) :=
  fun hinj => hne (hinj padFC_sgn63_eq_spl63)

/-- The component of the padded `maxFourNet` is reducible. -/
theorem reducible_padFC_sgn63 :
    IsReducibleComponent (padFC (ConnectedComponents.mk (quotientMk sgn63)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) :=
  (max4_7_3_reducible_iff _).2 ⟨_, rfl⟩

/-- **Conditional.** If every component of the (6,3) quotient is the component of the signed
network `maxFourNet` or of the split network `splitNet 0`, then the (7,3) quotient has
exactly one reducible component. -/
theorem max4_7_3_reducible_unique_of_two
    (h63 : ∀ G : ConnectedComponents (SymmetryQuotient 4 6 3),
      G = ConnectedComponents.mk (quotientMk sgn63) ∨
      G = ConnectedComponents.mk (quotientMk spl63)) :
    ∃! C : ConnectedComponents (SymmetryQuotient 4 7 3), IsReducibleComponent C := by
  refine ⟨_, reducible_padFC_sgn63, fun C hC => ?_⟩
  obtain ⟨G, rfl⟩ := (max4_7_3_reducible_iff C).1 hC
  rcases h63 G with rfl | rfl
  · rfl
  · exact padFC_sgn63_eq_spl63.symm

/-- **Conditional.** Under the same hypothesis the (7,3) quotient is connected iff every
component contains an exact network with a removable hidden neuron. -/
theorem max4_7_3_count_one_iff_of_two
    (h63 : ∀ G : ConnectedComponents (SymmetryQuotient 4 6 3),
      G = ConnectedComponents.mk (quotientMk sgn63) ∨
      G = ConnectedComponents.mk (quotientMk spl63)) :
    HasComponentCount 4 7 3 1 ↔
      ∀ C : ConnectedComponents (SymmetryQuotient 4 7 3), IsReducibleComponent C :=
  count_one_iff_of_unique_reducible (max4_7_3_reducible_unique_of_two h63)

/-! ## Widths (8,3) -/

/-- At widths (8,3) a component is reducible iff it is the padding image of a (7,3)
component. -/
theorem max4_8_3_reducible_iff (C : ConnectedComponents (SymmetryQuotient 4 8 3)) :
    IsReducibleComponent C ↔ C ∈ Set.range (padFC (N := 4) (h₁ := 7) (h₂ := 3)) := by
  rw [isReducibleComponent_iff_first_or_second, ← isFirstReducible_iff_range]
  exact ⟨fun h => h.resolve_right (max4_three_not_secondReducible C), Or.inl⟩

/-- The twice padded signed and split networks lie in one component at (8,3). -/
theorem padFC_padFC_sgn63_eq_spl63 :
    (padFC (padFC (ConnectedComponents.mk (quotientMk sgn63))) :
        ConnectedComponents (SymmetryQuotient 4 8 3)) =
      padFC (padFC (ConnectedComponents.mk (quotientMk spl63))) :=
  congrArg padFC padFC_sgn63_eq_spl63

theorem padFC_padFC_family (a : ExactFiber 4 6 3) (ha : InFamily a.val) :
    (padFC (padFC (ConnectedComponents.mk (quotientMk a))) :
        ConnectedComponents (SymmetryQuotient 4 8 3)) =
      padFC (padFC (ConnectedComponents.mk (quotientMk sgn63))) :=
  congrArg padFC (padFC_family a ha)

/-- **Conditional.** If the (6,3) quotient has only the signed and the split component and
every (7,3) component is reducible, the (8,3) quotient has exactly one reducible component. -/
theorem max4_8_3_reducible_unique_of_two
    (h63 : ∀ G : ConnectedComponents (SymmetryQuotient 4 6 3),
      G = ConnectedComponents.mk (quotientMk sgn63) ∨
      G = ConnectedComponents.mk (quotientMk spl63))
    (h73 : ∀ E : ConnectedComponents (SymmetryQuotient 4 7 3), IsReducibleComponent E) :
    ∃! C : ConnectedComponents (SymmetryQuotient 4 8 3), IsReducibleComponent C := by
  obtain ⟨E₀, -, huniq⟩ := max4_7_3_reducible_unique_of_two h63
  refine ⟨padFC E₀, (max4_8_3_reducible_iff _).2 ⟨_, rfl⟩, fun C hC => ?_⟩
  obtain ⟨E, rfl⟩ := (max4_8_3_reducible_iff C).1 hC
  rw [huniq E (h73 E)]

/-- **Conditional.** Under the same two hypotheses the (8,3) quotient is connected iff every
one of its components is reducible. -/
theorem max4_8_3_count_one_iff_of_two
    (h63 : ∀ G : ConnectedComponents (SymmetryQuotient 4 6 3),
      G = ConnectedComponents.mk (quotientMk sgn63) ∨
      G = ConnectedComponents.mk (quotientMk spl63))
    (h73 : ∀ E : ConnectedComponents (SymmetryQuotient 4 7 3), IsReducibleComponent E) :
    HasComponentCount 4 8 3 1 ↔
      ∀ C : ConnectedComponents (SymmetryQuotient 4 8 3), IsReducibleComponent C :=
  count_one_iff_of_unique_reducible (max4_8_3_reducible_unique_of_two h63 h73)

end MaxCaterpillar.Fiber.WipPlanar73.C73
