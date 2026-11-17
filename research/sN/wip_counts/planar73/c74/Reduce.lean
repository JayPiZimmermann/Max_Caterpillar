import research.sN.wip_counts.planar73.c74.Pad
import Mathlib.Data.Finite.Card

/-! # Reducible components are exactly the images of the two padding maps

For arbitrary `N`, `h₁`, `h₂`:

* `component_eq_padFC_of_firstRemovable` : an exact network with a removable
  first-hidden-layer neuron `j` lies, in the symmetry quotient, in the component
  `padFC [removeFirst net j]`.
* `component_eq_padSC_of_secondRemovable` : the same for the second hidden layer.
* `isReducibleComponent_iff_range` : a component of the `(h₁+1, h₂+1)` quotient is reducible
  iff it lies in `range padFC ∪ range padSC`.
* `reducible_eq_of_subsingleton` : gluing criterion for uniqueness of the reducible component.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73.C74

open BigOperators MaxCaterpillar.Fiber.Padding

variable {N h₁ h₂ : ℕ}

/-! ## Network identities -/

theorem permute_zeroIn_eq_padF (net : Network N (h₁ + 1) h₂) (j : Fin (h₁ + 1))
    (h : FirstOutDead net j) :
    permuteHidden (scaleFirstIn net j 0) j.cycleRange.symm (Equiv.refl _) =
      padF (removeFirst net j) := by
  apply net_ext
  · funext j' i
    refine Fin.cases ?_ (fun j'' => ?_) j'
    · simp only [permuteHidden, scaleFirstIn, padF, Fin.cycleRange_symm_zero, mult_self,
        zero_mul, cons0_zero]
    · simp only [permuteHidden, scaleFirstIn, padF, removeFirst, Fin.cycleRange_symm_succ,
        mult_of_ne (Fin.succAbove_ne j j''), one_mul, cons0_succ]
  · funext j'
    refine Fin.cases ?_ (fun j'' => ?_) j'
    · simp only [permuteHidden, scaleFirstIn, padF, Fin.cycleRange_symm_zero, mult_self,
        zero_mul, cons0_zero]
    · simp only [permuteHidden, scaleFirstIn, padF, removeFirst, Fin.cycleRange_symm_succ,
        mult_of_ne (Fin.succAbove_ne j j''), one_mul, cons0_succ]
  · funext k j'
    refine Fin.cases ?_ (fun j'' => ?_) j'
    · simp only [permuteHidden, scaleFirstIn, padF, Fin.cycleRange_symm_zero, Equiv.refl_apply,
        h k, cons0_zero]
    · simp only [permuteHidden, scaleFirstIn, padF, removeFirst, Fin.cycleRange_symm_succ,
        Equiv.refl_apply, cons0_succ]
  · rfl
  · rfl
  · rfl

theorem permute_zeroOut_eq_padF (net : Network N (h₁ + 1) h₂) (j : Fin (h₁ + 1))
    (h : FirstInDead net j) :
    permuteHidden (scaleFirstOut net j 0) j.cycleRange.symm (Equiv.refl _) =
      padF (removeFirst net j) := by
  apply net_ext
  · funext j' i
    refine Fin.cases ?_ (fun j'' => ?_) j'
    · simp only [permuteHidden, scaleFirstOut, padF, Fin.cycleRange_symm_zero, h.1 i,
        cons0_zero]
    · simp only [permuteHidden, scaleFirstOut, padF, removeFirst, Fin.cycleRange_symm_succ,
        cons0_succ]
  · funext j'
    refine Fin.cases ?_ (fun j'' => ?_) j'
    · simp only [permuteHidden, scaleFirstOut, padF, Fin.cycleRange_symm_zero, h.2,
        cons0_zero]
    · simp only [permuteHidden, scaleFirstOut, padF, removeFirst, Fin.cycleRange_symm_succ,
        cons0_succ]
  · funext k j'
    refine Fin.cases ?_ (fun j'' => ?_) j'
    · simp only [permuteHidden, scaleFirstOut, padF, Fin.cycleRange_symm_zero, Equiv.refl_apply,
        mult_self, zero_mul, cons0_zero]
    · simp only [permuteHidden, scaleFirstOut, padF, removeFirst, Fin.cycleRange_symm_succ,
        Equiv.refl_apply, mult_of_ne (Fin.succAbove_ne j j''), one_mul, cons0_succ]
  · rfl
  · rfl
  · rfl

theorem permute_zeroIn_eq_padS (net : Network N h₁ (h₂ + 1)) (k : Fin (h₂ + 1))
    (h : SecondOutDead net k) :
    permuteHidden (scaleSecondIn net k 0) (Equiv.refl _) k.cycleRange.symm =
      padS (removeSecond net k) := by
  apply net_ext
  · rfl
  · rfl
  · funext k' j
    refine Fin.cases ?_ (fun k'' => ?_) k'
    · simp only [permuteHidden, scaleSecondIn, padS, Fin.cycleRange_symm_zero, mult_self,
        zero_mul, cons0_zero]
    · simp only [permuteHidden, scaleSecondIn, padS, removeSecond, Fin.cycleRange_symm_succ,
        Equiv.refl_apply, mult_of_ne (Fin.succAbove_ne k k''), one_mul, cons0_succ]
  · funext k'
    refine Fin.cases ?_ (fun k'' => ?_) k'
    · simp only [permuteHidden, scaleSecondIn, padS, Fin.cycleRange_symm_zero, mult_self,
        zero_mul, cons0_zero]
    · simp only [permuteHidden, scaleSecondIn, padS, removeSecond, Fin.cycleRange_symm_succ,
        mult_of_ne (Fin.succAbove_ne k k''), one_mul, cons0_succ]
  · funext k'
    refine Fin.cases ?_ (fun k'' => ?_) k'
    · simp only [permuteHidden, scaleSecondIn, padS, Fin.cycleRange_symm_zero,
        show net.w₃ k = 0 from h, cons0_zero]
    · simp only [permuteHidden, scaleSecondIn, padS, removeSecond, Fin.cycleRange_symm_succ,
        cons0_succ]
  · rfl

theorem permute_zeroOut_eq_padS (net : Network N h₁ (h₂ + 1)) (k : Fin (h₂ + 1))
    (h : SecondInDead net k) :
    permuteHidden (scaleSecondOut net k 0) (Equiv.refl _) k.cycleRange.symm =
      padS (removeSecond net k) := by
  apply net_ext
  · rfl
  · rfl
  · funext k' j
    refine Fin.cases ?_ (fun k'' => ?_) k'
    · simp only [permuteHidden, scaleSecondOut, padS, Fin.cycleRange_symm_zero,
        Equiv.refl_apply, h.1 j, cons0_zero]
    · simp only [permuteHidden, scaleSecondOut, padS, removeSecond, Fin.cycleRange_symm_succ,
        Equiv.refl_apply, cons0_succ]
  · funext k'
    refine Fin.cases ?_ (fun k'' => ?_) k'
    · simp only [permuteHidden, scaleSecondOut, padS, Fin.cycleRange_symm_zero, h.2,
        cons0_zero]
    · simp only [permuteHidden, scaleSecondOut, padS, removeSecond, Fin.cycleRange_symm_succ,
        cons0_succ]
  · funext k'
    refine Fin.cases ?_ (fun k'' => ?_) k'
    · simp only [permuteHidden, scaleSecondOut, padS, Fin.cycleRange_symm_zero, mult_self,
        zero_mul, cons0_zero]
    · simp only [permuteHidden, scaleSecondOut, padS, removeSecond, Fin.cycleRange_symm_succ,
        mult_of_ne (Fin.succAbove_ne k k''), one_mul, cons0_succ]
  · rfl

section Fiber

variable [NeZero N]

/-- Delete a removable first-hidden-layer neuron of an exact network. -/
def removeFirstFiber (net : ExactFiber N (h₁ + 1) h₂) (j : Fin (h₁ + 1))
    (h : FirstRemovable net.val j) : ExactFiber N h₁ h₂ :=
  ⟨removeFirst net.val j, fun x => (removeFirst_eval net.val j h x).trans (net.property x)⟩

/-- Delete a removable second-hidden-layer neuron of an exact network. -/
def removeSecondFiber (net : ExactFiber N h₁ (h₂ + 1)) (k : Fin (h₂ + 1))
    (h : SecondRemovable net.val k) : ExactFiber N h₁ h₂ :=
  ⟨removeSecond net.val k, fun x => (removeSecond_eval net.val k h x).trans (net.property x)⟩

theorem component_mk_eq_of_joined {a b : ExactFiber N h₁ h₂} (h : Joined a b) :
    (ConnectedComponents.mk (quotientMk a) : ConnectedComponents (SymmetryQuotient N h₁ h₂)) =
      ConnectedComponents.mk (quotientMk b) :=
  quotient_component_eq_of_joined h

/-- **A removable first-hidden-layer neuron.** In the symmetry quotient the network lies in
the component obtained by padding the network with that neuron deleted. -/
theorem component_eq_padFC_of_firstRemovable (net : ExactFiber N (h₁ + 1) h₂)
    (j : Fin (h₁ + 1)) (h : FirstRemovable net.val j) :
    (ConnectedComponents.mk (quotientMk net) :
        ConnectedComponents (SymmetryQuotient N (h₁ + 1) h₂)) =
      padFC (ConnectedComponents.mk (quotientMk (removeFirstFiber net j h))) := by
  rw [padFC_mk]
  rcases h with ho | hi
  · let γ : ℝ → ExactFiber N (h₁ + 1) h₂ := fun c =>
      ⟨scaleFirstIn net.val j c,
        fun x => (scaleFirstIn_eval net.val j ho c x).trans (net.property x)⟩
    have hγ : Continuous γ := (continuous_scaleFirstIn net.val j).subtype_mk _
    have h1 : γ 1 = net := Subtype.ext (scaleFirstIn_one net.val j)
    have hj : Joined net (γ 0) := by
      have := joined_of_continuous_line hγ
      rwa [h1] at this
    rw [component_mk_eq_of_joined hj,
      quotientMk_eq_of_step (SymmetryStep.hidden (γ 0) j.cycleRange.symm (Equiv.refl _))]
    congr 2
    exact Subtype.ext (permute_zeroIn_eq_padF net.val j ho)
  · let γ : ℝ → ExactFiber N (h₁ + 1) h₂ := fun c =>
      ⟨scaleFirstOut net.val j c,
        fun x => (scaleFirstOut_eval net.val j hi c x).trans (net.property x)⟩
    have hγ : Continuous γ := (continuous_scaleFirstOut net.val j).subtype_mk _
    have h1 : γ 1 = net := Subtype.ext (scaleFirstOut_one net.val j)
    have hj : Joined net (γ 0) := by
      have := joined_of_continuous_line hγ
      rwa [h1] at this
    rw [component_mk_eq_of_joined hj,
      quotientMk_eq_of_step (SymmetryStep.hidden (γ 0) j.cycleRange.symm (Equiv.refl _))]
    congr 2
    exact Subtype.ext (permute_zeroOut_eq_padF net.val j hi)

/-- **A removable second-hidden-layer neuron.** -/
theorem component_eq_padSC_of_secondRemovable (net : ExactFiber N h₁ (h₂ + 1))
    (k : Fin (h₂ + 1)) (h : SecondRemovable net.val k) :
    (ConnectedComponents.mk (quotientMk net) :
        ConnectedComponents (SymmetryQuotient N h₁ (h₂ + 1))) =
      padSC (ConnectedComponents.mk (quotientMk (removeSecondFiber net k h))) := by
  rw [padSC_mk]
  rcases h with ho | hi
  · let γ : ℝ → ExactFiber N h₁ (h₂ + 1) := fun c =>
      ⟨scaleSecondIn net.val k c,
        fun x => (scaleSecondIn_eval net.val k ho c x).trans (net.property x)⟩
    have hγ : Continuous γ := (continuous_scaleSecondIn net.val k).subtype_mk _
    have h1 : γ 1 = net := Subtype.ext (scaleSecondIn_one net.val k)
    have hj : Joined net (γ 0) := by
      have := joined_of_continuous_line hγ
      rwa [h1] at this
    rw [component_mk_eq_of_joined hj,
      quotientMk_eq_of_step (SymmetryStep.hidden (γ 0) (Equiv.refl _) k.cycleRange.symm)]
    congr 2
    exact Subtype.ext (permute_zeroIn_eq_padS net.val k ho)
  · let γ : ℝ → ExactFiber N h₁ (h₂ + 1) := fun c =>
      ⟨scaleSecondOut net.val k c,
        fun x => (scaleSecondOut_eval net.val k hi c x).trans (net.property x)⟩
    have hγ : Continuous γ := (continuous_scaleSecondOut net.val k).subtype_mk _
    have h1 : γ 1 = net := Subtype.ext (scaleSecondOut_one net.val k)
    have hj : Joined net (γ 0) := by
      have := joined_of_continuous_line hγ
      rwa [h1] at this
    rw [component_mk_eq_of_joined hj,
      quotientMk_eq_of_step (SymmetryStep.hidden (γ 0) (Equiv.refl _) k.cycleRange.symm)]
    congr 2
    exact Subtype.ext (permute_zeroOut_eq_padS net.val k hi)

/-! ## First- and second-reducible components -/

/-- The component contains an exact network with a removable first-hidden-layer neuron. -/
def IsFirstReducible (C : ConnectedComponents (SymmetryQuotient N h₁ h₂)) : Prop :=
  ∃ net : ExactFiber N h₁ h₂, (∃ j, FirstRemovable net.val j) ∧
    ConnectedComponents.mk (quotientMk net) = C

/-- The component contains an exact network with a removable second-hidden-layer neuron. -/
def IsSecondReducible (C : ConnectedComponents (SymmetryQuotient N h₁ h₂)) : Prop :=
  ∃ net : ExactFiber N h₁ h₂, (∃ k, SecondRemovable net.val k) ∧
    ConnectedComponents.mk (quotientMk net) = C

theorem isReducibleComponent_iff_first_or_second
    (C : ConnectedComponents (SymmetryQuotient N h₁ h₂)) :
    IsReducibleComponent C ↔ IsFirstReducible C ∨ IsSecondReducible C := by
  constructor
  · rintro ⟨net, hf | hs, rfl⟩
    · exact Or.inl ⟨net, hf, rfl⟩
    · exact Or.inr ⟨net, hs, rfl⟩
  · rintro (⟨net, hf, rfl⟩ | ⟨net, hs, rfl⟩)
    · exact ⟨net, Or.inl hf, rfl⟩
    · exact ⟨net, Or.inr hs, rfl⟩

theorem isFirstReducible_iff_range (C : ConnectedComponents (SymmetryQuotient N (h₁ + 1) h₂)) :
    IsFirstReducible C ↔ C ∈ Set.range (padFC (N := N) (h₁ := h₁) (h₂ := h₂)) := by
  constructor
  · rintro ⟨net, ⟨j, hj⟩, rfl⟩
    exact ⟨_, (component_eq_padFC_of_firstRemovable net j hj).symm⟩
  · rintro ⟨D, rfl⟩
    obtain ⟨a, rfl⟩ := exists_rep D
    exact ⟨padFFiber a, ⟨0, Or.inl (padF_firstOutDead a.val)⟩, (padFC_mk a).symm⟩

theorem isSecondReducible_iff_range (C : ConnectedComponents (SymmetryQuotient N h₁ (h₂ + 1))) :
    IsSecondReducible C ↔ C ∈ Set.range (padSC (N := N) (h₁ := h₁) (h₂ := h₂)) := by
  constructor
  · rintro ⟨net, ⟨k, hk⟩, rfl⟩
    exact ⟨_, (component_eq_padSC_of_secondRemovable net k hk).symm⟩
  · rintro ⟨D, rfl⟩
    obtain ⟨a, rfl⟩ := exists_rep D
    exact ⟨padSFiber a, ⟨0, Or.inl (padS_secondOutDead a.val)⟩, (padSC_mk a).symm⟩

/-- **Structure of the reducible components.** A connected component of the symmetry
quotient at widths `(h₁+1, h₂+1)` contains a network with a removable hidden neuron iff it
is the padding image of a component at widths `(h₁, h₂+1)` or at widths `(h₁+1, h₂)`. -/
theorem isReducibleComponent_iff_range
    (C : ConnectedComponents (SymmetryQuotient N (h₁ + 1) (h₂ + 1))) :
    IsReducibleComponent C ↔
      C ∈ Set.range (padFC (N := N) (h₁ := h₁) (h₂ := h₂ + 1)) ∨
      C ∈ Set.range (padSC (N := N) (h₁ := h₁ + 1) (h₂ := h₂)) := by
  rw [isReducibleComponent_iff_first_or_second, isFirstReducible_iff_range,
    isSecondReducible_iff_range]

/-- **Gluing criterion.** If the `(h₁, h₂+1)` quotient has at most one component and every
component of the `(h₁+1, h₂)` quotient is first-reducible, then the `(h₁+1, h₂+1)` quotient
has at most one reducible component. -/
theorem reducible_eq_of_subsingleton
    (hF : Subsingleton (ConnectedComponents (SymmetryQuotient N h₁ (h₂ + 1))))
    (hS : ∀ E : ConnectedComponents (SymmetryQuotient N (h₁ + 1) h₂), IsFirstReducible E)
    {C C' : ConnectedComponents (SymmetryQuotient N (h₁ + 1) (h₂ + 1))}
    (hC : IsReducibleComponent C) (hC' : IsReducibleComponent C') : C = C' := by
  have key : ∀ C : ConnectedComponents (SymmetryQuotient N (h₁ + 1) (h₂ + 1)),
      IsReducibleComponent C → C ∈ Set.range (padFC (N := N) (h₁ := h₁) (h₂ := h₂ + 1)) := by
    intro C hC
    rcases (isReducibleComponent_iff_range C).1 hC with h | ⟨E, rfl⟩
    · exact h
    · obtain ⟨G, rfl⟩ := (isFirstReducible_iff_range E).1 (hS E)
      exact ⟨padSC G, padFC_padSC G⟩
  obtain ⟨D, rfl⟩ := key C hC
  obtain ⟨D', rfl⟩ := key C' hC'
  rw [Subsingleton.elim D D']

/-- The number of reducible components at `(h₁+1, h₂+1)` is at most the number of components
at `(h₁, h₂+1)` plus the number of components at `(h₁+1, h₂)`. -/
theorem card_reducible_le {a b : ℕ} (ha : HasComponentCount N h₁ (h₂ + 1) a)
    (hb : HasComponentCount N (h₁ + 1) h₂ b) :
    Nat.card {C : ConnectedComponents (SymmetryQuotient N (h₁ + 1) (h₂ + 1)) //
      IsReducibleComponent C} ≤ a + b := by
  obtain ⟨ea⟩ := ha
  obtain ⟨eb⟩ := hb
  haveI : Finite (ConnectedComponents (SymmetryQuotient N h₁ (h₂ + 1))) :=
    Finite.of_equiv _ ea.symm
  haveI : Finite (ConnectedComponents (SymmetryQuotient N (h₁ + 1) h₂)) :=
    Finite.of_equiv _ eb.symm
  have hsurj : ∀ C : {C : ConnectedComponents (SymmetryQuotient N (h₁ + 1) (h₂ + 1)) //
      IsReducibleComponent C},
      ∃ s : ConnectedComponents (SymmetryQuotient N h₁ (h₂ + 1)) ⊕
        ConnectedComponents (SymmetryQuotient N (h₁ + 1) h₂),
        Sum.elim padFC padSC s = C.val := by
    rintro ⟨C, hC⟩
    rcases (isReducibleComponent_iff_range C).1 hC with ⟨D, rfl⟩ | ⟨E, rfl⟩
    · exact ⟨Sum.inl D, rfl⟩
    · exact ⟨Sum.inr E, rfl⟩
  choose f hf using hsurj
  have hinj : Function.Injective f := by
    intro C C' h
    apply Subtype.ext
    rw [← hf C, ← hf C', h]
  have h1 := Finite.card_le_of_injective f hinj
  have ca : Nat.card (Fin a) = a := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  have cb : Nat.card (Fin b) = b := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Nat.card_sum, Nat.card_congr ea, Nat.card_congr eb, ca, cb] at h1
  exact h1

end Fiber

end MaxCaterpillar.Fiber.WipPlanar73.C74
