import research.sN.fiber_padding.Paths
import MaxCaterpillar.Frontier.Constructions

/-! # Padding the first hidden layer as a continuous map of exact fibers

* `padFiber m` : `ExactFiber N h₁ h₂ → ExactFiber N (h₁ + m) h₂`, continuous.
* `padComponent m` : the induced map from connected components of the smaller exact fiber
  to connected components of the symmetry quotient of the larger one.
* `component_eq_pad_removeFirst` : an exact network with a removable first-hidden-layer
  neuron lies in the quotient component of the padding of the network with that neuron
  deleted.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73.C73

open BigOperators MaxCaterpillar.Fiber.Padding

variable {N h₁ h₂ : ℕ}

theorem continuous_padFirst (m : ℕ) :
    Continuous (fun net : Network N h₁ h₂ => net.padFirst m) := by
  apply (continuous_network_iff _).2
  refine ⟨?_, ?_, ?_, continuous_b₂, continuous_w₃, continuous_b₃⟩
  · apply continuous_pi
    intro j
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · simp only [Network.padFirst, Fin.append_left]
      exact (continuous_apply j').comp continuous_W₁
    · simp only [Network.padFirst, Fin.append_right]
      exact continuous_const
  · apply continuous_pi
    intro j
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · simp only [Network.padFirst, Fin.append_left]
      exact (continuous_apply j').comp continuous_b₁
    · simp only [Network.padFirst, Fin.append_right]
      exact continuous_const
  · apply continuous_pi
    intro k
    apply continuous_pi
    intro j
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · simp only [Network.padFirst, Fin.append_left]
      exact (continuous_apply j').comp ((continuous_apply k).comp continuous_W₂)
    · simp only [Network.padFirst, Fin.append_right]
      exact continuous_const

variable [NeZero N]

/-- Append `m` zero first-hidden-layer neurons to an exact network. -/
def padFiber (m : ℕ) (net : ExactFiber N h₁ h₂) : ExactFiber N (h₁ + m) h₂ :=
  ⟨net.val.padFirst m, fun x => (Network.padFirst_eval m net.val x).trans (net.property x)⟩

theorem continuous_padFiber (m : ℕ) : Continuous (@padFiber N h₁ h₂ _ m) :=
  ((continuous_padFirst m).comp continuous_subtype_val).subtype_mk _

theorem joined_padFiber (m : ℕ) {a b : ExactFiber N h₁ h₂} (h : Joined a b) :
    Joined (padFiber m a) (padFiber m b) :=
  ⟨h.somePath.map (continuous_padFiber m)⟩

/-- The component of the symmetry quotient containing a network. -/
def qcomp (net : ExactFiber N h₁ h₂) : ConnectedComponents (SymmetryQuotient N h₁ h₂) :=
  ((quotientMk net : SymmetryQuotient N h₁ h₂) : ConnectedComponents (SymmetryQuotient N h₁ h₂))

theorem qcomp_eq_of_joined {a b : ExactFiber N h₁ h₂} (h : Joined a b) : qcomp a = qcomp b :=
  quotient_component_eq_of_joined h

theorem qcomp_eq_of_step {a b : ExactFiber N h₁ h₂} (h : SymmetryStep a b) :
    qcomp a = qcomp b := by
  unfold qcomp
  rw [quotientMk_eq_of_step h]

theorem qcomp_eq_of_component_eq {a b : ExactFiber N h₁ h₂}
    (h : (a : ConnectedComponents (ExactFiber N h₁ h₂)) = b) : qcomp a = qcomp b := by
  have hc : connectedComponent a = connectedComponent b := ConnectedComponents.coe_eq_coe.mp h
  have hb : b ∈ connectedComponent a := hc ▸ mem_connectedComponent
  have := (quotientMk_continuous (N := N) (h₁ := h₁) (h₂ := h₂)).image_connectedComponent_subset
    a (Set.mem_image_of_mem _ hb)
  exact (ConnectedComponents.coe_eq_coe'.mpr this).symm

/-- The map induced by padding from components of the smaller exact fiber to components
of the symmetry quotient of the larger exact fiber. -/
noncomputable def padComponent (m : ℕ) :
    ConnectedComponents (ExactFiber N h₁ h₂) →
      ConnectedComponents (SymmetryQuotient N (h₁ + m) h₂) :=
  (quotientMk_continuous.comp (continuous_padFiber (N := N) (h₁ := h₁) (h₂ := h₂) m)).connectedComponentsMap

theorem padComponent_coe (m : ℕ) (net : ExactFiber N h₁ h₂) :
    padComponent m (net : ConnectedComponents (ExactFiber N h₁ h₂)) = qcomp (padFiber m net) :=
  rfl

/-! ## A removable first-hidden-layer neuron comes from a padding -/

/-- The hidden permutation sending `j` to the last index and `j.succAbove j'` to
`Fin.castSucc j'`. -/
def toLast (j : Fin (h₁ + 1)) : Equiv.Perm (Fin (h₁ + 1)) :=
  (finSuccEquiv' j).trans finSuccEquivLast.symm

theorem toLast_self (j : Fin (h₁ + 1)) : toLast j j = Fin.last h₁ := by
  simp [toLast]

theorem toLast_succAbove (j : Fin (h₁ + 1)) (j' : Fin h₁) :
    toLast j (j.succAbove j') = Fin.castSucc j' := by
  simp [toLast]

/-- The network with first-hidden-layer neuron `j` made a zero neuron. -/
def zeroFirst (net : Network N h₁ h₂) (j : Fin h₁) : Network N h₁ h₂ where
  W₁ j' i := if j' = j then 0 else net.W₁ j' i
  b₁ j' := if j' = j then 0 else net.b₁ j'
  W₂ k j' := if j' = j then 0 else net.W₂ k j'
  b₂ := net.b₂
  w₃ := net.w₃
  b₃ := net.b₃

theorem eq_self_or_succAbove (j j'' : Fin (h₁ + 1)) :
    j'' = j ∨ ∃ j' : Fin h₁, j'' = j.succAbove j' := by
  by_cases h : j'' = j
  · exact Or.inl h
  · obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq h
    exact Or.inr ⟨z, hz.symm⟩

theorem zeroFirst_eq_permute_pad (net : Network N (h₁ + 1) h₂) (j : Fin (h₁ + 1)) :
    zeroFirst net j = permuteHidden ((removeFirst net j).padFirst 1) (toLast j) 1 := by
  have hlast : Fin.last h₁ = Fin.natAdd h₁ (0 : Fin 1) := by
    apply Fin.ext; simp
  have hcast : ∀ j' : Fin h₁, Fin.castSucc j' = Fin.castAdd 1 j' := fun _ => rfl
  unfold zeroFirst permuteHidden
  congr 1
  · funext j'' i
    rcases eq_self_or_succAbove j j'' with h | ⟨j', h⟩
    · subst h
      rw [if_pos rfl, toLast_self, hlast]
      simp only [Network.padFirst, Fin.append_right]
    · subst h
      rw [if_neg (Fin.succAbove_ne j j'), toLast_succAbove, hcast]
      simp only [Network.padFirst, Fin.append_left, removeFirst]
  · funext j''
    rcases eq_self_or_succAbove j j'' with h | ⟨j', h⟩
    · subst h
      rw [if_pos rfl, toLast_self, hlast]
      simp only [Network.padFirst, Fin.append_right]
    · subst h
      rw [if_neg (Fin.succAbove_ne j j'), toLast_succAbove, hcast]
      simp only [Network.padFirst, Fin.append_left, removeFirst]
  · funext k j''
    rcases eq_self_or_succAbove j j'' with h | ⟨j', h⟩
    · subst h
      rw [if_pos rfl, toLast_self, hlast]
      simp only [Network.padFirst, Fin.append_right, Equiv.Perm.coe_one, id_eq]
    · subst h
      rw [if_neg (Fin.succAbove_ne j j'), toLast_succAbove, hcast]
      simp only [Network.padFirst, Fin.append_left, removeFirst, Equiv.Perm.coe_one, id_eq]

theorem scaleFirstIn_zero_eq (net : Network N h₁ h₂) (j : Fin h₁) (h : FirstOutDead net j) :
    scaleFirstIn net j 0 = zeroFirst net j := by
  unfold scaleFirstIn zeroFirst
  congr 1
  · funext j' i
    by_cases hj : j' = j
    · subst hj; simp [mult]
    · simp [mult, hj]
  · funext j'
    by_cases hj : j' = j
    · subst hj; simp [mult]
    · simp [mult, hj]
  · funext k j'
    by_cases hj : j' = j
    · subst hj; simp [h k]
    · simp [hj]

theorem scaleFirstOut_zero_eq (net : Network N h₁ h₂) (j : Fin h₁) (h : FirstInDead net j) :
    scaleFirstOut net j 0 = zeroFirst net j := by
  unfold scaleFirstOut zeroFirst
  congr 1
  · funext j' i
    by_cases hj : j' = j
    · subst hj; simp [h.1 i]
    · simp [hj]
  · funext j'
    by_cases hj : j' = j
    · subst hj; simp [h.2]
    · simp [hj]
  · funext k j'
    by_cases hj : j' = j
    · subst hj; simp [mult]
    · simp [mult, hj]

/-- An exact network with a removable first-hidden-layer neuron is joined, inside the
exact fiber, to the network in which that neuron is a zero neuron. -/
theorem joined_zeroFirst (net : ExactFiber N h₁ h₂) (j : Fin h₁)
    (h : FirstRemovable net.val j) :
    ∃ hz : ∀ x, (zeroFirst net.val j).eval x = Maximum N x,
      Joined net (⟨zeroFirst net.val j, hz⟩ : ExactFiber N h₁ h₂) := by
  rcases h with h | h
  · let γ : ℝ → ExactFiber N h₁ h₂ := fun c =>
      ⟨scaleFirstIn net.val j c, fun x => (scaleFirstIn_eval net.val j h c x).trans (net.property x)⟩
    have hγ : Continuous γ := (continuous_scaleFirstIn net.val j).subtype_mk _
    have h1 : γ 1 = net := Subtype.ext (scaleFirstIn_one net.val j)
    have h0 : (γ 0).val = zeroFirst net.val j := scaleFirstIn_zero_eq net.val j h
    refine ⟨fun x => h0 ▸ (γ 0).property x, ?_⟩
    have hj := joined_of_continuous_line hγ
    rw [h1] at hj
    have e : γ 0 = ⟨zeroFirst net.val j, fun x => h0 ▸ (γ 0).property x⟩ := Subtype.ext h0
    rwa [e] at hj
  · let γ : ℝ → ExactFiber N h₁ h₂ := fun c =>
      ⟨scaleFirstOut net.val j c, fun x => (scaleFirstOut_eval net.val j h c x).trans (net.property x)⟩
    have hγ : Continuous γ := (continuous_scaleFirstOut net.val j).subtype_mk _
    have h1 : γ 1 = net := Subtype.ext (scaleFirstOut_one net.val j)
    have h0 : (γ 0).val = zeroFirst net.val j := scaleFirstOut_zero_eq net.val j h
    refine ⟨fun x => h0 ▸ (γ 0).property x, ?_⟩
    have hj := joined_of_continuous_line hγ
    rw [h1] at hj
    have e : γ 0 = ⟨zeroFirst net.val j, fun x => h0 ▸ (γ 0).property x⟩ := Subtype.ext h0
    rwa [e] at hj

/-- **Removable first-hidden-layer neurons come from paddings.** If first-hidden-layer
neuron `j` of an exact network is removable, the network lies in the same connected
component of the symmetry quotient as the padding of the network with `j` deleted. -/
theorem qcomp_eq_pad_removeFirst (net : ExactFiber N (h₁ + 1) h₂) (j : Fin (h₁ + 1))
    (h : FirstRemovable net.val j) :
    qcomp net = qcomp (padFiber 1 (⟨removeFirst net.val j, fun x =>
      (removeFirst_eval net.val j h x).trans (net.property x)⟩ : ExactFiber N h₁ h₂)) := by
  obtain ⟨hz, hjoin⟩ := joined_zeroFirst net j h
  rw [qcomp_eq_of_joined hjoin]
  set small : ExactFiber N h₁ h₂ := ⟨removeFirst net.val j, fun x =>
      (removeFirst_eval net.val j h x).trans (net.property x)⟩
  have e : (⟨zeroFirst net.val j, hz⟩ : ExactFiber N (h₁ + 1) h₂) =
      permuteHiddenFiber (toLast j) 1 (padFiber 1 small) :=
    Subtype.ext (zeroFirst_eq_permute_pad net.val j)
  rw [e]
  exact (qcomp_eq_of_step (SymmetryStep.hidden (padFiber 1 small) (toLast j) 1)).symm

end MaxCaterpillar.Fiber.WipPlanar73.C73
