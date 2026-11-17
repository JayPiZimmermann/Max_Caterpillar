import research.sN.fiber_padding.Paths
import Mathlib.GroupTheory.Perm.Fin

/-! # Padding maps between exact fibers, symmetry quotients and their components

`padF` inserts a zero first-hidden-layer neuron at index `0`; `padS` inserts a zero
second-hidden-layer neuron at index `0`. Both preserve the realized function, are
continuous, and send symmetric networks to symmetric networks. Hence they induce
continuous maps of the genuine symmetry quotients and maps of connected components

  `padFC : π₀ (SymmetryQuotient N h₁ h₂) → π₀ (SymmetryQuotient N (h₁+1) h₂)`
  `padSC : π₀ (SymmetryQuotient N h₁ h₂) → π₀ (SymmetryQuotient N h₁ (h₂+1))`.

Everything in this file is generic in `N`, `h₁`, `h₂`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73.C74

open BigOperators MaxCaterpillar.Fiber.Padding

variable {N h₁ h₂ : ℕ}

/-- Prepend the value `0`. -/
def cons0 {n : ℕ} (f : Fin n → ℝ) : Fin (n + 1) → ℝ := fun j => @Fin.cases n (fun _ => ℝ) 0 f j

/-- Prepend the value `1`. -/
def cons1 {n : ℕ} (f : Fin n → ℝ) : Fin (n + 1) → ℝ := fun j => @Fin.cases n (fun _ => ℝ) 1 f j

@[simp] theorem cons0_zero {n : ℕ} (f : Fin n → ℝ) : cons0 f 0 = 0 := rfl
@[simp] theorem cons0_succ {n : ℕ} (f : Fin n → ℝ) (j : Fin n) : cons0 f j.succ = f j := by
  simp [cons0]
@[simp] theorem cons1_zero {n : ℕ} (f : Fin n → ℝ) : cons1 f 0 = 1 := rfl
@[simp] theorem cons1_succ {n : ℕ} (f : Fin n → ℝ) (j : Fin n) : cons1 f j.succ = f j := by
  simp [cons1]

theorem cons1_pos {n : ℕ} (f : Fin n → ℝ) (hf : ∀ j, 0 < f j) : ∀ j, 0 < cons1 f j := by
  intro j
  refine Fin.cases ?_ (fun j' => ?_) j
  · rw [cons1_zero]; exact one_pos
  · rw [cons1_succ]; exact hf j'

theorem net_ext {a b : Network N h₁ h₂} (h1 : a.W₁ = b.W₁) (h2 : a.b₁ = b.b₁)
    (h3 : a.W₂ = b.W₂) (h4 : a.b₂ = b.b₂) (h5 : a.w₃ = b.w₃) (h6 : a.b₃ = b.b₃) : a = b := by
  cases a; cases b
  simp only [Network.mk.injEq]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## The two padding maps on networks -/

/-- Insert a first-hidden-layer neuron with zero incoming weights, zero bias and zero
outgoing weights at index `0`. -/
def padF (net : Network N h₁ h₂) : Network N (h₁ + 1) h₂ where
  W₁ j i := cons0 (fun j' => net.W₁ j' i) j
  b₁ := cons0 net.b₁
  W₂ k := cons0 (net.W₂ k)
  b₂ := net.b₂
  w₃ := net.w₃
  b₃ := net.b₃

/-- Insert a second-hidden-layer neuron with zero incoming weights, zero bias and zero
outgoing weight at index `0`. -/
def padS (net : Network N h₁ h₂) : Network N h₁ (h₂ + 1) where
  W₁ := net.W₁
  b₁ := net.b₁
  W₂ k j := cons0 (fun k' => net.W₂ k' j) k
  b₂ := cons0 net.b₂
  w₃ := cons0 net.w₃
  b₃ := net.b₃

theorem padF_eval (net : Network N h₁ h₂) (x : Point N) : (padF net).eval x = net.eval x := by
  unfold Network.eval padF
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_succ]
  simp only [cons0_zero, cons0_succ, zero_mul, zero_add]

theorem padS_eval (net : Network N h₁ h₂) (x : Point N) : (padS net).eval x = net.eval x := by
  unfold Network.eval padS
  dsimp only
  congr 1
  rw [Fin.sum_univ_succ]
  simp only [cons0_zero, cons0_succ, zero_mul, zero_add]

theorem padF_padS (net : Network N h₁ h₂) : padF (padS net) = padS (padF net) := by
  apply net_ext
  · rfl
  · rfl
  · funext k j
    refine Fin.cases ?_ (fun k' => ?_) k <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
      simp only [padF, padS, cons0_zero, cons0_succ]
  · rfl
  · rfl
  · rfl

theorem padF_firstOutDead (net : Network N h₁ h₂) : FirstOutDead (padF net) 0 := fun _ => rfl

theorem padF_firstInDead (net : Network N h₁ h₂) : FirstInDead (padF net) 0 :=
  ⟨fun _ => rfl, rfl⟩

theorem padS_secondOutDead (net : Network N h₁ h₂) : SecondOutDead (padS net) 0 := rfl

theorem padS_secondInDead (net : Network N h₁ h₂) : SecondInDead (padS net) 0 :=
  ⟨fun _ => rfl, rfl⟩

/-! ## Continuity -/

theorem continuous_cons0 {X : Type*} [TopologicalSpace X] {n : ℕ} {f : X → Fin n → ℝ}
    (hf : Continuous f) (j : Fin (n + 1)) : Continuous fun x => cons0 (f x) j := by
  refine Fin.cases ?_ (fun j' => ?_) j
  · simp only [cons0_zero]; exact continuous_const
  · simp only [cons0_succ]; exact (continuous_apply j').comp hf

theorem continuous_padF : Continuous (padF : Network N h₁ h₂ → Network N (h₁ + 1) h₂) := by
  apply (continuous_network_iff _).2
  refine ⟨?_, ?_, ?_, continuous_b₂, continuous_w₃, continuous_b₃⟩
  · apply continuous_pi
    intro j
    apply continuous_pi
    intro i
    exact continuous_cons0 (f := fun net : Network N h₁ h₂ => fun j' => net.W₁ j' i)
      (continuous_pi fun j' => (continuous_apply i).comp ((continuous_apply j').comp continuous_W₁)) j
  · apply continuous_pi
    intro j
    exact continuous_cons0 continuous_b₁ j
  · apply continuous_pi
    intro k
    apply continuous_pi
    intro j
    exact continuous_cons0 (f := fun net : Network N h₁ h₂ => net.W₂ k)
      ((continuous_apply k).comp continuous_W₂) j

theorem continuous_padS : Continuous (padS : Network N h₁ h₂ → Network N h₁ (h₂ + 1)) := by
  apply (continuous_network_iff _).2
  refine ⟨continuous_W₁, continuous_b₁, ?_, ?_, ?_, continuous_b₃⟩
  · apply continuous_pi
    intro k
    apply continuous_pi
    intro j
    exact continuous_cons0 (f := fun net : Network N h₁ h₂ => fun k' => net.W₂ k' j)
      (continuous_pi fun k' => (continuous_apply j).comp ((continuous_apply k').comp continuous_W₂)) k
  · apply continuous_pi
    intro k
    exact continuous_cons0 continuous_b₂ k
  · apply continuous_pi
    intro k
    exact continuous_cons0 continuous_w₃ k

/-! ## Compatibility with the four symmetry generators -/

/-- The permutation of `Fin (n+1)` fixing `0` and acting as `p` on successors. -/
def liftPerm {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, p)

@[simp] theorem liftPerm_zero {n : ℕ} (p : Equiv.Perm (Fin n)) : liftPerm p 0 = 0 := by
  simp [liftPerm]

@[simp] theorem liftPerm_succ {n : ℕ} (p : Equiv.Perm (Fin n)) (j : Fin n) :
    liftPerm p j.succ = (p j).succ := by
  simp [liftPerm]

macro "pad_simp" : tactic => `(tactic|
  simp only [padF, padS, scaleFirst, scaleSecond, permuteHidden, permuteInputs, cons0_zero,
    cons0_succ, cons1_zero, cons1_succ, liftPerm_zero, liftPerm_succ, mul_zero, zero_div])

theorem padF_scaleFirst (net : Network N h₁ h₂) (s : Fin h₁ → ℝ) :
    padF (scaleFirst net s) = scaleFirst (padF net) (cons1 s) := by
  apply net_ext
  · funext j i
    refine Fin.cases ?_ (fun j' => ?_) j <;> pad_simp
  · funext j
    refine Fin.cases ?_ (fun j' => ?_) j <;> pad_simp
  · funext k j
    refine Fin.cases ?_ (fun j' => ?_) j <;> pad_simp
  · rfl
  · rfl
  · rfl

theorem padF_scaleSecond (net : Network N h₁ h₂) (s : Fin h₂ → ℝ) :
    padF (scaleSecond net s) = scaleSecond (padF net) s := by
  apply net_ext
  · rfl
  · rfl
  · funext k j
    refine Fin.cases ?_ (fun j' => ?_) j <;> pad_simp
  · rfl
  · rfl
  · rfl

theorem padF_permuteHidden (net : Network N h₁ h₂) (p : Equiv.Perm (Fin h₁))
    (q : Equiv.Perm (Fin h₂)) :
    padF (permuteHidden net p q) = permuteHidden (padF net) (liftPerm p) q := by
  apply net_ext
  · funext j i
    refine Fin.cases ?_ (fun j' => ?_) j <;> pad_simp
  · funext j
    refine Fin.cases ?_ (fun j' => ?_) j <;> pad_simp
  · funext k j
    refine Fin.cases ?_ (fun j' => ?_) j <;> pad_simp
  · rfl
  · rfl
  · rfl

theorem padF_permuteInputs (net : Network N h₁ h₂) (p : Equiv.Perm (Fin N)) :
    padF (permuteInputs net p) = permuteInputs (padF net) p := by
  apply net_ext
  · funext j i
    refine Fin.cases ?_ (fun j' => ?_) j <;> pad_simp
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem padS_scaleFirst (net : Network N h₁ h₂) (s : Fin h₁ → ℝ) :
    padS (scaleFirst net s) = scaleFirst (padS net) s := by
  apply net_ext
  · rfl
  · rfl
  · funext k j
    refine Fin.cases ?_ (fun k' => ?_) k <;> pad_simp
  · rfl
  · rfl
  · rfl

theorem padS_scaleSecond (net : Network N h₁ h₂) (s : Fin h₂ → ℝ) :
    padS (scaleSecond net s) = scaleSecond (padS net) (cons1 s) := by
  apply net_ext
  · rfl
  · rfl
  · funext k j
    refine Fin.cases ?_ (fun k' => ?_) k <;> pad_simp
  · funext k
    refine Fin.cases ?_ (fun k' => ?_) k <;> pad_simp
  · funext k
    refine Fin.cases ?_ (fun k' => ?_) k <;> pad_simp
  · rfl

theorem padS_permuteHidden (net : Network N h₁ h₂) (p : Equiv.Perm (Fin h₁))
    (q : Equiv.Perm (Fin h₂)) :
    padS (permuteHidden net p q) = permuteHidden (padS net) p (liftPerm q) := by
  apply net_ext
  · rfl
  · rfl
  · funext k j
    refine Fin.cases ?_ (fun k' => ?_) k <;> pad_simp
  · funext k
    refine Fin.cases ?_ (fun k' => ?_) k <;> pad_simp
  · funext k
    refine Fin.cases ?_ (fun k' => ?_) k <;> pad_simp
  · rfl

theorem padS_permuteInputs (net : Network N h₁ h₂) (p : Equiv.Perm (Fin N)) :
    padS (permuteInputs net p) = permuteInputs (padS net) p := rfl

/-! ## The induced maps on exact fibers -/

section Fiber

variable [NeZero N]

/-- `padF` on the exact fiber. -/
def padFFiber (net : ExactFiber N h₁ h₂) : ExactFiber N (h₁ + 1) h₂ :=
  ⟨padF net.val, fun x => (padF_eval net.val x).trans (net.property x)⟩

/-- `padS` on the exact fiber. -/
def padSFiber (net : ExactFiber N h₁ h₂) : ExactFiber N h₁ (h₂ + 1) :=
  ⟨padS net.val, fun x => (padS_eval net.val x).trans (net.property x)⟩

theorem continuous_padFFiber :
    Continuous (padFFiber : ExactFiber N h₁ h₂ → ExactFiber N (h₁ + 1) h₂) :=
  (continuous_padF.comp continuous_subtype_val).subtype_mk _

theorem continuous_padSFiber :
    Continuous (padSFiber : ExactFiber N h₁ h₂ → ExactFiber N h₁ (h₂ + 1)) :=
  (continuous_padS.comp continuous_subtype_val).subtype_mk _

theorem padFFiber_padSFiber (net : ExactFiber N h₁ h₂) :
    padFFiber (padSFiber net) = padSFiber (padFFiber net) :=
  Subtype.ext (padF_padS net.val)

theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {r' : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → EqvGen r' (f a) (f b)) {a b : α} (hab : EqvGen r a b) :
    EqvGen r' (f a) (f b) := by
  induction hab with
  | rel a b hr => exact h a b hr
  | refl a => exact EqvGen.refl _
  | symm a b _ ih => exact EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

theorem padFFiber_step {a b : ExactFiber N h₁ h₂} (h : SymmetryStep a b) :
    EqvGen SymmetryStep (padFFiber a) (padFFiber b) := by
  cases h with
  | first s hs =>
    have e : padFFiber (scaleFirstFiber s hs a) =
        scaleFirstFiber (cons1 s) (cons1_pos s hs) (padFFiber a) :=
      Subtype.ext (padF_scaleFirst a.val s)
    rw [e]
    exact EqvGen.rel _ _ (SymmetryStep.first _ _ _)
  | second s hs =>
    have e : padFFiber (scaleSecondFiber s hs a) = scaleSecondFiber s hs (padFFiber a) :=
      Subtype.ext (padF_scaleSecond a.val s)
    rw [e]
    exact EqvGen.rel _ _ (SymmetryStep.second _ _ _)
  | hidden p q =>
    have e : padFFiber (permuteHiddenFiber p q a) =
        permuteHiddenFiber (liftPerm p) q (padFFiber a) :=
      Subtype.ext (padF_permuteHidden a.val p q)
    rw [e]
    exact EqvGen.rel _ _ (SymmetryStep.hidden _ _ _)
  | input p =>
    have e : padFFiber (permuteInputsFiber p a) = permuteInputsFiber p (padFFiber a) :=
      Subtype.ext (padF_permuteInputs a.val p)
    rw [e]
    exact EqvGen.rel _ _ (SymmetryStep.input _ _)

theorem padSFiber_step {a b : ExactFiber N h₁ h₂} (h : SymmetryStep a b) :
    EqvGen SymmetryStep (padSFiber a) (padSFiber b) := by
  cases h with
  | first s hs =>
    have e : padSFiber (scaleFirstFiber s hs a) = scaleFirstFiber s hs (padSFiber a) :=
      Subtype.ext (padS_scaleFirst a.val s)
    rw [e]
    exact EqvGen.rel _ _ (SymmetryStep.first _ _ _)
  | second s hs =>
    have e : padSFiber (scaleSecondFiber s hs a) =
        scaleSecondFiber (cons1 s) (cons1_pos s hs) (padSFiber a) :=
      Subtype.ext (padS_scaleSecond a.val s)
    rw [e]
    exact EqvGen.rel _ _ (SymmetryStep.second _ _ _)
  | hidden p q =>
    have e : padSFiber (permuteHiddenFiber p q a) =
        permuteHiddenFiber p (liftPerm q) (padSFiber a) :=
      Subtype.ext (padS_permuteHidden a.val p q)
    rw [e]
    exact EqvGen.rel _ _ (SymmetryStep.hidden _ _ _)
  | input p =>
    have e : padSFiber (permuteInputsFiber p a) = permuteInputsFiber p (padSFiber a) :=
      Subtype.ext (padS_permuteInputs a.val p)
    rw [e]
    exact EqvGen.rel _ _ (SymmetryStep.input _ _)

/-! ## The induced maps on symmetry quotients and on connected components -/

/-- `padF` on the genuine symmetry quotient. -/
def padFQ : SymmetryQuotient N h₁ h₂ → SymmetryQuotient N (h₁ + 1) h₂ :=
  Quotient.lift (s := symmetrySetoid N h₁ h₂) (fun a => quotientMk (padFFiber a))
    (fun _ _ h => (quotientMk_eq_iff _ _).2 (eqvGen_map padFFiber (fun _ _ => padFFiber_step) h))

/-- `padS` on the genuine symmetry quotient. -/
def padSQ : SymmetryQuotient N h₁ h₂ → SymmetryQuotient N h₁ (h₂ + 1) :=
  Quotient.lift (s := symmetrySetoid N h₁ h₂) (fun a => quotientMk (padSFiber a))
    (fun _ _ h => (quotientMk_eq_iff _ _).2 (eqvGen_map padSFiber (fun _ _ => padSFiber_step) h))

@[simp] theorem padFQ_mk (a : ExactFiber N h₁ h₂) :
    padFQ (quotientMk a) = quotientMk (padFFiber a) := rfl

@[simp] theorem padSQ_mk (a : ExactFiber N h₁ h₂) :
    padSQ (quotientMk a) = quotientMk (padSFiber a) := rfl

theorem continuous_padFQ :
    Continuous (padFQ : SymmetryQuotient N h₁ h₂ → SymmetryQuotient N (h₁ + 1) h₂) :=
  quotientMk_quotientMap.continuous_iff.2 (quotientMk_continuous.comp continuous_padFFiber)

theorem continuous_padSQ :
    Continuous (padSQ : SymmetryQuotient N h₁ h₂ → SymmetryQuotient N h₁ (h₂ + 1)) :=
  quotientMk_quotientMap.continuous_iff.2 (quotientMk_continuous.comp continuous_padSFiber)

/-- `padF` on connected components of the symmetry quotient. -/
noncomputable def padFC :
    ConnectedComponents (SymmetryQuotient N h₁ h₂) →
      ConnectedComponents (SymmetryQuotient N (h₁ + 1) h₂) :=
  continuous_padFQ.connectedComponentsMap

/-- `padS` on connected components of the symmetry quotient. -/
noncomputable def padSC :
    ConnectedComponents (SymmetryQuotient N h₁ h₂) →
      ConnectedComponents (SymmetryQuotient N h₁ (h₂ + 1)) :=
  continuous_padSQ.connectedComponentsMap

theorem padFC_mk (a : ExactFiber N h₁ h₂) :
    padFC (ConnectedComponents.mk (quotientMk a)) =
      ConnectedComponents.mk (quotientMk (padFFiber a)) :=
  rfl

theorem padSC_mk (a : ExactFiber N h₁ h₂) :
    padSC (ConnectedComponents.mk (quotientMk a)) =
      ConnectedComponents.mk (quotientMk (padSFiber a)) :=
  rfl

/-- Every connected component of a symmetry quotient is the component of an exact network. -/
theorem exists_rep (C : ConnectedComponents (SymmetryQuotient N h₁ h₂)) :
    ∃ a : ExactFiber N h₁ h₂, ConnectedComponents.mk (quotientMk a) = C := by
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe C
  obtain ⟨a, rfl⟩ := quotientMk_surjective q
  exact ⟨a, rfl⟩

/-- The two padding maps on components commute. -/
theorem padFC_padSC (C : ConnectedComponents (SymmetryQuotient N h₁ h₂)) :
    padFC (padSC C) = padSC (padFC C) := by
  obtain ⟨a, rfl⟩ := exists_rep C
  rw [padSC_mk, padFC_mk, padFC_mk, padSC_mk, padFFiber_padSFiber]

end Fiber

end MaxCaterpillar.Fiber.WipPlanar73.C74
