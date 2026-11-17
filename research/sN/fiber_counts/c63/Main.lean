import MaxCaterpillar.Fiber.Components
import research.sN.fiber_counts.c63.Moves
import research.sN.fiber_counts.c63.Label

/-! # The exact Max4 fiber at the minimal widths (6,3) has exactly two components

`max4_6_3_has_two_components : HasComponentCount 4 6 3 2`.

The two components of the genuine symmetry quotient (positive hidden rescalings, hidden
permutations, input permutations; arbitrary biases) are the component of the signed
network `signedRep` and the component of the split network `splitRep`. They are separated
by the continuous symmetric invariant `Phi` (`Phi = cS` on the first, `Phi ≥ cS + 2` on the
second). No normal-form hypothesis is an input of the headline theorems.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.C63

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Count65.Paired

lemma cdet_id : cdet (diag 1 1) ≠ 0 := by
  rw [cdet_diag]
  norm_num

/-- The signed representative: first layer `x0-x1, x2-x3, ±x1, ±x3`, second layer
`max(x2,x3)`, `-max(x2,x3)`, `max(x0,x1)-max(x2,x3)`, output weights `(1,-1,1)`. -/
noncomputable def signedRep : Fib :=
  ⟨can true (diag 1 1), canon_exact true (dual_of_det cdet_id)⟩

/-- The split representative: second layer `relu(x2-x3)+relu(x3)`, `relu(-x3)`,
`max(x0,x1)-max(x2,x3)`, output weights `(1,-1,1)`. -/
noncomputable def splitRep : Fib :=
  ⟨can false (diag 1 1), canon_exact false (dual_of_det cdet_id)⟩

lemma Conn.trans' {x y z : Fib} (h : Conn x y) (h' : Conn y z) : Conn x z := Eq.trans h h'

lemma Conn.symm' {x y : Fib} (h : Conn x y) : Conn y x := Eq.symm h

/-- **Every exact (6,3) network lies in the component of one of the two representatives.** -/
theorem conn_cases (x : Fib) : Conn x signedRep ∨ Conn x splitRep := by
  have c1 : Conn x (zeroBiasFiber x) :=
    Conn.of_joined ⟨(biasPath x).map quotientMk_continuous⟩
  obtain ⟨U, hdet, y, hs, hB⟩ := normalize (zeroBiasFiber x) x.val.zeroBias_hasZeroBiases
  have c2 : Conn (zeroBiasFiber x) y := Conn.of_sym hs
  rcases hB.connN_canon y.property (dual_of_det hdet) with h | h
  · left
    obtain ⟨_, _, hc⟩ := h.trans (can_connN true U hdet)
    exact c1.trans' (c2.trans' hc)
  · right
    obtain ⟨_, _, hc⟩ := h.trans (can_connN false U hdet)
    exact c1.trans' (c2.trans' hc)

/-! ## The label -/

/-- The component label: `true` on the signed component. -/
noncomputable def lab : Q63 → Bool :=
  Quotient.lift (fun x : Fib => decide (Phi x.val < cS + 1)) (fun a b h => by
    have h' : Sym a b := h
    show decide (Phi a.val < cS + 1) = decide (Phi b.val < cS + 1)
    rw [Phi_sym h'])

lemma lab_mk (x : Fib) : lab (quotientMk x) = decide (Phi x.val < cS + 1) := rfl

theorem continuous_lab : Continuous lab := by
  apply continuous_of_open_label_fibers
  intro l
  rw [← (quotientMk_quotientMap (N := 4) (h₁ := 6) (h₂ := 3)).isOpen_preimage]
  have hΦ : Continuous (fun x : Fib => Phi x.val) := continuous_Phi.comp continuous_subtype_val
  cases l
  · have e : ((quotientMk : Fib → Q63) ⁻¹' (lab ⁻¹' {false})) = {x : Fib | cS + 1 < Phi x.val} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, lab_mk, decide_eq_false_iff_not,
        Set.mem_setOf_eq, not_lt]
      constructor
      · intro h
        rcases Phi_dichotomy x with h' | h' <;> linarith
      · intro h
        linarith
    rw [e]
    exact isOpen_lt continuous_const hΦ
  · have e : ((quotientMk : Fib → Q63) ⁻¹' (lab ⁻¹' {true})) = {x : Fib | Phi x.val < cS + 1} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, lab_mk, decide_eq_true_eq,
        Set.mem_setOf_eq]
    rw [e]
    exact isOpen_lt hΦ continuous_const

instance boolTotallyDisconnected : TotallyDisconnectedSpace Bool := by
  letI : TotallySeparatedSpace Bool := TotallySeparatedSpace.of_discrete Bool
  exact TotallySeparatedSpace.totallyDisconnectedSpace Bool

lemma lab_of_conn {x y : Fib} (h : Conn x y) : lab (quotientMk x) = lab (quotientMk y) :=
  continuous_lab.image_eq_of_connectedComponent_eq _ _ (ConnectedComponents.coe_eq_coe.mp h)

theorem Phi_signedRep : Phi signedRep.val = cS :=
  (canonS_form (dual_of_det cdet_id)).Phi_eq

theorem Phi_splitRep : cS + 2 ≤ Phi splitRep.val :=
  (canonP_form (dual_of_det cdet_id)).Phi_ge

theorem lab_signedRep : lab (quotientMk signedRep) = true := by
  rw [lab_mk, decide_eq_true_eq, Phi_signedRep]
  linarith

theorem lab_splitRep : lab (quotientMk splitRep) = false := by
  rw [lab_mk, decide_eq_false_iff_not]
  have h := Phi_splitRep
  intro h'
  linarith

/-- The two representatives lie in different components. -/
theorem not_conn_reps : ¬ Conn signedRep splitRep := by
  intro h
  have e := lab_of_conn h
  rw [lab_signedRep, lab_splitRep] at e
  exact Bool.noConfusion e

/-- The component of an exact network is read off from the invariant. -/
theorem conn_signedRep_iff (x : Fib) : Conn x signedRep ↔ Phi x.val = cS := by
  constructor
  · intro h
    have e := lab_of_conn h
    rw [lab_signedRep, lab_mk, decide_eq_true_eq] at e
    rcases Phi_dichotomy x with h' | h'
    · exact h'
    · linarith
  · intro h
    rcases conn_cases x with h' | h'
    · exact h'
    · have e := lab_of_conn h'
      rw [lab_splitRep, lab_mk, decide_eq_false_iff_not, h] at e
      exact absurd (by linarith) e

theorem conn_splitRep_iff (x : Fib) : Conn x splitRep ↔ cS + 2 ≤ Phi x.val := by
  constructor
  · intro h
    have e := lab_of_conn h
    rw [lab_splitRep, lab_mk, decide_eq_false_iff_not] at e
    rcases Phi_dichotomy x with h' | h'
    · rw [h'] at e
      exact absurd (by linarith) e
    · exact h'
  · intro h
    rcases conn_cases x with h' | h'
    · have e := (conn_signedRep_iff x).mp h'
      linarith
    · exact h'

/-- The classification of connected components of the symmetry quotient. -/
noncomputable def componentsEquivBool : ConnectedComponents Q63 ≃ Bool := by
  refine Equiv.ofBijective continuous_lab.connectedComponentsLift ⟨?_, ?_⟩
  · intro c c' hcc
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨q', rfl⟩ := ConnectedComponents.surjective_coe c'
    obtain ⟨x, rfl⟩ := quotientMk_surjective q
    obtain ⟨x', rfl⟩ := quotientMk_surjective q'
    rw [Continuous.connectedComponentsLift_apply_coe,
      Continuous.connectedComponentsLift_apply_coe] at hcc
    rcases conn_cases x with h | h <;> rcases conn_cases x' with h' | h'
    · exact h.trans' h'.symm'
    · rw [lab_of_conn h, lab_of_conn h', lab_signedRep, lab_splitRep] at hcc
      exact Bool.noConfusion hcc
    · rw [lab_of_conn h, lab_of_conn h', lab_signedRep, lab_splitRep] at hcc
      exact Bool.noConfusion hcc
    · exact h.trans' h'.symm'
  · intro b
    cases b
    · exact ⟨((quotientMk splitRep : Q63) : ConnectedComponents Q63), by
        rw [Continuous.connectedComponentsLift_apply_coe]; exact lab_splitRep⟩
    · exact ⟨((quotientMk signedRep : Q63) : ConnectedComponents Q63), by
        rw [Continuous.connectedComponentsLift_apply_coe]; exact lab_signedRep⟩

end MaxCaterpillar.Fiber.C63

namespace MaxCaterpillar.Fiber

/-- **The exact Max4 fiber of ordinary networks of widths (6,3), with arbitrary real
weights and biases, modulo positive hidden-neuron rescalings and hidden/input
permutations, has exactly two connected components.** -/
theorem max4_6_3_has_two_components : HasComponentCount 4 6 3 2 :=
  ⟨C63.componentsEquivBool.trans finTwoEquiv.symm⟩

theorem max4_6_3_component_count_eq_two :
    Nat.card (ConnectedComponents (SymmetryQuotient 4 6 3)) = 2 := by
  rw [Nat.card_congr (C63.componentsEquivBool.trans finTwoEquiv.symm)]
  simp

/-- Explicit form: every exact network is in the component of the signed or of the split
representative, and these two components are different. -/
theorem max4_6_3_components_explicit :
    (∀ net : ExactFiber 4 6 3,
      ((quotientMk net : SymmetryQuotient 4 6 3) : ConnectedComponents (SymmetryQuotient 4 6 3)) =
          (quotientMk C63.signedRep : SymmetryQuotient 4 6 3) ∨
      ((quotientMk net : SymmetryQuotient 4 6 3) : ConnectedComponents (SymmetryQuotient 4 6 3)) =
          (quotientMk C63.splitRep : SymmetryQuotient 4 6 3)) ∧
    ((quotientMk C63.signedRep : SymmetryQuotient 4 6 3) :
        ConnectedComponents (SymmetryQuotient 4 6 3)) ≠
      (quotientMk C63.splitRep : SymmetryQuotient 4 6 3) :=
  ⟨C63.conn_cases, C63.not_conn_reps⟩

example : HasComponentCount 4 6 3 2 := max4_6_3_has_two_components
example : Nonempty (ConnectedComponents (SymmetryQuotient 4 6 3) ≃ Fin 2) :=
  max4_6_3_has_two_components
example : Nat.card (ConnectedComponents (SymmetryQuotient 4 6 3)) = 2 :=
  max4_6_3_component_count_eq_two

#print axioms max4_6_3_has_two_components
#print axioms max4_6_3_component_count_eq_two
#print axioms max4_6_3_components_explicit
#print axioms C63.conn_cases
#print axioms C63.continuous_lab
#print axioms C63.conn_signedRep_iff
#print axioms C63.conn_splitRep_iff
#print axioms C63.not_conn_reps

end MaxCaterpillar.Fiber
