import MaxCaterpillar.Frontier.Basic

/-!
# First hidden width nine for `max₅`: shared definitions and the three component statements

This file fixes the interface between the three independent parts of the proof that every
two-hidden-layer ReLU network computing the maximum of five numbers has first hidden width
at least nine.  It contains definitions only.

* `Factors r ell`: `max₅ - ell` factors through the ReLU features `σ(r j · x)`.
* `CoverThree`, `CoverFour`: the support conditions C3 and C4 on the rows.
* `IsBowtie r ell`: the rows are exactly positive multiples of the six "bowtie" rows
  `x_{i1}-x_{i0}, x_{i2}-x_{i0}, x_{i3}-x_{i0}, x_{i4}-x_{i0}, x_{i1}-x_{i2}, x_{i3}-x_{i4}`
  and `ell = x_{i0}`.
* `SixRowsClassification`, `CoverCardGeFive`, `BowtieRectangle`: the three statements that
  are proved in separate files and combined in the final theorem.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Frontier.FirstNine

open BigOperators

/-- `max₅ - ell` depends on the input only through the ReLU features of the rows `r`. -/
def Factors {ι : Type} (r : ι → Point 5) (ell : Point 5) : Prop :=
  ∀ x x' : Point 5, (∀ j, relu (lin (r j) x) = relu (lin (r j) x')) →
    Maximum 5 x - lin ell x = Maximum 5 x' - lin ell x'

/-- The support of a row. -/
noncomputable def supp (a : Point 5) : Finset (Fin 5) := Finset.univ.filter fun i => a i ≠ 0

/-- **C3.** Every three-element coordinate set contains the support of a nonzero row. -/
def CoverThree {ι : Type} (r : ι → Point 5) : Prop :=
  ∀ T : Finset (Fin 5), T.card = 3 → ∃ j, r j ≠ 0 ∧ supp (r j) ⊆ T

/-- **C4.** For every four-element coordinate set `I` and every `a ∈ I`, some row has
`a` in its support and its support inside `I`. -/
def CoverFour {ι : Type} (r : ι → Point 5) : Prop :=
  ∀ I : Finset (Fin 5), I.card = 4 → ∀ a ∈ I, ∃ j, a ∈ supp (r j) ∧ supp (r j) ⊆ I

/-- The six bowtie rows for a labelling `i` of the coordinates: `i 0` is the anchor and
`{i 1, i 2}`, `{i 3, i 4}` are the two matched pairs. -/
noncomputable def bowtieShape (i : Fin 5 → Fin 5) : Fin 6 → Point 5 :=
  ![unitVec (i 1) - unitVec (i 0), unitVec (i 2) - unitVec (i 0),
    unitVec (i 3) - unitVec (i 0), unitVec (i 4) - unitVec (i 0),
    unitVec (i 1) - unitVec (i 2), unitVec (i 3) - unitVec (i 4)]

/-- The rows are exactly positive multiples of the six bowtie rows (for some labelling of
the coordinates and some enumeration of the rows), and `ell` is the anchor coordinate. -/
def IsBowtie {ι : Type} (r : ι → Point 5) (ell : Point 5) : Prop :=
  ∃ (i : Fin 5 → Fin 5) (j : Fin 6 → ι) (c : Fin 6 → ℝ),
    Function.Injective i ∧ Function.Bijective j ∧ (∀ k, 0 < c k) ∧
      ell = unitVec (i 0) ∧ ∀ k, r (j k) = c k • bowtieShape i k

/-- The six bowtie features of `(u, v, s, t)`. -/
noncomputable def bowtieFeat (u v s t : ℝ) : Fin 6 → ℝ :=
  ![relu u, relu v, relu s, relu t, relu (u - v), relu (s - t)]

/-- **Classification of at most six rows.** Zero-sum rows (zero rows and repetitions are
allowed) that satisfy C3 and C4 and through whose ReLU features `max₅ - ell` factors form
a bowtie.  In particular there are exactly six of them. -/
def SixRowsClassification : Prop :=
  ∀ (ι : Type) [Fintype ι] (r : ι → Point 5) (ell : Point 5),
    Fintype.card ι ≤ 6 → (∀ j, ∑ i, r j i = 0) → CoverThree r → CoverFour r →
      Factors r ell → IsBowtie r ell

/-- **Support count.** Zero-sum rows satisfying C3 and C4 number at least five. -/
def CoverCardGeFive : Prop :=
  ∀ (ι : Type) [Fintype ι] (r : ι → Point 5),
    (∀ j, ∑ i, r j i = 0) → CoverThree r → CoverFour r → 5 ≤ Fintype.card ι

/-- **Rectangle obstruction.** No function of the form "linear in the six bowtie features
plus a finite signed sum of ReLUs of linear forms in those features" equals
`max(0, u, v, s, t)` for all real `u, v, s, t`. -/
def BowtieRectangle : Prop :=
  ∀ (κ : Type) [Fintype κ] (c : Fin 6 → ℝ) (d : κ → ℝ) (W : κ → Fin 6 → ℝ),
    ¬ ∀ u v s t : ℝ, max 0 (max (max u v) (max s t)) =
        (∑ j, c j * bowtieFeat u v s t j) +
          ∑ k, d k * relu (∑ j, W k j * bowtieFeat u v s t j)

end MaxCaterpillar.Frontier.FirstNine
