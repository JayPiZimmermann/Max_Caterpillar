import MaxCaterpillar.Fiber.Count65.MatrixForms
import MaxCaterpillar.Fiber.Mixed65.Construction
import MaxCaterpillar.Fiber.Mixed65.SectorNormalForm
import MaxCaterpillar.Fiber.Count65.StarNonroot
import MaxCaterpillar.Fiber.Count65.ForkExclusion.Network

/-! # First-matrix forms for an arbitrary second width

* `PairedForm`, `MixedForm`, `StarForm`: the three library first-matrix predicates
  (`Count65.PairedFirstMatrixForm`, `Mixed65.FirstMatrixForm`, `Count65.StarFirstMatrixForm`)
  restated for `Network 4 6 h₂`; definitionally equal at `h₂ = 5`.
* `SNForm`: outward star `x₀-x₂, x₁-x₂, x₃-x₂`, a genuine three-leaf nonroot
  `a x₀ + b x₁ + c x₃` (`a+b+c = 0`, `abc ≠ 0`) and the carriers `±x₂`, up to positive row
  scaling and both permutations (library matrix `Count65.StarNonroot.firstRows`).
* `ForkForm`: the normalized inward two-root fork of the library
  (`PhysicalExtraction.carrierRows (ForkExclusion.invariantRows α β κ)`) with its
  width-free constraints `α, β > 0`, `α + β = 1`, `max α β ≤ κ`, `κ ≠ 1`.

At `h₂ = 5` the library excludes `SNForm` and `ForkForm` by a residual gate count.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipSep66

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Count65

variable {h₂ : ℕ}

def PairedForm (net : Network 4 6 h₂) : Prop :=
  ∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
    ∃ s : Fin 6 → ℝ, (∀ j, 0 < s j) ∧
    ∃ p : Equiv.Perm (Fin 6), ∃ q : Equiv.Perm (Fin 4),
      ∀ j i, net.W₁ j i = s j * pairedRows a b c d (p j) (q i)

def MixedForm (net : Network 4 6 h₂) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∃ c : Fin 6 → ℝ, (∀ j, 0 < c j) ∧
    ∃ p : Equiv.Perm (Fin 6), ∃ q : Equiv.Perm (Fin 4),
      ∀ j i, net.W₁ j i = c j * Mixed65.firstRows t (p j) (q i)

def StarForm (net : Network 4 6 h₂) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
    ∃ s : Fin 6 → ℝ, (∀ j, 0 < s j) ∧
    ∃ p : Equiv.Perm (Fin 6), ∃ q : Equiv.Perm (Fin 4),
      ∀ j i, net.W₁ j i = s j * Star65.firstRows r (p j) (q i)

/-- Outward star with a genuine three-leaf nonroot (excluded at second width five). -/
def SNForm (net : Network 4 6 h₂) : Prop :=
  ∃ a b c : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a + b + c = 0 ∧
    ∃ s : Fin 6 → ℝ, (∀ j, 0 < s j) ∧
    ∃ p : Equiv.Perm (Fin 6), ∃ q : Equiv.Perm (Fin 4),
      ∀ j i, net.W₁ j i = s j * StarNonroot.firstRows a b c (p j) (q i)

/-- The normalized inward fork (excluded at second width five). -/
def ForkForm (net : Network 4 6 h₂) : Prop :=
  ∃ α β κ : ℝ, 0 < α ∧ 0 < β ∧ α + β = 1 ∧ max α β ≤ κ ∧ κ ≠ 1 ∧
    ∃ s : Fin 6 → ℝ, (∀ j, 0 < s j) ∧
    ∃ p : Equiv.Perm (Fin 6), ∃ q : Equiv.Perm (Fin 4),
      ∀ j i, net.W₁ j i = s j *
        PhysicalExtraction.carrierRows (ForkExclusion.invariantRows α β κ) (p j) (q i)

theorem pairedForm_iff (net : Network 4 6 5) : PairedForm net ↔ PairedFirstMatrixForm net :=
  Iff.rfl

theorem mixedForm_iff (net : Network 4 6 5) : MixedForm net ↔ Mixed65.FirstMatrixForm net :=
  Iff.rfl

theorem starForm_iff (net : Network 4 6 5) : StarForm net ↔ StarFirstMatrixForm net :=
  Iff.rfl

/-! ## A column-count obstruction separating the forms -/

/-- If every column of `A` has two nonzero entries in distinct rows, then `A` is not a
positively row-scaled, row- and column-permuted copy of a template `T` having a column
with a single nonzero entry. -/
theorem not_scaled_perm_of_column (A T : Fin 6 → Fin 4 → ℝ) (k : Fin 4) (m₀ : Fin 6)
    (hT : ∀ m, T m k ≠ 0 → m = m₀)
    (hA : ∀ i, ∃ j j', j ≠ j' ∧ A j i ≠ 0 ∧ A j' i ≠ 0)
    (s : Fin 6 → ℝ) (p : Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 4))
    (h : ∀ j i, A j i = s j * T (p j) (q i)) : False := by
  obtain ⟨j, j', hjj', hj, hj'⟩ := hA (q.symm k)
  have h1 : T (p j) k ≠ 0 := by
    intro h0
    apply hj
    rw [h, q.apply_symm_apply, h0, mul_zero]
  have h2 : T (p j') k ≠ 0 := by
    intro h0
    apply hj'
    rw [h, q.apply_symm_apply, h0, mul_zero]
  exact hjj' (p.injective ((hT _ h1).trans (hT _ h2).symm))

theorem pairedRows_col0 (a b c d : ℝ) (m : Fin 6) (hm : pairedRows a b c d m 0 ≠ 0) :
    m = 0 := by
  fin_cases m <;> simp [pairedRows] at hm ⊢

theorem mixedRows_col3 (t : ℝ) (m : Fin 6) (hm : Mixed65.firstRows t m 3 ≠ 0) : m = 2 := by
  fin_cases m <;> simp [Mixed65.firstRows] at hm ⊢ <;> rfl

theorem starRows_col3 (r : ℝ) (m : Fin 6) (hm : Star65.firstRows r m 3 ≠ 0) : m = 2 := by
  fin_cases m <;> simp [Star65.firstRows] at hm ⊢ <;> rfl

/-- The column property implies the network is in none of the three library forms. -/
theorem not_forms_of_columns (net : Network 4 6 h₂)
    (hA : ∀ i, ∃ j j', j ≠ j' ∧ net.W₁ j i ≠ 0 ∧ net.W₁ j' i ≠ 0) :
    ¬ PairedForm net ∧ ¬ MixedForm net ∧ ¬ StarForm net := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b, c, d, _, s, _, p, q, h⟩
    exact not_scaled_perm_of_column net.W₁ (pairedRows a b c d) 0 0
      (pairedRows_col0 a b c d) hA s p q h
  · rintro ⟨t, _, s, _, p, q, h⟩
    exact not_scaled_perm_of_column net.W₁ (Mixed65.firstRows t) 3 2
      (mixedRows_col3 t) hA s p q h
  · rintro ⟨r, _, _, s, _, p, q, h⟩
    exact not_scaled_perm_of_column net.W₁ (Star65.firstRows r) 3 2
      (starRows_col3 r) hA s p q h

/-- The column property is invariant under positive row scaling and permutations. -/
theorem columns_of_scaled_perm (A T : Fin 6 → Fin 4 → ℝ)
    (hT : ∀ i, ∃ m m', m ≠ m' ∧ T m i ≠ 0 ∧ T m' i ≠ 0)
    (s : Fin 6 → ℝ) (hs : ∀ j, 0 < s j) (p : Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 4))
    (h : ∀ j i, A j i = s j * T (p j) (q i)) :
    ∀ i, ∃ j j', j ≠ j' ∧ A j i ≠ 0 ∧ A j' i ≠ 0 := by
  intro i
  obtain ⟨m, m', hmm', hm, hm'⟩ := hT (q i)
  refine ⟨p.symm m, p.symm m', fun he => hmm' (p.symm.injective he), ?_, ?_⟩
  · rw [h, p.apply_symm_apply]
    exact mul_ne_zero (ne_of_gt (hs _)) hm
  · rw [h, p.apply_symm_apply]
    exact mul_ne_zero (ne_of_gt (hs _)) hm'

theorem snRows_columns (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (habc : a + b + c = 0) :
    ∀ i, ∃ m m', m ≠ m' ∧ StarNonroot.firstRows a b c m i ≠ 0 ∧
      StarNonroot.firstRows a b c m' i ≠ 0 := by
  have h2 : -a - b - c = 0 := by linarith
  intro i
  fin_cases i
  · exact ⟨0, 3, by decide, by simp [StarNonroot.firstRows, PhysicalExtraction.carrierRows,
      PhysicalExtraction.liftRow, StarNonroot.dictionary],
      by simpa [StarNonroot.firstRows, PhysicalExtraction.carrierRows,
      PhysicalExtraction.liftRow, StarNonroot.dictionary] using ha⟩
  · exact ⟨1, 3, by decide, by simp [StarNonroot.firstRows, PhysicalExtraction.carrierRows,
      PhysicalExtraction.liftRow, StarNonroot.dictionary],
      by simpa [StarNonroot.firstRows, PhysicalExtraction.carrierRows,
      PhysicalExtraction.liftRow, StarNonroot.dictionary] using hb⟩
  · exact ⟨0, 1, by decide, by simp [StarNonroot.firstRows, PhysicalExtraction.carrierRows,
      PhysicalExtraction.liftRow, StarNonroot.dictionary],
      by simp [StarNonroot.firstRows, PhysicalExtraction.carrierRows,
      PhysicalExtraction.liftRow, StarNonroot.dictionary]⟩
  · exact ⟨2, 3, by decide, by simp [StarNonroot.firstRows, PhysicalExtraction.carrierRows,
      PhysicalExtraction.liftRow, StarNonroot.dictionary],
      by simpa [StarNonroot.firstRows, PhysicalExtraction.carrierRows,
      PhysicalExtraction.liftRow, StarNonroot.dictionary] using hc⟩

/-- A genuine star-nonroot first matrix is none of paired, mixed, star. -/
theorem snForm_not_forms (net : Network 4 6 h₂) (h : SNForm net) :
    ¬ PairedForm net ∧ ¬ MixedForm net ∧ ¬ StarForm net := by
  obtain ⟨a, b, c, ha, hb, hc, habc, s, hs, p, q, hW⟩ := h
  exact not_forms_of_columns net
    (columns_of_scaled_perm net.W₁ _ (snRows_columns a b c ha hb hc habc) s hs p q hW)

end MaxCaterpillar.Fiber.WipSep66
