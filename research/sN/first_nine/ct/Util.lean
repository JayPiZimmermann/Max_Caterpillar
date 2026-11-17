import research.sN.first_nine.ct.Bits
import Mathlib.Data.List.Sort
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Six-row classification: shared list lemmas (`ct/Util.lean`)

Facts about `Nat.beq`, `Nat.ble`, `ordOK`, `winner`, `ins`, `isort` that several work packages
need.  Added in the design review so that the packages do not each re-prove them (and do not
declare clashing names).  No `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace MaxCaterpillar.Frontier.FirstNine.CT

theorem nbeq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem nble_iff (a b : Nat) : Nat.ble a b = true ↔ a ≤ b := by
  rw [Nat.ble_eq]

theorem nne_iff (a b : Nat) : nne a b = true ↔ a ≠ b := by
  unfold nne
  rw [Bool.not_eq_true', ← Bool.not_eq_true, nbeq_iff]

theorem lany_beq_iff (i : Nat) (l : List Nat) : lany (Nat.beq i) l = true ↔ i ∈ l := by
  rw [lany_eq, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, h⟩
    rw [Nat.eq_of_beq_eq_true h]; exact hx
  · intro h
    exact ⟨i, h, Nat.beq_refl i⟩

/-! ## `ordOK` -/

theorem ordOK_iff (ord : List Nat) :
    ordOK ord = true ↔
      ord.length = 5 ∧ 0 ∈ ord ∧ 1 ∈ ord ∧ 2 ∈ ord ∧ 3 ∈ ord ∧ 4 ∈ ord := by
  unfold ordOK all5
  simp only [Bool.and_eq_true, lany_beq_iff, nbeq_iff, llen_eq]
  tauto

/-- A flag order is a permutation of the five coordinates. -/
theorem ordOK_perm {ord : List Nat} (h : ordOK ord = true) : ord.Perm [0, 1, 2, 3, 4] := by
  obtain ⟨hl, h0, h1, h2, h3, h4⟩ := (ordOK_iff ord).1 h
  have hs : [0, 1, 2, 3, 4] ⊆ ord := by
    intro x hx
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hsub : List.Subperm [0, 1, 2, 3, 4] ord := List.subperm_of_subset (by decide) hs
  exact (hsub.perm_of_length_le (by rw [hl]; exact le_refl _)).symm

theorem ordOK_length {ord : List Nat} (h : ordOK ord = true) : ord.length = 5 :=
  ((ordOK_iff ord).1 h).1

theorem ordOK_nodup {ord : List Nat} (h : ordOK ord = true) : ord.Nodup :=
  (ordOK_perm h).nodup_iff.2 (by decide)

theorem ordOK_mem_iff {ord : List Nat} (h : ordOK ord = true) (x : Nat) : x ∈ ord ↔ x < 5 := by
  rw [(ordOK_perm h).mem_iff]
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide
  · intro hx
    interval_cases x <;> simp

/-! ## `winner` -/

theorem winner_mem (P : Nat) : ∀ ord : List Nat, ord ≠ [] → winner P ord ∈ ord
  | [], h => absurd rfl h
  | [i], _ => by rw [winner_single]; exact List.mem_singleton_self i
  | i :: j :: ord, _ => by
    rw [winner_cons]
    cases tb P i
    · exact List.mem_cons_of_mem _ (winner_mem P (j :: ord) (List.cons_ne_nil _ _))
    · exact List.mem_cons_self _ _

theorem winner_lt {ord : List Nat} (h : ordOK ord = true) (P : Nat) : winner P ord < 5 := by
  have hne : ord ≠ [] := by
    intro h0
    have := ordOK_length h
    rw [h0] at this
    exact absurd this (by decide)
  exact (ordOK_mem_iff h _).1 (winner_mem P ord hne)

/-! ## `ins`, `isort` -/

theorem ins_eq (a : Nat) (l : List Nat) : ins a l = List.orderedInsert (· ≤ ·) a l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [ins_cons, ih]
    by_cases h : a ≤ b
    · rw [(nble_iff a b).2 h]
      simp [List.orderedInsert, h]
    · rw [Bool.eq_false_iff.2 (fun h' => h ((nble_iff a b).1 h'))]
      simp [List.orderedInsert, h]

theorem isort_eq (l : List Nat) : isort l = List.insertionSort (· ≤ ·) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [isort_cons, ih, ins_eq]; rfl

theorem isort_perm (l : List Nat) : (isort l).Perm l := by
  rw [isort_eq]; exact List.perm_insertionSort _ l

theorem isort_sorted (l : List Nat) : (isort l).Sorted (· ≤ ·) := by
  rw [isort_eq]; exact List.sorted_insertionSort _ l

theorem isort_length (l : List Nat) : (isort l).length = l.length := (isort_perm l).length_eq

/-- `isort` depends only on the multiset of the entries. -/
theorem isort_congr {l l' : List Nat} (h : l.Perm l') : isort l = isort l' :=
  List.eq_of_perm_of_sorted ((isort_perm l).trans (h.trans (isort_perm l').symm))
    (isort_sorted l) (isort_sorted l')

/-- A sorted permutation of `l` is `isort l`. -/
theorem isort_eq_of_sorted {l l' : List Nat} (h : l'.Perm l) (hs : l'.Sorted (· ≤ ·)) :
    isort l = l' :=
  List.eq_of_perm_of_sorted ((isort_perm l).trans h.symm) (isort_sorted l) hs

/-- Rows can be permuted so that a list of row labels becomes sorted. -/
theorem exists_perm_ofFn_isort {n : Nat} (f : Fin n → Nat) :
    ∃ τ : Equiv.Perm (Fin n), List.ofFn (f ∘ τ) = isort (List.ofFn f) := by
  refine ⟨Tuple.sort f, (isort_eq_of_sorted ?_ ?_).symm⟩
  · exact Equiv.Perm.ofFn_comp_perm (Tuple.sort f) f
  · exact List.sorted_le_ofFn_iff.2 (Tuple.monotone_sort f)

end MaxCaterpillar.Frontier.FirstNine.CT

#print axioms MaxCaterpillar.Frontier.FirstNine.CT.exists_perm_ofFn_isort
#print axioms MaxCaterpillar.Frontier.FirstNine.CT.winner_lt
