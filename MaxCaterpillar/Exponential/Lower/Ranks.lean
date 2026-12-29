import Proof.MaxWidth.Injections

/-! The two ranks count the independent choices so far and the choices
already detectable on processed coordinates. -/
open MaxWidth Finset BigOperators FiniteDimensional
open scoped Classical
noncomputable section
namespace MaxWidth.Fixed
variable {n : ℕ}
abbrev Space (n : ℕ) := Submodule ℝ (Point n)
abbrev dim (V : Space n) := finrank ℝ V

def hidden (U : Finset (Fin n)) : Space n where
  carrier := {x | ∀ w ∉ U, x w = 0}
  add_mem' := fun hx hy w hw => by simp [hx w hw,hy w hw]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun a _ hx w hw => by simp [hx w hw]

def score (U : Finset (Fin n)) (V : Space n) :=
  2 * dim V - dim (V ⊓ hidden U)

def grow (V : Space n) (c : Point n) : Space n := V ⊔ Submodule.span ℝ {c}
lemma inc (V : Space n) (c : Point n) : V ≤ grow V c := le_sup_left
lemma own (V : Space n) (c : Point n) : c ∈ grow V c :=
  (le_sup_right : Submodule.span ℝ {c} ≤ grow V c)
    (Submodule.subset_span (Set.mem_singleton c))

lemma growth (V : Space n) (c : Point n) :
    dim (grow V c) ≤ dim V + 1 := by
  by_cases h : c = 0
  · subst c; simp [grow]
  have e := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span ℝ {c})
  rw [finrank_span_singleton h] at e
  exact le_trans (Nat.le_add_right _ _) e.le

lemma unchanged {V : Space n} {c : Point n} (h : c ∈ V) : grow V c = V :=
  sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h))

lemma step_score {U : Finset (Fin n)} {V W : Space n} (h : V ≤ W) (v : Fin n) :
    score U V + dim W ≤ score (U.erase v) W + dim V := by
  let L := W ⊓ hidden (U.erase v)
  have sup : V ⊔ L ≤ W := sup_le h inf_le_left
  have sm : V ⊓ L ≤ V ⊓ hidden U := by
    refine inf_le_inf_left _ (le_trans inf_le_right ?_)
    exact fun x hx i hi => hx i (fun e => hi (mem_of_mem_erase e))
  have a : dim (V ⊔ L) ≤ dim W := Submodule.finrank_mono sup
  have b : dim (V ⊓ L) ≤ dim (V ⊓ hidden U) := Submodule.finrank_mono sm
  have c : dim (V ⊔ L) + dim (V ⊓ L) = dim V + dim L :=
    Submodule.finrank_sup_add_finrank_inf_eq V L
  have d : dim (V ⊓ hidden U) ≤ dim V := Submodule.finrank_mono inf_le_left
  change 2*dim V - dim (V ⊓ hidden U) + dim W ≤ 2*dim W - dim L + dim V
  omega

lemma mono_score (U : Finset (Fin n)) (V : Space n) (v : Fin n) (c : Point n) :
    score U V ≤ score (U.erase v) (grow V c) := by
  have h := step_score (U := U) (inc V c) v
  have h' : dim V ≤ dim (grow V c) := Submodule.finrank_mono (inc V c)
  linarith only [h,h']

/-- An old column makes its neighbor reveal a previously hidden direction.
A new column increases the rank, independently of this revelation. -/
lemma credit (U : Finset (Fin n)) (V : Space n) (v : Fin n) (c d : Point n)
    (hd : d ∈ hidden U) (hne : d v ≠ 0) :
    score U V + (if c ∈ V then 0 else 1) + (if d ∈ V then 1 else 0) ≤
      score (U.erase v) (grow V c) := by
  have a : dim V + (if c ∈ V then 0 else 1) ≤ dim (grow V c) := by
    split
    · exact Submodule.finrank_mono (inc V c)
    · next h =>
      exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_le (inc V c) (fun le => h (le (own V c))))
  have b : score U V + (if d ∈ V then 1 else 0) ≤ score (U.erase v) V := by
    have le : V ⊓ hidden (U.erase v) ≤ V ⊓ hidden U :=
      inf_le_inf_left _ (fun x hx i hi => hx i (fun e => hi (mem_of_mem_erase e)))
    have h := Submodule.finrank_mono le
    have h' : dim (V ⊓ hidden U) ≤ dim V := Submodule.finrank_mono inf_le_left
    split
    · next H =>
      have lt : dim (V ⊓ hidden (U.erase v)) < dim (V ⊓ hidden U) := by
        apply Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_le le ?_)
        intro rev
        have m : d ∈ V ⊓ hidden (U.erase v) :=
          rev (show d ∈ V ⊓ hidden U from ⟨H,hd⟩)
        exact hne (m.2 v (not_mem_erase _ _))
      exact Nat.sub_lt_sub_left (by linarith only [lt,h']) lt
    · exact Nat.sub_le_sub_left h _
  have s := step_score (U := U.erase v) (inc V c) v
  rw [erase_idem] at s
  linarith only [a,b,s]

variable {I : Type} [Fintype I]

def controlled (V : Space n) (f : I → Point n) : Prop :=
  (∀ i j, f i - f j ∈ V) ∧ ∀ z, (univ.filter fun i => f i = z).card * 2^dim V ≤ Fintype.card I

lemma extend {V : Space n} {f : I → Point n} (hf : controlled V f) (D : Bool → Point n) :
    controlled (grow V (D true - D false)) (fun s : I × Bool => f s.1 + D s.2) := by
  let c := D true - D false
  let W := grow V c
  have m : ∀ i j, D i - D j ∈ W := by
    intro i j
    cases i <;> cases j
    · simp
    · rw [← neg_sub]; exact W.neg_mem (own V c)
    · exact own V c
    · simp
  constructor
  · rintro ⟨i,u⟩ ⟨j,v⟩
    change f i + D u - (f j + D v) ∈ W
    rw [add_sub_add_comm]
    exact W.add_mem (inc V c (hf.1 i j)) (m u v)
  intro z
  let A (u : Bool) := univ.filter fun i => f i = z - D u
  have split : (univ.filter fun s : I × Bool => f s.1 + D s.2 = z).card =
      (A false).card + (A true).card := by
    have ct {X : Type} [Fintype X] (p : X → Prop) [DecidablePred p] :
        (univ.filter p).card = ∑ x, if p x then (1:ℕ) else 0 := by
      rw [sum_boole,Nat.cast_id]
    simp only [A,ct]
    rw [Fintype.sum_prod_type_right, Fintype.sum_bool,add_comm]
    simp only [eq_sub_iff_add_eq]
  rw [split,Fintype.card_prod,Fintype.card_bool]
  have ca (u) : (A u).card * 2^dim V ≤ Fintype.card I := hf.2 _
  by_cases h : c ∈ V
  · change _ * 2^dim (grow V c) ≤ _
    rw [unchanged h,add_mul]
    linarith only [ca true,ca false]
  have one : (A false).card * 2^dim V + (A true).card * 2^dim V ≤ Fintype.card I := by
    by_cases hn : (A false).Nonempty
    · have h0 : A true = ∅ := by
        apply eq_empty_of_forall_not_mem
        intro j hj
        obtain ⟨i,hi⟩ := hn
        apply h
        have hh := hf.1 i j
        rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,sub_sub_sub_cancel_left] at hh
        exact hh
      simpa [h0] using ca false
    · simpa [not_nonempty_iff_eq_empty.mp hn] using ca true
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (growth V c))).trans
  rw [Nat.pow_succ,← mul_assoc,add_mul]
  exact Nat.mul_le_mul_right _ one

end MaxWidth.Fixed
