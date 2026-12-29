import MaxCaterpillar.Exponential.Lower.Ranks

/-! Maximum matchings on subsets of the input coordinates. -/
open MaxWidth Exchange Finset BigOperators
open scoped Classical
noncomputable section
namespace MaxWidth.Fixed
variable {n b r d : ℕ}

lemma cheap (U : Finset (Fin n)) (hu : 0 < U.card) (K : Finset (Fin b))
    (f : Fin n → Fin b → ℝ) (g : Fin b → ℝ) (q : ℝ)
    (h : ∀ k ∈ K, ∑ v in U, f v k ≤ U.card * (q * g k)) :
    ∃ v ∈ U, ∑ k in K, f v k ≤ q * ∑ k in K, g k := by
  obtain ⟨v,hv,hm⟩ := exists_min_image U (fun v => ∑ k in K, f v k) (card_pos.mp hu)
  refine ⟨v,hv,?_⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < U.card by exact_mod_cast hu)
  rw [← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum hm).trans
  rw [sum_comm,mul_sum,mul_sum]
  exact sum_le_sum h

abbrev Pairs (n r : ℕ) := Fin r × Bool ↪ Fin n

variable {a : ℕ} (N : Fan n a b) (k : Fin b)

def pack (U : Finset (Fin n)) (d : ℕ) : Prop :=
  ∃ (r : ℕ) (g : Pairs n r) (I : Finset (Fin r)), I.card = d ∧
    ∀ i ∈ I, g (i,false) ∈ U ∧ g (i,true) ∈ U ∧ Edge N k (g (i,false)) (g (i,true))

lemma pack_le {U : Finset (Fin n)} {d : ℕ} (h : pack N k U d) : d ≤ U.card := by
  obtain ⟨r,g,I,rfl,H⟩ := h
  let f := fun i : Fin r => g (i,false)
  have inj : Function.Injective f := fun i j e => congrArg Prod.fst (g.injective e)
  rw [← card_image_of_injective I inj]
  exact card_le_of_subset (image_subset_iff.mpr fun i hi => (H i hi).1)

def size (U : Finset (Fin n)) : ℕ := Nat.findGreatest (pack N k U) n

lemma best (U : Finset (Fin n)) : pack N k U (size N k U) := by
  apply Nat.findGreatest_spec (m := 0) (Nat.zero_le _)
  exact ⟨0,⟨fun p => Fin.elim0 p.1,fun p => Fin.elim0 p.1⟩,∅,rfl,by simp⟩

lemma le_size {U : Finset (Fin n)} (h : pack N k U d) : d ≤ size N k U :=
  Nat.le_findGreatest ((pack_le N k h).trans (by simpa using card_le_univ U)) h

lemma size_le (U : Finset (Fin n)) : size N k U ≤ U.card := pack_le N k (best N k U)

lemma size_mono {U V : Finset (Fin n)} (h : U ⊆ V) : size N k U ≤ size N k V := by
  obtain ⟨r,g,I,e,H⟩ := best N k U
  exact le_size N k ⟨r,g,I,e,fun i hi => ⟨h (H i hi).1,h (H i hi).2.1,(H i hi).2.2⟩⟩

lemma size_erase (U : Finset (Fin n)) (v : Fin n) : size N k U ≤ size N k (U.erase v) + 1 := by
  obtain ⟨r,g,I,e,H⟩ := best N k U
  have sm (J : Finset (Fin r)) (h : J ⊆ I) (miss : ∀ i ∈ J, ∀ t, g (i,t) ≠ v) :
      J.card ≤ size N k (U.erase v) :=
    le_size N k ⟨r,g,J,rfl,fun i hi =>
      ⟨mem_erase.mpr ⟨miss i hi _,(H i (h hi)).1⟩,
       mem_erase.mpr ⟨miss i hi _,(H i (h hi)).2.1⟩,(H i (h hi)).2.2⟩⟩
  by_cases a : ∃ i ∈ I, ∃ t, g (i,t) = v
  · obtain ⟨i,hi,t,rfl⟩ := a
    have H' := sm (I.erase i) (erase_subset _ _) (fun j hj u eq =>
      (mem_erase.mp hj).1 (congrArg Prod.fst (g.injective eq)))
    rw [← e,← card_erase_add_one hi]
    exact Nat.add_le_add_right H' 1
  push_neg at a
  exact e ▸ (sm I (Subset.refl _) a).trans (Nat.le_succ _)

lemma size_diff (U V : Finset (Fin n)) : size N k U ≤ size N k (U \ V) + V.card := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert v V h ih =>
    rw [card_insert_of_not_mem h,show U \ insert v V = (U \ V).erase v by
      ext w; simp; tauto]
    have := size_erase N k (U \ V) v
    linarith only [ih,this]

end MaxWidth.Fixed
