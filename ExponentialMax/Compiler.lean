module

public import ExponentialMax.Basic

@[expose] public section

namespace ExponentialMax

noncomputable section

private theorem relu_sub_relu_neg (t : ℝ) : relu t - relu (-t) = t := by
  unfold relu
  rcases le_total 0 t with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]

private def upperPairs (N : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Fin N)).powersetCard 2

private abbrev FeatIdx (N : ℕ) := (upperPairs N ⊕ Fin N) ⊕ Fin 1

private theorem card_featIdx (N : ℕ) : Fintype.card (FeatIdx N) = firstWidth N := by
  simp [FeatIdx, upperPairs, firstWidth, Fintype.card_sum]

private def featEquiv (N : ℕ) : FeatIdx N ≃ Fin (firstWidth N) :=
  (Fintype.equivFin (FeatIdx N)).trans (Equiv.cast (congrArg Fin (card_featIdx N)))

private theorem pair_nonempty {N : ℕ} (s : upperPairs N) : s.1.Nonempty := by
  have hc : s.1.card = 2 := (Finset.mem_powersetCard.mp s.2).2
  exact Finset.card_pos.mp (by omega)

private def featWeights (n : ℕ) : FeatIdx (n + 1) → Fin (n + 1) → ℚ
  | Sum.inr _, k => if k = 0 then 1 else 0
  | Sum.inl (Sum.inr i), k =>
      if i = 0 then (if k = 0 then -1 else 0)
      else (if k = i then 1 else if k = 0 then -1 else 0)
  | Sum.inl (Sum.inl s), k =>
      let a := s.1.min' (pair_nonempty s)
      let b := s.1.max' (pair_nonempty s)
      if k = a then 1 else if k = b then -1 else 0

private def featFn (n : ℕ) (idx : FeatIdx (n + 1)) (x : Point (n + 1)) : ℝ :=
  relu (∑ k : Fin (n + 1), (featWeights n idx k : ℝ) * x k)

private def featSpan (n : ℕ) : Submodule ℚ (Point (n + 1) → ℝ) :=
  Submodule.span ℚ (Set.range (featFn n))

private theorem featFn_mem (n : ℕ) (idx : FeatIdx (n + 1)) :
    featFn n idx ∈ featSpan n :=
  Submodule.subset_span ⟨idx, rfl⟩

private theorem mk_upperPair {N : ℕ} {a b : Fin N} (hab : a < b) :
    ({a, b} : Finset (Fin N)) ∈ upperPairs N ∧
      ({a, b} : Finset (Fin N)).min' (by simp) = a ∧
      ({a, b} : Finset (Fin N)).max' (by simp) = b := by
  have hne : a ≠ b := ne_of_lt hab
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩, ?_, ?_⟩
  · apply le_antisymm
    · exact Finset.min'_le _ a (by simp)
    · apply Finset.le_min'
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy2
      · exact le_rfl
      · rw [Finset.mem_singleton.mp hy2]; exact hab.le
  · apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy2
      · exact hab.le
      · rw [Finset.mem_singleton.mp hy2]
    · exact Finset.le_max' _ b (by simp)

private theorem pair_hinge_mem_featSpan (n : ℕ) {a b : Fin (n + 1)} (hab : a < b) :
    (fun x : Point (n + 1) => relu (x a - x b)) ∈ featSpan n := by
  obtain ⟨hmem, hmin, hmax⟩ := mk_upperPair hab
  let s : upperPairs (n + 1) := ⟨{a, b}, hmem⟩
  have hne : a ≠ b := ne_of_lt hab
  have heq : featFn n (Sum.inl (Sum.inl s)) = fun x => relu (x a - x b) := by
    funext x
    unfold featFn featWeights
    have hmin' : s.1.min' (pair_nonempty s) = a := hmin
    have hmax' : s.1.max' (pair_nonempty s) = b := hmax
    simp only [hmin', hmax']
    congr 1
    rw [Finset.sum_eq_add_of_mem a b (Finset.mem_univ a) (Finset.mem_univ b) hne]
    · simp [hne.symm]; ring
    · intro c _ ⟨hca, hcb⟩; simp [hca, hcb]
  rw [← heq]
  exact featFn_mem n _

private theorem x0_mem_featSpan (n : ℕ) :
    (fun x : Point (n + 1) => x 0) ∈ featSpan n := by
  have hp : featFn n (Sum.inr 0) = fun x => relu (x 0) := by
    funext x; unfold featFn featWeights
    simp [apply_ite (Rat.cast : ℚ → ℝ)]
  have hn : featFn n (Sum.inl (Sum.inr 0)) = fun x => relu (-x 0) := by
    funext x; unfold featFn featWeights
    simp [apply_ite (Rat.cast : ℚ → ℝ)]
  have hsub := (featSpan n).sub_mem (featFn_mem n (Sum.inr 0))
    (featFn_mem n (Sum.inl (Sum.inr 0)))
  have heq : featFn n (Sum.inr 0) - featFn n (Sum.inl (Sum.inr 0)) = fun x => x 0 := by
    funext x; simp only [Pi.sub_apply, hp, hn, relu_sub_relu_neg]
  rw [← heq]
  exact hsub

private theorem coord_mem_featSpan (n : ℕ) (i : Fin (n + 1)) :
    (fun x : Point (n + 1) => x i) ∈ featSpan n := by
  by_cases hi : i = 0
  · subst i; exact x0_mem_featSpan n
  · have h0i : (0 : Fin (n + 1)) < i :=
      Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    have hpos : featFn n (Sum.inl (Sum.inr i)) = fun x => relu (x i - x 0) := by
      funext x
      unfold featFn featWeights
      simp only [hi, ↓reduceIte]
      congr 1
      rw [Finset.sum_eq_add_of_mem i 0 (Finset.mem_univ i) (Finset.mem_univ 0) hi]
      · simp [Ne.symm hi]; ring
      · intro c _ ⟨hci, hc0⟩; simp [hci, hc0]
    have hneg := pair_hinge_mem_featSpan n h0i
    have hdiff := (featSpan n).sub_mem (hpos ▸ featFn_mem n (Sum.inl (Sum.inr i))) hneg
    have hsum := (featSpan n).add_mem (x0_mem_featSpan n) hdiff
    have heq : ((fun x : Point (n + 1) => x 0) +
        ((fun x => relu (x i - x 0)) - fun x => relu (x 0 - x i))) = fun x => x i := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply]
      have hlin : relu (x i - x 0) - relu (x 0 - x i) = x i - x 0 := by
        rw [show x 0 - x i = -(x i - x 0) by ring, relu_sub_relu_neg]
      linarith
    rw [← heq]
    exact hsum

private theorem shallow_le_featSpan (n : ℕ) :
    shallow (n + 1) ≤ featSpan n := by
  rw [shallow, Submodule.span_le]
  rintro f (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
  · exact coord_mem_featSpan n i
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact pair_hinge_mem_featSpan n hij
    · have heq : (fun x : Point (n + 1) => relu (x i - x i)) = 0 := by
        funext x; simp [relu]
      rw [heq]; exact (featSpan n).zero_mem
    · have h1 := pair_hinge_mem_featSpan n hji
      have h2 := (featSpan n).sub_mem (coord_mem_featSpan n i) (coord_mem_featSpan n j)
      have heq : (((fun x : Point (n + 1) => x i) - fun x => x j) +
          fun x => relu (x j - x i)) = fun x => relu (x i - x j) := by
        funext x
        simp only [Pi.add_apply, Pi.sub_apply]
        have hlin : relu (x i - x j) - relu (x j - x i) = x i - x j := by
          rw [show x j - x i = -(x i - x j) by ring, relu_sub_relu_neg]
        linarith
      rw [← heq]
      exact (featSpan n).add_mem h2 h1

private def compactFeat (n : ℕ) (x : Point (n + 1)) (j : Fin (firstWidth (n + 1))) : ℝ :=
  featFn n ((featEquiv (n + 1)).symm j) x

private def compactShallow (n : ℕ) : Submodule ℚ (Point (n + 1) → ℝ) where
  carrier := { f | ∃ a : Fin (firstWidth (n + 1)) → ℚ,
    ∀ x, f x = ∑ j, (a j : ℝ) * compactFeat n x j }
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, fun x => ?_⟩
    rw [Pi.add_apply, ha x, hb x, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Pi.add_apply, add_mul]
  smul_mem' := by
    rintro q f ⟨a, ha⟩
    refine ⟨q • a, fun x => ?_⟩
    rw [Pi.smul_apply, ha x]
    change (q : ℝ) * (∑ j, (a j : ℝ) * compactFeat n x j) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Pi.smul_apply, mul_assoc]

private theorem featSpan_le_compactShallow (n : ℕ) :
    featSpan n ≤ compactShallow n := by
  rw [featSpan, Submodule.span_le]
  rintro f ⟨idx, rfl⟩
  let j₀ := featEquiv (n + 1) idx
  exact ⟨fun j => if j = j₀ then 1 else 0, fun x => by
    simp [compactFeat, j₀, apply_ite (Rat.cast : ℚ → ℝ)]⟩

private theorem shallow_le_compactShallow (n : ℕ) :
    shallow (n + 1) ≤ compactShallow n :=
  (shallow_le_featSpan n).trans (featSpan_le_compactShallow n)

private def representable (n : ℕ) (K : Finset (Point (n + 1) → ℝ)) :
    Submodule ℚ (Point (n + 1) → ℝ) where
  carrier := { f | ∃ (a : Fin (firstWidth (n + 1)) → ℚ) (d : K → ℚ),
    ∀ x, f x = (∑ k : K, (d k : ℝ) * relu (k.1 x)) +
      ∑ j, (a j : ℝ) * compactFeat n x j }
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro f g ⟨a, d, hf⟩ ⟨b, e, hg⟩
    refine ⟨a + b, d + e, fun x => ?_⟩
    rw [Pi.add_apply, hf x, hg x]
    simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib]
    ring
  smul_mem' := by
    rintro q f ⟨a, d, hf⟩
    refine ⟨q • a, q • d, fun x => ?_⟩
    rw [Pi.smul_apply, hf x]
    change (q : ℝ) * ((∑ k : K, (d k : ℝ) * relu (k.1 x)) +
      ∑ j, (a j : ℝ) * compactFeat n x j) = _
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_assoc]

private theorem mem_representable_of_mem_readout (n : ℕ)
    (K : Finset (Point (n + 1) → ℝ)) {f : Point (n + 1) → ℝ}
    (hf : f ∈ readout (K : Set (Point (n + 1) → ℝ))) :
    f ∈ representable n K := by
  classical
  have hle : readout (K : Set (Point (n + 1) → ℝ)) ≤ representable n K := by
    refine sup_le ?_ ?_
    · intro g hg
      obtain ⟨a, ha⟩ := shallow_le_compactShallow n hg
      exact ⟨a, 0, fun x => by simp [ha x]⟩
    · rw [Submodule.span_le]
      rintro g ⟨h, hh, rfl⟩
      let k₀ : K := ⟨h, hh⟩
      exact ⟨0, fun k => if k = k₀ then 1 else 0, fun x => by
        simp [k₀, apply_ite (Rat.cast : ℚ → ℝ)]⟩
  exact hle hf

/-- Compile a finite dictionary `K ⊆ shallow N` whose readout space contains `Maximum N`
into an explicit rational-weight, zero-bias `Network N (firstWidth N) (K.card + 2)`. -/
theorem compile {N : ℕ} [NeZero N] (K : Finset (Point N → ℝ))
    (hK : ∀ f ∈ K, f ∈ shallow N)
    (hm : Maximum N ∈ readout (K : Set (Point N → ℝ))) :
    ∃ net : Network N (firstWidth N) (K.card + 2),
      (∀ x, net.eval x = Maximum N x) ∧
        net.HasRationalWeights ∧ net.HasZeroBiases := by
  classical
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    obtain ⟨a, d, hexp⟩ := mem_representable_of_mem_readout n K hm
    choose head hhead using fun k : K => shallow_le_compactShallow n (hK k.1 k.2)
    let W₁q : Fin (firstWidth (n + 1)) → Fin (n + 1) → ℚ :=
      fun j i => featWeights n ((featEquiv (n + 1)).symm j) i
    let W₂q : Fin (K.card + 2) → Fin (firstWidth (n + 1)) → ℚ :=
      Fin.append (fun k => head (K.equivFin.symm k))
        (fun k => if k = 0 then a else -a)
    let w₃q : Fin (K.card + 2) → ℚ :=
      Fin.append (fun k => d (K.equivFin.symm k))
        (fun k => if k = 0 then 1 else -1)
    let net : Network (n + 1) (firstWidth (n + 1)) (K.card + 2) :=
      { W₁ := fun j i => (W₁q j i : ℝ)
        b₁ := 0
        W₂ := fun k j => (W₂q k j : ℝ)
        b₂ := 0
        w₃ := fun k => (w₃q k : ℝ)
        b₃ := 0 }
    refine ⟨net, fun x => ?_, ⟨fun j i => ⟨W₁q j i, rfl⟩, fun k j => ⟨W₂q k j, rfl⟩,
      fun k => ⟨w₃q k, rfl⟩⟩, ⟨rfl, rfl, rfl⟩⟩
    unfold Network.eval
    simp only [net, Pi.zero_apply, add_zero]
    rw [Fin.sum_univ_add]
    simp only [W₂q, w₃q, Fin.append_left, Fin.append_right]
    have hfeat : ∀ j, relu (∑ i, (W₁q j i : ℝ) * x i) = compactFeat n x j := fun _ => rfl
    simp_rw [hfeat]
    have hfirst :
        (∑ k : Fin K.card, (d (K.equivFin.symm k) : ℝ) *
          relu (∑ j, (head (K.equivFin.symm k) j : ℝ) * compactFeat n x j)) =
        ∑ k : K, (d k : ℝ) * relu (k.1 x) := by
      calc
        _ = ∑ k : K, (d k : ℝ) * relu (∑ j, (head k j : ℝ) * compactFeat n x j) :=
          K.equivFin.symm.sum_comp _
        _ = _ := Finset.sum_congr rfl fun k _ => by rw [← hhead k x]
    rw [hfirst]
    have h0 : (0 : Fin 2) = 0 := rfl
    have h1 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.sum_univ_two, ↓reduceIte, h1, Rat.cast_one, Rat.cast_neg,
      one_mul, neg_one_mul, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    rw [← sub_eq_add_neg, relu_sub_relu_neg, hexp x]

end
end ExponentialMax
