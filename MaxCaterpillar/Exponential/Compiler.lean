import MaxCaterpillar.Exponential.Basic
import MaxCaterpillar.Compilation

open BigOperators

namespace MaxCaterpillar.Exponential

open MaxNN MaxNN.Caterpillar.Corrections

noncomputable section

private theorem relu_sub_relu_neg_self (t : ℝ) :
    MaxCaterpillar.relu t - MaxCaterpillar.relu (-t) = t := by
  unfold MaxCaterpillar.relu
  rcases le_total 0 t with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]

private def representable (n : ℕ) (K : Finset (Point (n + 1) → ℝ)) :
    Submodule ℚ (Point (n + 1) → ℝ) where
  carrier f := ∃ (a : Fin (compactWidth n) → ℝ) (d : K → ℝ),
    RatVec a ∧ (∀ k, d k ∈ ratField) ∧
      ∀ x, f x = (∑ k : K, d k * relu (k.1 x)) +
        ∑ j, a j * compactFeat n x j
  zero_mem' := by
    refine ⟨0, 0, ratVec_zero, fun _ => Subfield.zero_mem _, fun x => ?_⟩
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  add_mem' := by
    rintro f g ⟨a, d, ha, hd, hf⟩ ⟨b, e, hb, he, hg⟩
    refine ⟨a + b, d + e, ha.add hb,
      fun k => Subfield.add_mem _ (hd k) (he k), fun x => ?_⟩
    rw [Pi.add_apply, hf x, hg x]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  smul_mem' := by
    rintro q f ⟨a, d, ha, hd, hf⟩
    refine ⟨(q : ℝ) • a, (q : ℝ) • d,
      ha.smul (ratCast_mem_ratField q),
      fun k => Subfield.mul_mem _ (ratCast_mem_ratField q) (hd k), fun x => ?_⟩
    rw [Pi.smul_apply, hf x]
    change (q : ℝ) *
        ((∑ k : K, d k * relu (k.1 x)) + ∑ j, a j * compactFeat n x j) = _
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

private def compactShallow (n : ℕ) : Submodule ℚ (Point (n + 1) → ℝ) where
  carrier f := ∃ a : Fin (compactWidth n) → ℝ,
    RatVec a ∧ ∀ x, f x = ∑ j, a j * compactFeat n x j
  zero_mem' := ⟨0, ratVec_zero, by simp⟩
  add_mem' := by
    rintro f g ⟨a, ha, hfa⟩ ⟨b, hb, hgb⟩
    refine ⟨a + b, ha.add hb, fun x => ?_⟩
    rw [Pi.add_apply, hfa x, hgb x]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  smul_mem' := by
    rintro q f ⟨a, ha, hfa⟩
    refine ⟨(q : ℝ) • a, ha.smul (ratCast_mem_ratField q), fun x => ?_⟩
    rw [Pi.smul_apply, hfa x]
    change (q : ℝ) * (∑ j, a j * compactFeat n x j) = _
    rw [Finset.mul_sum]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem shallow_le_compactShallow (n : ℕ) :
    shallow (n + 1) ≤ compactShallow n := by
  rw [shallow, Submodule.span_le]
  rintro f (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
  · refine ⟨compactCoordCoeff i, ratVec_compactCoordCoeff i, fun x => ?_⟩
    rw [sum_compactCoordCoeff, compactCoordLin_feat]
  · refine ⟨compactHingeCoeff i j, ratVec_compactHingeCoeff i j, fun x => ?_⟩
    rw [sum_compactHingeCoeff, compactHingeLin_feat]
    rfl

private theorem shallow_le_representable (n : ℕ)
    (K : Finset (Point (n + 1) → ℝ)) :
    shallow (n + 1) ≤ representable n K := by
  intro f hf
  obtain ⟨a, ha, hfa⟩ := shallow_le_compactShallow n hf
  refine ⟨a, 0, ha, fun _ => Subfield.zero_mem _, fun x => ?_⟩
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  exact hfa x

private theorem relu_span_le_representable (n : ℕ)
    (K : Finset (Point (n + 1) → ℝ)) :
    Submodule.span ℚ
      ((fun f : Point (n + 1) → ℝ => fun x => relu (f x)) ''
        (K : Set (Point (n + 1) → ℝ))) ≤ representable n K := by
  classical
  rw [Submodule.span_le]
  rintro g ⟨f, hf, rfl⟩
  let k₀ : K := ⟨f, hf⟩
  refine ⟨0, fun k => if K.equivFin k = K.equivFin k₀ then 1 else 0, ratVec_zero,
    fun k => by
      change (if K.equivFin k = K.equivFin k₀ then (1 : ℝ) else 0) ∈ ratField
      by_cases hk : K.equivFin k = K.equivFin k₀
      · rw [if_pos hk]
        exact Subfield.one_mem _
      · rw [if_neg hk]
        exact Subfield.zero_mem _,
    fun x => ?_⟩
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [← Equiv.sum_comp K.equivFin.symm]
  simp [k₀]

private theorem mem_representable_of_mem_readout (n : ℕ)
    (K : Finset (Point (n + 1) → ℝ)) {f : Point (n + 1) → ℝ}
    (hf : f ∈ shallow (n + 1) ⊔
      Submodule.span ℚ
        ((fun g : Point (n + 1) → ℝ => fun x => relu (g x)) ''
          (K : Set (Point (n + 1) → ℝ)))) :
    f ∈ representable n K :=
  (sup_le (shallow_le_representable n K)
    (relu_span_le_representable n K)) hf

private def compiled (n : ℕ) (K : Finset (Point (n + 1) → ℝ))
    (a : Fin (compactWidth n) → ℝ) (d : K → ℝ)
    (head : K → Fin (compactWidth n) → ℝ) :
    Network (n + 1) (compactWidth n) (K.card + 2) where
  W₁ := (compactFeatureLayer n).A
  b₁ := (compactFeatureLayer n).b
  W₂ := Fin.append (fun k => head (K.equivFin.symm k))
    (fun k => if k = 0 then a else -a)
  b₂ := 0
  w₃ := Fin.append (fun k => d (K.equivFin.symm k))
    (fun k => if k = 0 then 1 else -1)
  b₃ := 0

private theorem compiled_eval (n : ℕ) (K : Finset (Point (n + 1) → ℝ))
    (a : Fin (compactWidth n) → ℝ) (d : K → ℝ)
    (head : K → Fin (compactWidth n) → ℝ)
    (hhead : ∀ k x, k.1 x = ∑ j, head k j * compactFeat n x j)
    (x : Point (n + 1)) :
    (compiled n K a d head).eval x =
      (∑ k : K, d k * relu (k.1 x)) + ∑ j, a j * compactFeat n x j := by
  unfold Network.eval compiled
  simp only [Pi.zero_apply, add_zero]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  change (∑ k : Fin K.card,
      d (K.equivFin.symm k) *
        relu (∑ j, head (K.equivFin.symm k) j *
          compactFeat n x j)) + _ = _
  have hfirst : (∑ k : Fin K.card,
      d (K.equivFin.symm k) *
        relu (∑ j, head (K.equivFin.symm k) j * compactFeat n x j)) =
      ∑ k : K, d k * relu (k.1 x) := by
    calc
      _ = ∑ k : K, d k *
          relu (∑ j, head k j * compactFeat n x j) :=
        K.equivFin.symm.sum_comp _
      _ = _ := Finset.sum_congr rfl fun k _ => by rw [← hhead]
  rw [hfirst]
  have hzero : (0 : Fin 2) = 0 := rfl
  have hone : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.sum_univ_two, hzero, if_pos, hone, if_neg, if_false,
    one_mul, neg_one_mul, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  change (∑ k : K, d k * relu (k.1 x)) +
      (relu (∑ j, a j * compactFeat n x j) -
        relu (-(∑ j, a j * compactFeat n x j))) = _
  rw [relu_sub_relu_neg_self]

private theorem compiled_rational (n : ℕ)
    (K : Finset (Point (n + 1) → ℝ))
    (a : Fin (compactWidth n) → ℝ) (d : K → ℝ)
    (head : K → Fin (compactWidth n) → ℝ)
    (ha : RatVec a) (hd : ∀ k, d k ∈ ratField)
    (hhead : ∀ k, RatVec (head k)) :
    (compiled n K a d head).HasRationalWeights := by
  refine ⟨fun j i => ?_, fun k j => ?_, fun k => ?_⟩
  · exact mem_ratField_iff.mp (ofCompact_W₁ (∅ : Finset (RealKey n)) 0 0 j i)
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [compiled, Fin.append_left]
      exact mem_ratField_iff.mp (hhead (K.equivFin.symm k) j)
    · by_cases hk : k = 0
      · simp only [compiled, Fin.append_right, hk, if_pos]
        exact mem_ratField_iff.mp (ha j)
      · simp only [compiled, Fin.append_right, if_neg hk, Pi.neg_apply]
        exact mem_ratField_iff.mp (Subfield.neg_mem _ (ha j))
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [compiled, Fin.append_left]
      exact mem_ratField_iff.mp (hd (K.equivFin.symm k))
    · by_cases hk : k = 0
      · simp only [compiled, Fin.append_right, hk, if_pos]
        exact mem_ratField_iff.mp (Subfield.one_mem _)
      · simp only [compiled, Fin.append_right, if_neg hk]
        exact mem_ratField_iff.mp (Subfield.neg_mem _ (Subfield.one_mem _))

private theorem compiled_zero (n : ℕ)
    (K : Finset (Point (n + 1) → ℝ))
    (a : Fin (compactWidth n) → ℝ) (d : K → ℝ)
    (head : K → Fin (compactWidth n) → ℝ) :
    (compiled n K a d head).HasZeroBiases := by
  refine ⟨?_, rfl, rfl⟩
  exact (ofCompact_hasZeroBiases (∅ : Finset (RealKey n)) 0 0).1

/-- Keep the actual first hidden weights and biases in the conclusion. -/
theorem compile_fixed (n : ℕ) (K : Finset (Point (n+1) → ℝ))
    (hK : ∀ f ∈ K, f ∈ shallow (n+1))
    (hm : Maximum (n+1) ∈ readout K) :
    ∃ net : Network (n+1) (compactWidth n) (K.card + 2),
      net.W₁ = (compactFeatureLayer n).A ∧ net.b₁ = (compactFeatureLayer n).b ∧
      (∀ x, net.eval x = Maximum (n+1) x) ∧
      net.HasRationalWeights ∧ net.HasZeroBiases := by
  obtain ⟨a, d, ha, hd, hexp⟩ :=
    mem_representable_of_mem_readout n K hm
  have hheads : ∀ k : K, ∃ b : Fin (compactWidth n) → ℝ,
      RatVec b ∧ ∀ x, k.1 x = ∑ j, b j * compactFeat n x j := by
    intro k
    exact shallow_le_compactShallow n (hK k.1 k.2)
  choose head hheadRat hhead using hheads
  refine ⟨compiled n K a d head,rfl,rfl,?_,compiled_rational n K a d head ha hd hheadRat,
    compiled_zero n K a d head⟩
  intro x
  rw [compiled_eval n K a d head hhead x]
  exact (hexp x).symm

/-- A finite family of rational shallow preactivations and a rational linear
readout compile to the compact two-hidden-layer architecture. -/
theorem compile {N : ℕ} [NeZero N] (K : Finset (Point N → ℝ))
    (hK : ∀ f ∈ K, f ∈ shallow N)
    (hm : Maximum N ∈ shallow N ⊔
      Submodule.span ℚ
        ((fun f : Point N → ℝ => fun x => relu (f x)) ''
          (K : Set (Point N → ℝ)))) :
    ∃ net : Network N (firstWidth N) (K.card + 2),
      (∀ x, net.eval x = Maximum N x) ∧
        net.HasRationalWeights ∧ net.HasZeroBiases := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    obtain ⟨net₀,_,_,he,hr,hz⟩ := compile_fixed n K hK hm
    refine ⟨compactWidth_eq_firstWidth n ▸ net₀, ?_, ?_, ?_⟩
    · intro x
      rw [Network.cast_first_eval,he]
    · exact (Network.cast_first_props _ _).1 hr
    · exact (Network.cast_first_props _ _).2 hz

end

end MaxCaterpillar.Exponential
