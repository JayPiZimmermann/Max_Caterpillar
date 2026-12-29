import MaxCaterpillar.Exponential.Lower.Peeling

/-! Charge each edge of a maximum matching for its two possible endpoints. -/
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open MaxWidth Exchange Finset BigOperators
open scoped Classical
noncomputable section
namespace MaxWidth.Fixed
variable {n a b : ℕ} {N : Fan n a b}

def q : ℝ := Real.sqrt (1/2)
lemma q0 : 0 ≤ q := Real.sqrt_nonneg _
lemma q2 : q^2 = 1/2 := Real.sq_sqrt (by norm_num)
lemma q1 : q ≤ 3/4 := by nlinarith only [q2]

def cost (N : Fan n a b) (k : Fin b) (U : Finset (Fin n)) (V : Space n) :=
  q^score U V * (3/4:ℝ)^size N k U

lemma pair_pay {d i j : ℕ} (h : 2*d+2 ≤ i+j) (hi : d ≤ i) (hj : d ≤ j) :
    q^i + q^j ≤ 2*q^d*(3/4) := by
  have sm {x y : ℕ} (hxy : x ≤ y) := pow_le_pow_of_le_one q0 (show q ≤ 1 by linarith [q1]) hxy
  have two : q^(d+2) = q^d*(1/2) := by rw [pow_add,q2]
  rcases eq_or_lt_of_le hi with rfl|a
  · linarith only [two,sm (show d+2 ≤ j by omega)]
  rcases eq_or_lt_of_le hj with rfl|b
  · linarith only [two,sm (show d+2 ≤ i by omega)]
  have s : q^(d+1) ≤ q^d*(3/4) := by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_left q1 (pow_nonneg q0 _)
  linarith only [s,sm (show d+1 ≤ i from a),sm (show d+1 ≤ j from b)]

lemma save (hz : ∀ i, ∑ j, N.A i j = 0)
    (hs : ∀ i, (rowSupport (N.A i)).card ≤ 2)
    (k : Fin b) (U : Finset (Fin n)) (V : Space n) :
    ∑ v in U, cost N k (U.erase v) (grow V (col N U v k)) ≤ U.card * cost N k U V := by
  let C := fun v => col N U v k
  let D := fun v => score (U.erase v) (grow V (C v))
  let f := fun v => cost N k (U.erase v) (grow V (C v))
  let w := cost N k U V
  have mono (v) : score U V ≤ D v := mono_score U V v (C v)
  have pay (v w : Fin n) (hv : v ∈ U) (hw : w ∈ U) (ne : v ≠ w)
      (edge : Edge N k v w) : f v + f w ≤ cost N k U V + cost N k U V := by
    have H := credit U V v (C v) (C w) (col_hidden _ _ _ _)
      (col_edge hz hs hw hv ne.symm (edge_swap hz ne edge))
    have J := credit U V w (C w) (C v) (col_hidden _ _ _ _) (col_edge hz hs hv hw ne edge)
    have h : 2*score U V+2 ≤ D v + D w := by
      dsimp only [D]
      by_cases a : C v ∈ V <;> by_cases b : C w ∈ V <;>
        simp only [a,b,if_true,if_false] at H J <;> linarith only [H,J]
    have up (x) : 3/4 * f x ≤ q^D x * (3/4:ℝ)^size N k U := by
      change 3/4 * (q^D x * (3/4:ℝ)^size N k (U.erase x)) ≤ _
      rw [mul_left_comm,← pow_succ]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (size_erase N k U x)) (pow_nonneg q0 _)
    have p := mul_le_mul_of_nonneg_right (pair_pay h (mono v) (mono w))
        (show 0 ≤ (3/4:ℝ)^size N k U by positivity)
    unfold cost
    linarith only [p,up v,up w]
  obtain ⟨r,g,I,e,H⟩ := best N k U
  let P := I ×ˢ (univ : Finset Bool)
  let A := P.image g
  have sub : A ⊆ U := by
    apply image_subset_iff.mpr
    rintro ⟨i,t⟩ ht
    have p := H i (mem_product.mp ht).1
    cases t
    · exact p.1
    · exact p.2.1
  have paired : ∑ v in A, f v ≤ ∑ _v in A, w := by
    dsimp only [A,P]
    rw [sum_image (fun _ _ _ _ h => g.injective h),sum_image (fun _ _ _ _ h => g.injective h),sum_product,sum_product]
    refine sum_le_sum fun i hi => ?_
    rw [Fintype.sum_bool,Fintype.sum_bool,add_comm]
    exact pay _ _ (H i hi).1 (H i hi).2.1
      (fun z => Bool.false_ne_true (congrArg Prod.snd (g.injective z))) (H i hi).2.2
  have rest : ∑ v in U \ A, f v ≤ ∑ _v in U \ A, w := by
    refine sum_le_sum fun v hv => ?_
    have miss (i) (hi : i ∈ I) (t) : g (i,t) ≠ v := fun eq =>
      (mem_sdiff.mp hv).2 (mem_image.mpr ⟨(i,t),mem_product.mpr ⟨hi,mem_univ _⟩,eq⟩)
    have keep : size N k U ≤ size N k (U.erase v) :=
      le_size N k ⟨r,g,I,e,fun i hi =>
        ⟨mem_erase.mpr ⟨miss i hi _,(H i hi).1⟩,
         mem_erase.mpr ⟨miss i hi _,(H i hi).2.1⟩,(H i hi).2.2⟩⟩
    exact mul_le_mul (pow_le_pow_of_le_one q0 (by linarith [q1]) (mono v))
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) keep) (by positivity) (pow_nonneg q0 _)
  have z := add_le_add rest paired
  rw [sum_sdiff sub,sum_sdiff sub,sum_const,nsmul_eq_mul] at z
  exact z

end MaxWidth.Fixed
