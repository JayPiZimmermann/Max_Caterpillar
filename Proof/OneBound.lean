import Proof.Triple

/-! # A single local inequality for arbitrary first hidden widths -/
open Exchange Exchange.Counting.Perm.Strong.Density
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open BigOperators Finset Real
open scoped Classical
noncomputable section
namespace MaxWidth
variable {n a b m : ℕ} [NeZero n]

/-- Restrict to U and keep a list of supports, without changing either width. -/
private lemma localList (net : Network n a b) (he : ∀ x, net.eval x = Maximum n x)
    (U : Finset (Fin n)) (e : U.card = m) (hm : 4 ≤ m) [NeZero m] :
    ∃ (P : Network m a b) (l : ℕ) (R : Fin l → Finset (Fin m)),
      (∀ x, P.eval x = Maximum m x) ∧ Lists P R ∧ l ≤ supportCount net U + 1 := by
  let g := (Finset.equivFinOfCardEq e).symm
  let f := g.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  have ef : univ.map f = U := by
    ext i
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j,_,rfl⟩; exact (g j).property
    · intro hi
      exact ⟨g.symm ⟨i,hi⟩,mem_univ _,congrArg Subtype.val (g.apply_symm_apply ⟨i,hi⟩)⟩
  obtain ⟨P,hP,ht,hl⟩ := restrict_supports net he f hm
  let L := triples P ∪ large P
  refine ⟨P,L.card,listOf L,hP,?_,?_⟩
  · intro i hz h
    have H : rowSupport (P.W₁ i) ∈ L := by
      apply mem_union.mpr
      rcases eq_or_lt_of_le h with e|e
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _,e.symm,i,hz,rfl⟩)
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _,e,i,hz,rfl⟩)
    obtain ⟨j,hj⟩ := listed H
    exact ⟨j,hj.symm⟩
  · apply (card_union_le _ _).trans
    apply (Nat.add_le_add ht hl).trans
    rw [withinLabels,withinLabels,ef,← add_assoc]
    apply Nat.add_le_add_right
    have dis : Disjoint ((triples net).filter (· ⊆ U)) ((large net).filter (· ⊆ U)) := by
      apply disjoint_left.mpr
      intro R ht hl
      have t := (mem_filter.mp (mem_filter.mp ht).1).2.1
      have l := (mem_filter.mp (mem_filter.mp hl).1).2.1
      omega
    rw [← card_union_eq dis]
    apply card_le_of_subset
    intro R hr
    rcases mem_union.mp hr with hr|hr <;>
      obtain ⟨h,hs⟩ := mem_filter.mp hr <;>
      obtain ⟨c,w⟩ := (mem_filter.mp h).2 <;>
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega,w⟩,hs⟩

private lemma squarePrice {x M c y z : ℝ} (xp : 0 < x) (mp : 0 < M) (cp : 0 < c)
    (yp : 0 < y) (h : sqrt (x^3/M) * y / c < z) :
    x^3 < c^2 * M * (z/y)^2 := by
  have hh : sqrt (x^3/M) < c*(z/y) := by
    rw [← mul_div_assoc, lt_div_iff yp, mul_comm c]
    exact (div_lt_iff cp).mp h
  have H := mul_self_lt_mul_self (sqrt_nonneg _) hh
  rw [mul_self_sqrt (by positivity),← pow_two,mul_pow,div_lt_iff mp] at H
  convert H using 1
  ring

/-- The support law holds simultaneously on all coordinate subsets.
No sparsity or genericity assumptions are imposed on the network. -/
theorem supportLaw (net : Network n a b) (he : ∀ x, net.eval x = Maximum n x) :
    SupportLaw net := by
  intro U hm
  let m := U.card
  let s := supportCount net U
  haveI : NeZero m := ⟨by dsimp [m]; omega⟩
  have h : (4:ℝ) ≤ m := by exact_mod_cast hm
  have pos : (0:ℝ) < m := by linarith
  have lp : 0 < log (m:ℝ) := log_pos (by linarith)
  have floor : (m:ℝ)^2 ≤ 4*s+2*m := by exact_mod_cast supportFloor net he U
  obtain ⟨P,l,R,hP,hR,hl⟩ := localList net he U (m := m) rfl hm
  change (m:ℝ)^3 < 10000^2 * s * (log b / log m)^2
  by_cases small : (m:ℝ) < 2000
  · have H : 1/2 ≤ log b / log m := (le_div_iff lp).mpr (by
      linarith only [Uniform.linearLog h (linear_second_width P hP)])
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left (by norm_num : (0:ℝ) ≤ 1/2) H 2) (by positivity))
    have low : (m:ℝ)^2 ≤ 8*s := by
      nlinarith only [floor,mul_nonneg pos.le (sub_nonneg.mpr h)]
    linarith only [low,mul_lt_mul_of_pos_right small (pow_pos pos 2),Nat.cast_nonneg (α := ℝ) s]
  let M := max (l:ℝ) ((m:ℝ)^2)
  have mp : 0 < M := by dsimp [M]; positivity
  have pay (c : ℝ) (hc : 4995 ≤ c) (price : l ≤ m^2 ∨ 6000 ≤ c)
      (cost : c^2 * M ≤ 10000^2 * (s:ℝ)) :
      (m:ℝ)^3 < 10000^2 * s * (log b / log m)^2 :=
    (squarePrice pos mp (show 0 < c by linarith only [hc]) lp
      (logBoundList P hP R hR hm hc price)).trans_le
        (mul_le_mul_of_nonneg_right cost (sq_nonneg _))
  have low : 2000*(m:ℝ) ≤ (m:ℝ)^2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (le_of_not_gt small) pos.le
  rcases le_total l (m^2) with hL|hL
  · apply pay 4995 le_rfl (Or.inl hL)
    rw [show M = (m:ℝ)^2 from max_eq_right (by exact_mod_cast hL)]
    linarith only [floor,low,pos]
  · apply pay 6000 (by norm_num) (Or.inr le_rfl)
    rw [show M = (l:ℝ) from max_eq_left (by exact_mod_cast hL)]
    have hi : (l:ℝ) ≤ s+1 := by exact_mod_cast hl
    linarith only [hi,floor,low,small]

/-- The same theorem with the complete three-layer affine formula exposed. -/
theorem rawSupportLaw (A : Fin a → Fin n → ℝ) (u : Fin a → ℝ)
    (B : Fin b → Fin a → ℝ) (v w : Fin b → ℝ) (d : ℝ)
    (h : ∀ x : Fin n → ℝ, ∃ i, (∀ j, x j ≤ x i) ∧
       (∑ k, w k * max 0 ((∑ j, B k j * max 0 ((∑ t, A j t * x t) + u j)) + v k)) + d = x i)
    (U : Finset (Fin n)) (hm : 4 ≤ U.card) :
    let S := univ.filter fun R : Finset (Fin n) => 0 < R.card ∧
      ∃ j, (∑ i, A j i) = 0 ∧ (univ.filter fun i => A j i ≠ 0) = R
    (U.card:ℝ)^3 < 10000^2 * (S.filter (· ⊆ U)).card * (log b / log U.card)^2 := by
  let net : Network n a b := ⟨A,u,B,v,w,d⟩
  have he : ∀ x, net.eval x = Maximum n x := by
    intro x
    obtain ⟨i,hi,hw⟩ := h x
    exact hw.trans (le_antisymm (Finset.le_sup' x (Finset.mem_univ i))
      (Finset.sup'_le _ _ (fun j _ => hi j)))
  intro S
  have E : supports net = S := by
    ext R
    simp only [supports,S,mem_filter,mem_univ,true_and]
    rfl
  rw [← E]
  exact supportLaw net he U hm

end MaxWidth
