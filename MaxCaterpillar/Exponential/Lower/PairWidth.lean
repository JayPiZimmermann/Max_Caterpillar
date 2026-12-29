import MaxCaterpillar.Exponential.Lower.Progress
import MaxCaterpillar.Exponential.Lower.Cube

/-! A rank bound for pair supports. The greedy order works for all second
hidden neurons at once. The Boolean choices are made only after fixing it. -/
open MaxWidth Exchange MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open BigOperators Finset
open scoped Classical
noncomputable section
namespace MaxWidth.Fixed
variable {n a b r : ℕ} [NeZero n] {N : Fan n a b}
variable {I : Type} [Fintype I] [Nonempty I]

lemma finish (N : Fan n a b) (K : Finset (Fin b)) (V : Fin b → Space n)
    (F : Fin b → I → Point n) (hf : ∀ k, controlled (V k) (F k))
    (hc : ∀ i, ∃ k ∈ K, F k i = 0) : 1 ≤ ∑ k in K, cost N k ∅ (V k) := by
  let Z := fun k => univ.filter fun i => F k i = 0
  have le : Fintype.card I ≤ ∑ k in K, (Z k).card := by
    have s : (univ : Finset I) ⊆ K.biUnion Z := by
      intro i _
      obtain ⟨k,hk,e⟩ := hc i
      exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    simpa only [card_univ] using (card_le_of_subset s).trans (card_biUnion_le (t := Z))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card I by exact_mod_cast Fintype.card_pos)
  rw [mul_one,mul_sum]
  have lr : (Fintype.card I:ℝ) ≤ ∑ k in K, ((Z k).card:ℝ) := by exact_mod_cast le
  refine lr.trans (sum_le_sum fun k _ => ?_)
  have e : size N k ∅ = 0 := Nat.eq_zero_of_le_zero (size_le N k ∅)
  have p : (1/2:ℝ)^dim (V k) ≤ cost N k ∅ (V k) := by
    rw [cost,e,pow_zero,mul_one,← q2,← pow_mul]
    exact pow_le_pow_of_le_one q0 (by linarith [q1]) (Nat.sub_le _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg _))
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff (by positivity)]
  exact_mod_cast (show (Z k).card * 2^dim (V k) ≤ Fintype.card I from (hf k).2 0)

lemma account (he : ∀ x, N.eval x = Maximum n x) (hz : ∀ i, ∑ j, N.A i j = 0)
    (hs : ∀ i, (rowSupport (N.A i)).card ≤ 2)
    (T : Finset (Fin n)) (hr : 0 < r) (ht : T.card = 2*r+3)
    (U : Finset (Fin n)) (hu : U ⊆ univ \ T)
    {I : Type} [Fintype I] [Nonempty I] (X : I → Point n) (hx : ∀ i, flat N T U (X i))
    (V : Fin b → Space n) (hv : ∀ k, controlled (V k) (fun i => grad N T k (X i))) :
    1 ≤ ∑ k in eligible N T r, cost N k U (V k) := by
  induction U using Finset.strongInductionOn generalizing I V with
  | _ U ih =>
    by_cases empty : U = ∅
    · subst U
      exact finish N _ V (fun k i => grad N T k (X i)) hv
        (fun i => cover he hz hs hr ht (hx i))
    let W := fun v k => grow (V k) (col N U v k)
    obtain ⟨v,hvU,small⟩ := cheap U (card_pos.mpr (nonempty_iff_ne_empty.mpr empty))
      (eligible N T r) (fun v k => cost N k (U.erase v) (W v k)) (fun k => cost N k U (V k))
      1 (fun k _ => by rw [one_mul]; exact save hz hs k U (V k))
    rw [one_mul] at small
    have next (z : I × Bool) := peel (hx z.1) (fun _ h => (mem_sdiff.mp (hu h)).2) v hvU z.2
    choose Y hy dy using next
    have good (k) : controlled (W v k) (fun i => grad N T k (Y i)) := by
      simp_rw [fun i => dy i k]
      exact extend (hv k) (jumpAt N U v k)
    exact (ih (U.erase v) (erase_ssubset hvU) ((erase_subset _ _).trans hu) Y hy (W v) good).trans small

/-- At each top tie, the gates whose matching is large enough on that tie
must cover all choices of the lower coordinates. -/
lemma mass_tie (he : ∀ x, N.eval x = Maximum n x) (hz : ∀ i, ∑ j, N.A i j = 0)
    (hs : ∀ i, (rowSupport (N.A i)).card ≤ 2)
    (T : Finset (Fin n)) (hr : 0 < r) (ht : T.card = 2*r+3) :
    1 ≤ ∑ k in eligible N T r, (3/4:ℝ)^size N k Tᶜ := by
  obtain ⟨x,hx⟩ := start N T hz hs
  have H := account he hz hs T hr ht (univ \ T) (Subset.refl _) (fun _ : Unit => x)
    (fun _ => hx) (fun _ => ⊥) (fun k => ⟨by intros; simp, fun z => by simpa [dim] using
      (card_le_univ (univ.filter fun _ : Unit => grad N T k x = z))⟩)
  simpa [cost,score,dim,compl_eq_univ_sdiff] using H

/-- Adjust to an odd tie of size at least five. -/
lemma adjust (N : Fan n a b) (hn : 5 ≤ n) (T : Finset (Fin n)) :
    ∃ (A : Finset (Fin n)) (r : ℕ), 0 < r ∧ A.card = 2*r+3 ∧
      ∀ k ∈ eligible N A r, 2 * exponent N k T ≤ T.card + 10 + 2 * size N k Aᶜ := by
  by_cases h : 5 ≤ T.card
  · let r := (T.card-3)/2
    have H : 0 < r ∧ 2*r+3 ≤ T.card ∧ T.card ≤ 2*r+4 := by dsimp [r]; omega
    obtain ⟨A,sub,ha⟩ := exists_smaller_set T (2*r+3) H.2.1
    refine ⟨A,r,H.1,ha,fun k hk => ?_⟩
    have a := (mem_filter.mp hk).2.trans (size_mono N k sub)
    have c := size_mono N k (show Tᶜ ⊆ Aᶜ from compl_le_compl sub)
    have e : exponent N k T + size N k T = T.card + size N k Tᶜ :=
      Nat.sub_add_cancel ((size_le N k T).trans (Nat.le_add_right _ _))
    linarith only [e,a,c,H.2.2]
  obtain ⟨A,sub,_,ha⟩ := exists_intermediate_set (5-T.card)
    (by rw [card_univ,Fintype.card_fin]; omega) (subset_univ T)
  refine ⟨A,1,by decide,by omega,fun k _ => ?_⟩
  have sm := size_diff N k Tᶜ (A \ T)
  rw [show Tᶜ \ (A \ T) = Aᶜ by
    ext x; simp only [mem_sdiff,mem_compl]; have := @sub x; tauto,card_sdiff sub] at sm
  have e : exponent N k T ≤ T.card + size N k Tᶜ := Nat.sub_le _ _
  have s : A.card - T.card + T.card = 5 := by omega
  linarith only [s,e,sm]

lemma sum_lower (he : ∀ x, N.eval x = Maximum n x) (hz : ∀ i, ∑ j, N.A i j = 0)
    (hs : ∀ i, (rowSupport (N.A i)).card ≤ 2) (hn : 5 ≤ n) (T : Finset (Fin n)) :
    (3/4:ℝ)^5 * Real.sqrt (3/4)^T.card ≤ ∑ k, wt N k T := by
  obtain ⟨A,r,hr,ha,H⟩ := adjust N hn T
  have s := mass_tie he hz hs A hr ha
  have z : Real.sqrt (3/4)^2 = 3/4 := Real.sq_sqrt (by norm_num)
  apply le_trans (le_mul_of_one_le_right (by positivity) s)
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (eligible N A r))
    (fun k _ _ => show 0 ≤ wt N k T by unfold wt; positivity))
  apply sum_le_sum
  intro k hk
  let t := Real.sqrt (3/4)
  have p : 0 ≤ t := Real.sqrt_nonneg _
  have u : t ≤ 1 := by dsimp [t]; nlinarith only [z]
  have B := pow_le_pow_of_le_one p u (H k hk)
  rw [pow_add,pow_add,pow_mul,pow_mul,show t^2 = 3/4 from z,
    show t^10 = (3/4:ℝ)^5 by rw [show 10 = 2*5 by decide,pow_mul]; exact congrArg (· ^ (5:ℕ)) z,
    mul_comm (t^T.card)] at B
  exact B

/-- Sum over ties in two ways. The gates must supply at least
(3/4)^5 (1 + √(3/4))^n, while one gate supplies at most (7/4)^n. -/
theorem pair_bound (he : ∀ x, N.eval x = Maximum n x) (hz : ∀ i, ∑ j, N.A i j = 0)
    (hs : ∀ i, (rowSupport (N.A i)).card ≤ 2) (hn : 5 ≤ n) :
    (3/4:ℝ)^5 * ((4+2*Real.sqrt 3)/7)^n ≤ b := by
  have H := sum_le_sum (s := (univ : Finset (Finset (Fin n))))
    (fun T _ => sum_lower he hz hs hn T)
  have bin := binomial (Real.sqrt (3/4)) (univ : Finset (Fin n))
  rw [powerset_univ,card_univ,Fintype.card_fin] at bin
  rw [← mul_sum,bin,sum_comm] at H
  have u := H.trans (sum_le_sum (fun k _ => weight_sum N k))
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at u
  have h : (4+2*Real.sqrt 3)/7 = (1+Real.sqrt (3/4))/(7/4) := by
    rw [Real.sqrt_div (by norm_num),show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_sq_eq (by norm_num) (by norm_num)]; norm_num]
    ring
  rw [h,div_pow _ _ n,← mul_div_assoc,div_le_iff (by positivity)]
  exact u

end MaxWidth.Fixed
