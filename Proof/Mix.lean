import Proof.Gate
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks.Gain
open Quant
variable {n Q r N M u : ℕ} {A : Type}

/-- An ordered list of disjoint nonempty sets of picked coordinates. -/
def wins (B : A → Finset (Fin n)) (y : Pick n Q) (w : Fin r → A) : Prop :=
  (∀ i j, ∀ v ∈ B (w i), v ∈ B (w j) → i = j) ∧
  ∀ i, ∀ v ∈ B (w i), chosen y v

lemma orders [Fintype A] (B : A → Finset (Fin n)) (hb : ∀ a, (B a).Nonempty)
    (y : Pick n Q) :
    (r.factorial : ℝ) * ind (∃ w : Fin r → A, wins B y w) ≤
      ∑ w : Fin r → A, ind (wins B y w) := by
  by_cases h : ∃ w : Fin r → A, wins B y w
  · rw [show ind _ = 1 from if_pos h,mul_one]
    obtain ⟨w,hd,hc⟩ := h
    let f := fun σ : Equiv.Perm (Fin r) => w ∘ σ
    have hf : Function.Injective f := by
      intro σ τ e
      apply Equiv.ext
      intro i
      obtain ⟨v,hv⟩ := hb (w (σ i))
      exact hd _ _ _ hv (by rwa [← show w (σ i) = w (τ i) from congrFun e i])
    calc
      _ = ∑ _σ : Equiv.Perm (Fin r), (1:ℝ) := by simp [card_univ,Fintype.card_perm]
      _ = ∑ w' in univ.image f, ind (wins B y w') := by
        rw [sum_image (fun _ _ _ _ e => hf e)]
        apply sum_congr rfl
        intro σ _
        exact (if_pos (show wins B y (f σ) from ⟨fun i j v hi hj =>
          σ.injective (hd (σ i) (σ j) v hi hj),fun i => hc (σ i)⟩)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ind_pos _)
  · rw [show ind _ = 0 from if_neg h,mul_zero]
    exact sum_nonneg fun _ _ => ind_pos _

lemma listCost [NeZero Q] (B : A → Finset (Fin n)) (w : Fin r → A) :
    avg (fun y : Pick n Q => ind (wins B y w)) ≤
      ∏ i, (1/(Q:ℝ))^(B (w i)).card := by
  by_cases h : ∃ y : Pick n Q, wins B y w
  · obtain ⟨_,hd,_⟩ := h
    let S := univ.biUnion (B ∘ w)
    have hc : S.card = ∑ i, (B (w i)).card := by
      apply card_biUnion
      intro i _ j _ hne
      exact disjoint_left.mpr fun _ hv hv' => hne (hd i j _ hv hv')
    let e := Function.Embedding.subtype (· ∈ S)
    let z : ↥S → Fin Q := fun _ => 0
    let v := fun x : ↥S → Fin Q => if x = z then (1:ℝ) else 0
    refine le_trans (avg_mono (g := fun y : Pick n Q => v (y ∘ e)) ?_) ?_
    · intro y
      unfold ind
      split
      · next h =>
          apply le_of_eq
          symm
          apply if_pos
          funext i
          obtain ⟨l,_,hl⟩ := mem_biUnion.mp i.property
          exact Fin.ext (h.2 l _ hl)
      · dsimp only [v]; split <;> norm_num
    · refine le_of_eq ((avg_sub e v).trans ?_)
      rw [Finset.prod_pow_eq_pow_sum,← hc]
      have hS : Fintype.card ↥S = S.card := Fintype.card_coe _
      unfold avg
      rw [Fintype.card_fun,hS]
      simp [v,div_pow]
  · have hh : ∀ y : Pick n Q, ind (wins B y w) = 0 :=
      fun _ => if_neg (by intro hw; exact h ⟨_,hw⟩)
    simp only [hh,avg_const,prod_pow_eq_pow_sum]
    positivity

lemma lottery [Fintype A] [NeZero Q] (B : A → Finset (Fin n)) (hb : ∀ a, (B a).Nonempty)
    (hu : 0 < u) (budget : (4:ℝ)*u*(∑ a, (1/(Q:ℝ))^(B a).card) ≤ r) :
    avg (fun y : Pick n Q => ind (∃ w : Fin r → A, wins B y w)) ≤ (1/(u:ℝ))^r := by
  let c := fun a => (1/(Q:ℝ))^(B a).card
  have hf : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  apply le_of_mul_le_mul_left _ hf
  rw [← avg_mul]
  apply (avg_mono (fun y => orders B hb y)).trans
  rw [avg_swap (fun y (w : Fin r → A) => ind (wins B y w))]
  apply (sum_le_sum (s := univ) (fun (w : Fin r → A) _ => listCost (Q := Q) B w)).trans
  have he : (∑ w : Fin r → A, ∏ i, c (w i)) = (∑ a, c a)^r := by
    simpa using (Finset.prod_univ_sum (t := fun _ : Fin r => (univ : Finset A))
      (f := fun (_ : Fin r) a => c a)).symm
  change (∑ w : Fin r → A, ∏ i, c (w i)) ≤ _
  rw [he]
  change (4:ℝ)*u*(∑ a, c a) ≤ r at budget
  have cn : 0 ≤ ∑ a, c a := sum_nonneg fun _ _ => by dsimp only [c]; positivity
  have h := pow_le_pow_left (by positivity) budget r
  have hh : (r:ℝ)^r ≤ r.factorial * (4:ℝ)^r := by exact_mod_cast LightCount.factorial_bound r
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4^r by positivity)
  have := h.trans hh
  rw [mul_pow,mul_pow] at this
  linarith only [this]
lemma light [NeZero Q] (E : Graph n) (h : thinGraph E N M) (hu : 0 < u)
    (budget : 4*u*(2*N*Q + N*M) ≤ r*Q^2) :
    avg (fun y : Pick n Q => ind (matched E y r)) ≤ (1/(u:ℝ))^r := by
  obtain ⟨Z,F,hz,hf,cover⟩ := h
  let G := F.filter fun e => e.1 ≠ e.2
  let A := ↥Z ⊕ ↥G
  let B : A → Finset (Fin n) := Sum.elim (fun v => {v.val}) (fun e => {e.val.1,e.val.2})
  have hv (a : A) : (B a).Nonempty := by
    cases a with
    | inl v => exact ⟨v.val,mem_singleton_self _⟩
    | inr e => exact ⟨e.val.1,mem_insert_self _ _⟩
  apply le_trans _ (lottery (r := r) (Q := Q) B hv hu ?_)
  · apply avg_mono
    intro y
    by_cases hm : matched E y r
    · rw [show ind _ = 1 from if_pos hm]
      apply le_of_eq
      symm
      apply if_pos
      obtain ⟨g,hg⟩ := hm
      have ex (i) : ∃ a : A, ∀ v ∈ B a, ∃ d, g (i,d) = v := by
        have hn := g.injective.ne (show (i,false) ≠ (i,true) by simp)
        rcases cover _ _ hn (hg i).2.2 with h|h|h
        · exact ⟨Sum.inl ⟨_,h⟩,fun v hv => ⟨false,(mem_singleton.mp hv).symm⟩⟩
        · exact ⟨Sum.inl ⟨_,h⟩,fun v hv => ⟨true,(mem_singleton.mp hv).symm⟩⟩
        · refine ⟨Sum.inr ⟨_,mem_filter.mpr ⟨h,hn⟩⟩,fun v hv => ?_⟩
          rcases mem_insert.mp hv with e|e
          · exact ⟨false,e.symm⟩
          · exact ⟨true,(mem_singleton.mp e).symm⟩
      choose w hw using ex
      refine ⟨w,?_,?_⟩
      · intro i j v vi vj
        obtain ⟨d,h⟩ := hw i v vi
        obtain ⟨d',h'⟩ := hw j v vj
        exact congrArg Prod.fst (g.injective (h.trans h'.symm))
      · intro i v hv
        obtain ⟨d,rfl⟩ := hw i v hv
        cases d
        · exact (hg i).1
        · exact (hg i).2.1
    · rw [show ind _ = 0 from if_neg hm]
      exact ind_pos _
  · have eq (e : ↥G) : (B (Sum.inr e)).card = 2 := card_doubleton (mem_filter.mp e.property).2
    have eq' (v : ↥Z) : (B (Sum.inl v)).card = 1 := card_singleton _
    have qp := NeZero.pos Q
    rw [Fintype.sum_sum_type]
    simp only [eq,eq',sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,pow_one,div_pow,one_pow]
    have l : 4*u*(Z.card*Q + G.card) ≤ r*Q^2 :=
      (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ hz)
        ((card_filter_le _ _).trans hf))).trans budget
    have q : (Q:ℝ) ≠ 0 := by positivity
    have id : (Z.card:ℝ)*(1/Q) + (G.card:ℝ)*(1/(Q:ℝ)^2) =
        (Z.card*Q+G.card:ℝ)/(Q:ℝ)^2 := by field_simp; ring
    rw [id,← mul_div_assoc,div_le_iff (by positivity)]
    exact_mod_cast l

end Exchange.Counting.Blocks.Gain
