import Proof.MaxWidth.Blocks

/-! # Dense graphs hit many lower colours -/

section
open Finset BigOperators
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks
def subEdges {n : ℕ} (F : Finset (Fin n × Fin n)) : Graph n := fun i j => (i,j) ∈ F
def incident {n : ℕ} (F : Finset (Fin n × Fin n)) (v : Fin n) :=
  F.filter fun e => e.1 = v ∨ e.2 = v
def wt {n M : ℕ} (E : Graph n) (z : ℝ) (x : Dye n M) := z ^ hits E x
end Exchange.Counting.Blocks
end
end

section
open Finset BigOperators
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks
variable {n k : ℕ}

theorem incident_sum (F : Finset (Fin n × Fin n)) (Z : Finset (Fin n)) :
    (∑ v in Z, (incident F v).card) ≤ 2 * F.card := by
  calc
    _ = ∑ v in Z, ∑ e in F, if e.1 = v ∨ e.2 = v then (1:ℕ) else 0 := by
      simp only [sum_boole, Nat.cast_id, incident]
    _ ≤ ∑ _e in F, (2:ℕ) := by
      rw [sum_comm]
      apply sum_le_sum
      intro e _
      rw [sum_boole, Nat.cast_id]
      have h : (Z.filter fun v => e.1 = v ∨ e.2 = v) ⊆ {e.1,e.2} := by
        intro v hv
        simpa [eq_comm] using (mem_filter.mp hv).2
      exact (card_le_of_subset h).trans ((card_insert_le _ _).trans (by simp))
    _ = _ := by simp [mul_comm]

theorem dense_subgraph (hk : 0 < k) (E : Graph n) (h : ¬light E k) :
    ∃ F : Finset (Fin n × Fin n), (∀ e ∈ F, e.1 ≠ e.2 ∧ E e.1 e.2) ∧
      F.card = k^23 ∧ ∀ v, (incident F v).card ≤ k^13 := by
  let ok := fun F : Finset (Fin n × Fin n) =>
    (∀ e ∈ F, e.1 ≠ e.2 ∧ E e.1 e.2) ∧ F.card ≤ k^23 ∧
      ∀ v, (incident F v).card ≤ k^13
  have hex : (univ.filter ok).Nonempty := ⟨∅, by simp [ok, incident]⟩
  obtain ⟨F, hF, hmax⟩ := exists_max_image _ card hex
  obtain ⟨hf, hc, hd⟩ := (mem_filter.mp hF).2
  refine ⟨F, hf, hc.antisymm ?_, hd⟩
  by_contra hl
  have hlt := lt_of_not_ge hl
  let Z := univ.filter fun v => k^13 ≤ (incident F v).card
  apply h
  refine ⟨Z, F, ?_, hc, ?_⟩
  · apply le_of_mul_le_mul_right _ (pow_pos hk 13)
    calc
      _ = ∑ _v in Z, k^13 := by simp
      _ ≤ ∑ v in Z, (incident F v).card := sum_le_sum fun v hv => (mem_filter.mp hv).2
      _ ≤ 2 * F.card := incident_sum F Z
      _ ≤ 2 * k^23 := Nat.mul_le_mul_left _ hc
      _ = _ := by rw [mul_assoc, ← pow_add]
  · intro i j hij he
    by_cases hi : i ∈ Z
    · exact Or.inl hi
    by_cases hj : j ∈ Z
    · exact Or.inr (Or.inl hj)
    right
    right
    by_contra hm
    have hh : ok (insert (i,j) F) := by
      refine ⟨?_, (card_insert_le _ _).trans hlt, ?_⟩
      · intro e hmem
        rcases mem_insert.mp hmem with rfl | hmem
        · exact ⟨hij, he⟩
        exact hf e hmem
      · intro v
        unfold incident
        rw [filter_insert]
        split
        · next hv =>
            have hv' : v ∉ Z := by
              change i = v ∨ j = v at hv
              rcases hv with rfl | rfl
              exact hi
              exact hj
            exact (card_insert_le _ _).trans (lt_of_not_ge fun hge =>
              hv' (mem_filter.mpr ⟨mem_univ _, hge⟩))
        · exact hd v
    have hb := hmax _ (mem_filter.mpr ⟨mem_univ _, hh⟩)
    rw [card_insert_of_not_mem hm] at hb
    exact (Nat.not_succ_le_self _) hb

end Exchange.Counting.Blocks
end
end

section
open Finset BigOperators
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks
variable {n k : ℕ}

theorem power_growth (z d : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) (hd : 0 ≤ d) (m : ℕ) :
    z^m + d * ((m:ℝ) * z^m) ≤ (z+d)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', Nat.cast_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (add_nonneg hz hd))
    have h₁ := mul_nonneg (mul_nonneg hd (pow_nonneg hz m)) (sub_nonneg.mpr hu)
    have h₂ : 0 ≤ d^2 * (m:ℝ) * z^m := by positivity
    linarith only [h₁, h₂]

theorem steps_growth (W : ℝ → ℝ) (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (step : ∀ z, 1/2 ≤ z → z ≤ 1 → c * W z ≤ W (z+d))
    (m : ℕ) (hm : 1/2 + m*d ≤ 1) :
    c^m * W (1/2) ≤ W (1/2 + m*d) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc] at hm ⊢
    rw [pow_succ, mul_assoc]
    have h : 1/2 + m*d ≤ 1 := by linarith
    exact (mul_le_mul_of_nonneg_left (ih h) hc).trans
      (step _ (le_add_of_nonneg_right (by positivity)) h)

def mass {M : ℕ} (E : Graph n) (z : ℝ) := ∑ x : Dye n M, wt E z x

theorem mass_gain (m : ℕ) (hm : 0 < m) (E : Graph n)
    (hw : ∀ z : ℝ, 1/2 ≤ z → z ≤ 1 →
      (k:ℝ)^9 / 32768 * mass (M := k^14) E z ≤
        ∑ x : Dye n (k^14), (hits E x : ℝ) * wt E z x) :
    (1 + (k:ℝ)^9 / (65536 * m))^m * mass (M := k^14) E (1/2) ≤
      mass (M := k^14) E 1 := by
  let d : ℝ := 1 / (2 * m)
  let c : ℝ := 1 + (k:ℝ)^9 / (65536 * m)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let W := mass (M := k^14) E
  have step : ∀ z, 1/2 ≤ z → z ≤ 1 → c * W z ≤ W (z+d) := by
    intro z hz hu
    have hz0 : 0 ≤ z := by linarith
    have he : c = 1 + d * ((k:ℝ)^9 / 32768) := by
      dsimp [d,c]
      field_simp
      ring
    rw [he, add_mul, one_mul, mul_assoc]
    apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (hw z hz hu) hd) _)
    dsimp [W,mass]
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x _ => power_growth z d hz0 hu hd (hits E x)
  have he : (1:ℝ)/2 + m*d = 1 := by
    dsimp [d]
    field_simp
    ring
  have h := steps_growth W c d hc hd step _ he.le
  rw [he] at h
  exact h

theorem mass_decay (hk : 2^80 ≤ k) (E : Graph n)
    (hw : ∀ z : ℝ, 1/2 ≤ z → z ≤ 1 →
      (k:ℝ)^9 / 32768 * mass (M := k^14) E z ≤
        ∑ x : Dye n (k^14), (hits E x : ℝ) * wt E z x) :
    (k:ℝ)^(k^8) * mass (M := k^14) E (1/2) ≤ mass (M := k^14) E 1 := by
  have hk' : (2:ℝ)^80 ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  let c : ℝ := (k:ℝ) / 131072
  have h := mass_gain (2*k^8) (by positivity) E hw
  rw [pow_mul] at h
  have he : (k:ℝ)^9 / (65536 * ((2*k^8:ℕ):ℝ)) = c := by
    dsimp [c]
    push_cast
    field_simp
    ring
  rw [he] at h
  have hn : 0 ≤ mass (M := k^14) E (1/2) :=
    sum_nonneg fun x _ => pow_nonneg (by norm_num) _
  have hsq : (k:ℝ) ≤ (1+c)^2 := by
    dsimp [c]
    have hb : (131072:ℝ)^2 ≤ k := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hb hk0.le, hk0]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left hk0.le hsq _) hn).trans h

end Exchange.Counting.Blocks
end
end

section
open Finset BigOperators
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks
variable {n k : ℕ}

theorem hits_subEdges {M : ℕ} (E : Graph n) (F : Finset (Fin n × Fin n))
    (hf : ∀ e ∈ F, E e.1 e.2) (x : Dye n M) :
    hits (subEdges F) x ≤ hits E x := by
  apply card_le_of_subset
  intro j hj
  obtain ⟨hu, a, b, hab, he, ha, hb⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hu, a, b, hab, hf (a,b) he, ha, hb⟩

theorem avg_of_mass (hk0 : 0 < k) (E : Graph n) (F : Finset (Fin n × Fin n))
    (hf : ∀ e ∈ F, E e.1 e.2) {A : ℝ} (ha : 0 < A)
    (hmass : A * mass (M := k^14) (subEdges F) (1/2) ≤ mass (M := k^14) (subEdges F) 1) :
    avg (fun x : Dye n (k^14) => (1/2:ℝ)^(hits E x)) ≤ 1 / A := by
  have he : mass (M := k^14) (subEdges F) 1 = Fintype.card (Dye n (k^14)) := by
    simp only [mass, wt, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ]
  rw [he] at hmass
  haveI : NeZero (64*k^14) := ⟨by positivity⟩
  have hp : (0:ℝ) < Fintype.card (Dye n (k^14)) := by
    exact_mod_cast Fintype.card_pos
  unfold avg
  rw [div_le_div_iff hp (by positivity), one_mul, mul_comm]
  apply le_trans _ hmass
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum fun x _ => pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (hits_subEdges E F hf x)

theorem dense_of_weighted (hk : 2^80 ≤ k) (E : Graph n) (h : ¬light E k)
    (hw : ∀ F : Finset (Fin n × Fin n), (∀ e ∈ F, e.1 ≠ e.2) → F.card = k^23 →
      (∀ v, (incident F v).card ≤ k^13) → ∀ z : ℝ, 1/2 ≤ z → z ≤ 1 →
      (k:ℝ)^9 / 32768 * (∑ x : Dye n (k^14), wt (subEdges F) z x) ≤
        ∑ x : Dye n (k^14), (hits (subEdges F) x : ℝ) * wt (subEdges F) z x) :
    avg (fun x : Dye n (k^14) => (1/2:ℝ)^(hits E x)) ≤ (1/(k:ℝ))^(k^8) := by
  have hk0 : 0 < k := lt_of_lt_of_le (by norm_num) hk
  obtain ⟨F, hf, hc, hd⟩ := dense_subgraph hk0 E h
  have hmass := mass_decay hk (subEdges F) (hw F (fun e he => (hf e he).1) hc hd)
  rw [div_pow, one_pow]
  exact avg_of_mass hk0 E F (fun e he => (hf e he).2) (by positivity) hmass

theorem dense_steps_of_weighted (m : ℕ) (hm : 0 < m) (hk : 2^80 ≤ k) (E : Graph n) (h : ¬light E k)
    (hw : ∀ F : Finset (Fin n × Fin n), (∀ e ∈ F, e.1 ≠ e.2) → F.card = k^23 →
      (∀ v, (incident F v).card ≤ k^13) → ∀ z : ℝ, 1/2 ≤ z → z ≤ 1 →
      (k:ℝ)^9 / 32768 * (∑ x : Dye n (k^14), wt (subEdges F) z x) ≤
        ∑ x : Dye n (k^14), (hits (subEdges F) x : ℝ) * wt (subEdges F) z x) :
    avg (fun x : Dye n (k^14) => (1/2:ℝ)^(hits E x)) ≤ 1 / (1 + (k:ℝ)^9 / (65536 * m))^m := by
  have hk0 : 0 < k := lt_of_lt_of_le (by norm_num) hk
  obtain ⟨F, hf, hc, hd⟩ := dense_subgraph hk0 E h
  have hmass := mass_gain m hm (subEdges F) (hw F (fun e he => (hf e he).1) hc hd)
  exact avg_of_mass hk0 E F (fun e he => (hf e he).2) (by positivity) hmass

end Exchange.Counting.Blocks
end
end

section
open Finset BigOperators
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks
variable {n M : ℕ}

private def clearAt (a : Fin n) (x : Dye n M) (t : Fin (63*M)) : Dye n M :=
  fun i => if i = a then ⟨M + t.val, by
    calc
      M + t.val < M + 63*M := Nat.add_lt_add_left t.isLt _
      _ = 64*M := by ring⟩ else x i

private theorem clear_lower (a : Fin n) (x : Dye n M) (t : Fin (63*M))
    (j : Fin M) (i : Fin n) (h : lower (clearAt a x t) j i) : lower x j i := by
  by_cases hi : i = a
  · simp [lower, clearAt, hi] at h
    exact False.elim ((Nat.not_le_of_lt j.isLt) (h ▸ Nat.le_add_right M t.val))
  · simpa [lower, clearAt, hi] using h

/-- Charging a prescribed colour while retaining any event stable under clearing. -/
theorem tilt_inactive (hM : 0 < M) (E : Graph n) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (j : Fin M) (a : Fin n) (P : Dye n M → Prop)
    (hp : ∀ x y, P x → (∀ i, i ≠ a → y i = x i) → P y) :
    (∑ x : Dye n M in univ.filter (fun x => lower x j a ∧ P x), wt E z x) ≤
      (∑ x : Dye n M in univ.filter (fun x => P x ∧ ¬ ∃ l, lower x l a), wt E z x) / (63 * (M:ℝ)) := by
  let S := univ.filter (fun x : Dye n M => lower x j a ∧ P x)
  let T := S ×ˢ (univ : Finset (Fin (63*M)))
  let f : Dye n M × Fin (63*M) → Dye n M := fun p => clearAt a p.1 p.2
  have inj : ∀ p ∈ T, ∀ q ∈ T, f p = f q → p = q := by
    rintro ⟨x,t⟩ hx ⟨y,u⟩ hy he
    have H : ∀ i, clearAt a x t i = clearAt a y u i := congrFun he
    apply Prod.ext
    · change x = y
      funext i
      by_cases hi : i = a
      · subst i
        exact Fin.ext (((mem_filter.mp (mem_product.mp hx).1).2.1).trans
          ((mem_filter.mp (mem_product.mp hy).1).2.1).symm)
      · simpa [clearAt, hi] using H i
    · apply Fin.ext
      have hh := congrArg Fin.val (H a)
      simpa [clearAt] using hh
  have sub : T.image f ⊆ univ.filter (fun x => P x ∧ ¬ ∃ l, lower x l a) := by
    intro y hy
    obtain ⟨⟨x,t⟩,hx,rfl⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · exact hp x _ (mem_filter.mp (mem_product.mp hx).1).2.2
        (by intro i hi; simp [f, clearAt, hi])
    · rintro ⟨l,hl⟩
      simp [lower, f, clearAt] at hl
      exact (Nat.not_le_of_lt l.isLt) (hl ▸ Nat.le_add_right M t.val)
  apply (le_div_iff (by positivity : 0 < 63 * (M:ℝ))).mpr
  calc
    _ = ∑ p in T, wt E z p.1 := by
      dsimp only [T]
      rw [sum_product, sum_mul]
      simp [S, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p in T, wt E z (f p) := by
      apply sum_le_sum
      intro p _
      apply pow_le_pow_of_le_one hz hz'
      apply Finset.card_le_of_subset
      intro l hl
      obtain ⟨hl',b,c,hbc,he,hb,hc⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨hl',b,c,hbc,he,clear_lower a p.1 p.2 l b hb,
        clear_lower a p.1 p.2 l c hc⟩
    _ = ∑ y in T.image f, wt E z y := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => pow_nonneg hz _)

theorem tilt_cond (hM : 0 < M) (E : Graph n) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (j : Fin M) (a : Fin n) (P : Dye n M → Prop)
    (hp : ∀ x y, P x → (∀ i, i ≠ a → y i = x i) → P y) :
    (∑ x : Dye n M in univ.filter (fun x => lower x j a ∧ P x), wt E z x) ≤
      (∑ x : Dye n M in univ.filter P, wt E z x) / (63 * (M:ℝ)) := by
  refine (tilt_inactive hM E z hz hz' j a P hp).trans
    (div_le_div_of_le (by positivity) ?_)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => pow_nonneg hz _)
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩

theorem tilt_one (hM : 0 < M) (E : Graph n) (z : ℝ) (hz : 1/2 ≤ z) (hz' : z ≤ 1)
    (j : Fin M) (a : Fin n) :
    (∑ x : Dye n M in univ.filter (fun x => lower x j a), wt E z x) ≤
      (∑ x : Dye n M, wt E z x) / (63 * (M:ℝ)) := by
  simpa using tilt_cond hM E z (by linarith) hz' j a (fun _ => True)
    (fun _ _ _ _ => trivial)

theorem tilt_two (hM : 0 < M) (E : Graph n) (z : ℝ) (hz : 1/2 ≤ z) (hz' : z ≤ 1)
    (j : Fin M) (a b : Fin n) (hab : a ≠ b) :
    (∑ x : Dye n M in univ.filter (fun x => lower x j a ∧ lower x j b), wt E z x) ≤
      (∑ x : Dye n M, wt E z x) / (63 * (M:ℝ))^2 := by
  rw [sq, ← div_div]
  refine (tilt_cond hM E z (by linarith) hz' j a (fun x => lower x j b) ?_).trans
    (div_le_div_of_le (by positivity) (tilt_one hM E z hz hz' j b))
  intro x y hx he
  unfold lower
  rw [he b hab.symm]
  exact hx

theorem tilt_active_sharp (hM : 0 < M) (E : Graph n) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (a : Fin n) :
    (∑ x : Dye n M in univ.filter (fun x => ∃ j, lower x j a), wt E z x) ≤
      (∑ x : Dye n M, wt E z x) / 64 := by
  have hn : ∀ x : Dye n M, 0 ≤ wt E z x := fun _ => pow_nonneg (by linarith) _
  let A := fun x : Dye n M => ∃ j, lower x j a
  let I := univ.filter (fun x => ¬ A x)
  suffices h : (∑ x in univ.filter A, wt E z x) ≤ (∑ x in I, wt E z x) / 63 by
    have eq := sum_filter_add_sum_filter_not univ A (wt E z)
    change (∑ x in univ.filter A, wt E z x) + (∑ x in I, wt E z x) = _ at eq
    change (∑ x in univ.filter A, wt E z x) ≤ _
    linarith
  calc
    _ ≤ ∑ j : Fin M, ∑ x : Dye n M in univ.filter (fun x => lower x j a), wt E z x := by
      simp only [sum_filter]
      rw [sum_comm (s := (univ : Finset (Fin M)))]
      apply sum_le_sum
      intro x _
      have h : ∀ j ∈ (univ : Finset (Fin M)), 0 ≤ if lower x j a then wt E z x else 0 :=
        fun _ _ => ite_nonneg (hn x) le_rfl
      split_ifs with hx
      · obtain ⟨j,hj⟩ := hx
        simpa [hj] using single_le_sum h (mem_univ j)
      · exact sum_nonneg h
    _ ≤ ∑ _j : Fin M, (∑ x in I, wt E z x) / (63 * (M:ℝ)) :=
      sum_le_sum fun j _ => by
        simpa [I,A] using tilt_inactive hM E z hz hz' j a (fun _ => True)
          (fun _ _ _ _ => trivial)
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring

theorem tilt_active (hM : 0 < M) (E : Graph n) (z : ℝ) (hz : 1/2 ≤ z) (hz' : z ≤ 1)
    (a : Fin n) :
    (∑ x : Dye n M in univ.filter (fun x => ∃ j, lower x j a), wt E z x) ≤
      (∑ x : Dye n M, wt E z x) / 63 := by
  apply (tilt_active_sharp hM E z (by linarith) hz' a).trans
  exact div_le_div_of_le_left (sum_nonneg fun _ _ => pow_nonneg (by linarith) _)
    (by norm_num) (by norm_num)

end Exchange.Counting.Blocks
end
end

section
open Finset BigOperators
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks.Insertion

variable {n M : ℕ} (F : Finset (Fin n × Fin n)) (z : ℝ)
  (e : Fin n × Fin n) (j : Fin M)

def monoEdge (x : Dye n M) := lower x j e.1 ∧ lower x j e.2
def uniqueAt (x : Dye n M) := monoEdge e j x ∧
  ∀ f ∈ F, monoEdge f j x → f = e ∨ f = e.swap
def clearAt (a : Fin n) (x : Dye n M) :=
  ∀ f ∈ incident F a, ¬ lower x j f.1 ∧ ¬ lower x j f.2
def ready (x : Dye n M) :=
  (¬ ∃ l, lower x l e.1) ∧ (¬ ∃ l, lower x l e.2) ∧
  clearAt F j e.1 x ∧ clearAt F j e.2 x ∧ ∀ f ∈ F, ¬ monoEdge f j x

def paint (x : Dye n M) : Dye n M := fun i =>
  if i = e.1 ∨ i = e.2 then ⟨j.val, lt_of_lt_of_le j.isLt
    (Nat.le_mul_of_pos_left (by decide))⟩ else x i

theorem paint_unique (hf : ∀ f ∈ F, f.1 ≠ f.2) {x : Dye n M}
    (h : ready F e j x) : uniqueAt F e j (paint e j x) := by
  refine ⟨by simp [monoEdge, lower, paint], ?_⟩
  intro f hF hm
  have hc : ¬ lower x j f.1 ∧ ¬ lower x j f.2 := by
    by_cases ha : f.1 = e.1 ∨ f.2 = e.1
    · exact h.2.2.1 f (mem_filter.mpr ⟨hF, ha⟩)
    by_cases hb : f.1 = e.2 ∨ f.2 = e.2
    · exact h.2.2.2.1 f (mem_filter.mpr ⟨hF, hb⟩)
    exact (h.2.2.2.2 f hF (by
      simpa [monoEdge, lower, paint, not_or.mp ha |>.1, not_or.mp ha |>.2,
        not_or.mp hb |>.1, not_or.mp hb |>.2] using hm)).elim
  have hp (i) (hi : lower (paint e j x) j i) (hn : ¬ lower x j i) :
      i = e.1 ∨ i = e.2 := by
    by_contra hh
    exact hn (by simpa only [lower, paint, if_neg hh] using hi)
  rcases hp _ hm.1 hc.1 with a|a <;> rcases hp _ hm.2 hc.2 with b|b
  · exact (hf f hF (a.trans b.symm)).elim
  · exact Or.inl (Prod.ext a b)
  · exact Or.inr (Prod.ext a b)
  · exact (hf f hF (a.trans b.symm)).elim

theorem paint_hits (he : e ∈ F) (hne : e.1 ≠ e.2) {x : Dye n M}
    (h : ready F e j x) : hits (subEdges F) (paint e j x) = hits (subEdges F) x + 1 := by
  let S (y : Dye n M) := univ.filter fun l =>
    ∃ a b, a ≠ b ∧ subEdges F a b ∧ lower y l a ∧ lower y l b
  have hj : j ∉ S x := by
    intro hj
    obtain ⟨a,b,_,hab,ha,hb⟩ := (mem_filter.mp hj).2
    exact h.2.2.2.2 (a,b) hab ⟨ha,hb⟩
  have hs : S (paint e j x) = insert j (S x) := by
    ext l
    by_cases hl : l = j
    · subst l
      exact iff_of_true (mem_filter.mpr ⟨mem_univ _, e.1,e.2,hne,he,
        by simp [lower, paint]⟩) (mem_insert_self _ _)
    have eq (a) : lower (paint e j x) l a ↔ lower x l a := by
      by_cases ha : a = e.1 ∨ a = e.2
      · have hn : ¬ lower x l a := by
          rcases ha with rfl|rfl
          · exact fun H => h.1 ⟨l,H⟩
          · exact fun H => h.2.1 ⟨l,H⟩
        rw [iff_false_intro hn]
        simp only [lower, paint, if_pos ha, iff_false]
        exact fun H => hl (Fin.ext H.symm)
      simp only [lower, paint, if_neg ha]
    simp only [mem_insert, hl, false_or, S, mem_filter, eq]
  change (S _).card = (S x).card + 1
  rw [hs, card_insert_of_not_mem hj]

def mass (P : Dye n M → Prop) := ∑ x in univ.filter P, wt (subEdges F) z x

theorem transfer (hf : ∀ f ∈ F, f.1 ≠ f.2) (he : e ∈ F) (hz : 1/2 ≤ z) :
    mass F z (ready F e j) ≤ 2 * (64 * (M:ℝ))^2 * mass F z (uniqueAt F e j) := by
  let A := univ.filter (ready F e j)
  let B := univ.filter (uniqueAt F e j)
  let C := (univ : Finset (Fin (64*M) × Fin (64*M)))
  let g (x : Dye n M) := (paint e j x, (x e.1, x e.2))
  let w (p : Dye n M × Fin (64*M) × Fin (64*M)) := 2 * wt (subEdges F) z p.1
  have inj : Set.InjOn g ↑A := by
    intro x _ y _ h
    obtain ⟨hp,ha,hb⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    funext i
    by_cases hi : i = e.1 ∨ i = e.2
    · rcases hi with rfl|rfl
      · exact ha
      · exact hb
    simpa only [paint, if_neg hi] using congrFun hp i
  have sub : A.image g ⊆ B ×ˢ C := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, paint_unique F e j hf
      (mem_filter.mp hx).2⟩, mem_univ _⟩
  have h0 : 0 ≤ z := by linarith
  calc
    _ ≤ ∑ x in A, w (g x) := by
      apply sum_le_sum
      intro x hx
      change z ^ hits (subEdges F) x ≤ 2 * z ^ hits (subEdges F) (paint e j x)
      rw [paint_hits F e j he (hf e he) (mem_filter.mp hx).2, pow_succ]
      nlinarith [mul_nonneg (pow_nonneg h0 (hits (subEdges F) x)) (sub_nonneg.mpr hz)]
    _ = ∑ p in A.image g, w p := (sum_image inj).symm
    _ ≤ ∑ p in B ×ˢ C, w p := sum_le_sum_of_subset_of_nonneg sub
      (fun p _ _ => mul_nonneg (by norm_num) (pow_nonneg h0 _))
    _ = _ := by
      rw [sum_product]
      simp only [w, C, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, ← mul_sum, Nat.cast_mul, Nat.cast_ofNat]
      unfold mass
      ring

end Exchange.Counting.Blocks.Insertion
end
end

section
open Finset BigOperators
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks.Insertion

variable {n M : ℕ} (F : Finset (Fin n × Fin n)) (z : ℝ)
  (e : Fin n × Fin n) (j : Fin M)
def total (M : ℕ) := ∑ x : Dye n M, wt (subEdges F) z x

theorem mass_split (hz : 1/2 ≤ z) (P Q R : Dye n M → Prop) (h : ∀ x, P x → Q x ∨ R x) :
    mass F z P ≤ mass F z Q + mass F z R := by
  unfold mass
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hn : 0 ≤ wt (subEdges F) z x := pow_nonneg (by linarith) _
  by_cases hp : P x
  · rcases h x hp with hq|hr
    · simp [hp,hq]; split <;> simp [hn]
    · simp [hp,hr]; split <;> simp [hn]
  simp only [if_neg hp]
  exact add_nonneg (by split <;> simp [hn]) (by split <;> simp [hn])

theorem mass_union (hz : 1/2 ≤ z) {α : Type} (S : Finset α) (P : Dye n M → Prop)
    (Q : α → Dye n M → Prop) (h : ∀ x, P x → ∃ i ∈ S, Q i x)
    (c : ℝ) (hc : ∀ i ∈ S, mass F z (Q i) ≤ c) :
    mass F z P ≤ S.card * c := by
  classical
  calc
    _ ≤ ∑ x : Dye n M, ∑ i in S, if Q i x then wt (subEdges F) z x else 0 := by
      unfold mass
      rw [sum_filter]
      apply sum_le_sum
      intro x _
      have hn : 0 ≤ wt (subEdges F) z x := pow_nonneg (by linarith) _
      have hnn : ∀ i ∈ S, 0 ≤ if Q i x then wt (subEdges F) z x else 0 :=
        fun i _ => by split <;> simp [hn]
      split
      · next hp =>
          obtain ⟨i,hi,hh⟩ := h x hp
          simpa only [if_pos hh] using single_le_sum hnn hi
      exact sum_nonneg hnn
    _ = ∑ i in S, mass F z (Q i) := by
      rw [sum_comm]
      simp only [mass, sum_filter]
    _ ≤ ∑ _i in S, c := sum_le_sum hc
    _ = _ := by simp

theorem mass_and (hz : 1/2 ≤ z) (P Q : Dye n M → Prop) :
    mass F z (fun x => ¬ (P x ∧ Q x)) ≤
      mass F z (fun x => ¬ P x) + mass F z (fun x => ¬ Q x) := by
  apply mass_split F z hz
  intro x h
  exact or_iff_not_imp_left.mpr fun hp hq => h ⟨not_not.mp hp,hq⟩

end Exchange.Counting.Blocks.Insertion
end
end

section
open Finset BigOperators
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks.Insertion

variable {n M : ℕ} (F : Finset (Fin n × Fin n)) (z : ℝ)
  (e : Fin n × Fin n) (j : Fin M)

theorem ready_mass (hM : 0 < M) (hf : ∀ f ∈ F, f.1 ≠ f.2)
    (hc : F.card ≤ M^2) (hd : ∀ v, (incident F v).card ≤ M)
    (hz : 1/2 ≤ z) (hz' : z ≤ 1) :
    total F z M / 2 ≤ mass F z (ready F e j) := by
  let W := total F z M
  have hw : 0 ≤ W := sum_nonneg fun _ _ => pow_nonneg (by linarith) _
  have ha (a : Fin n) :
      mass F z (fun x : Dye n M => ¬ ¬ ∃ l, lower x l a) ≤ W / 63 := by
    simp only [not_not]
    unfold mass
    convert tilt_active hM (subEdges F) z hz hz' a using 3
  have hb (a : Fin n) : mass F z (fun x => ¬ clearAt F j a x) ≤ 2 * W / 63 := by
    refine (mass_union F z hz (incident F a) _
      (fun f x => lower x j f.1 ∨ lower x j f.2) ?_
      (W / (63 * M) + W / (63 * M)) ?_).trans ?_
    · intro x hx
      unfold clearAt at hx
      push_neg at hx
      obtain ⟨f,hf,hh⟩ := hx
      exact ⟨f,hf,or_iff_not_imp_left.mpr hh⟩
    · intro f _
      exact (mass_split F z hz _ _ _ (fun _ h => h)).trans
        (add_le_add (tilt_one hM (subEdges F) z hz hz' j f.1)
          (tilt_one hM (subEdges F) z hz hz' j f.2))
    · refine (mul_le_mul_of_nonneg_right (show ((incident F a).card:ℝ) ≤ M by
        exact_mod_cast hd a) (by positivity)).trans ?_
      apply le_of_eq
      field_simp
      ring
  have hd' : mass F z (fun x => ¬ ∀ f ∈ F, ¬ monoEdge f j x) ≤ W / 63^2 := by
    refine (mass_union F z hz F _ (fun f => monoEdge f j) ?_ (W / (63 * M)^2)
      (fun f h => by
        unfold mass monoEdge
        convert tilt_two hM (subEdges F) z hz hz' j f.1 f.2 (hf f h) using 3
        )).trans ?_
    · intro x hx
      push_neg at hx
      exact hx
    · refine (mul_le_mul_of_nonneg_right (show (F.card:ℝ) ≤ (M:ℝ)^2 by
        exact_mod_cast hc) (by positivity)).trans ?_
      apply le_of_eq
      field_simp
      ring
  have bad : mass F z (fun x => ¬ ready F e j x) ≤ W / 2 := by
    unfold ready
    refine le_trans (b := W/63 + (W/63 + (2*W/63 + (2*W/63 + W/63^2)))) ?_ (by norm_num; linarith only [hw])
    refine (mass_and F z hz _ _).trans (add_le_add (ha _) ?_)
    refine (mass_and F z hz _ _).trans (add_le_add (ha _) ?_)
    refine (mass_and F z hz _ _).trans (add_le_add (hb _) ?_)
    exact (mass_and F z hz _ _).trans (add_le_add (hb _) hd')
  have all := mass_split F z hz (fun _ => True) (ready F e j)
    (fun x => ¬ ready F e j x) (fun x _ => em _)
  have ht : mass F z (fun _ : Dye n M => True) = W := by simp [mass,W,total]
  rw [ht] at all
  change W / 2 ≤ _
  linarith

end Exchange.Counting.Blocks.Insertion
end
end

section
open Finset BigOperators
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks.Insertion

variable {n M : ℕ} (F : Finset (Fin n × Fin n)) (z : ℝ)
  (e : Fin n × Fin n) (j : Fin M)

def hitAt (x : Dye n M) := ∃ a b, a ≠ b ∧ subEdges F a b ∧ lower x j a ∧ lower x j b

theorem multiplicity (hf : ∀ f ∈ F, f.1 ≠ f.2) (x : Dye n M) :
    ((F.filter (fun f => uniqueAt F f j x)).card : ℝ) ≤
      if hitAt F j x then 2 else 0 := by
  let S := F.filter fun f => uniqueAt F f j x
  by_cases h : S.Nonempty
  · obtain ⟨f,hf'⟩ := h
    obtain ⟨hm,hu⟩ := mem_filter.mp hf'
    have hh : hitAt F j x := ⟨f.1,f.2,hf f hm,hm,hu.1⟩
    rw [if_pos hh]
    have sub : S ⊆ {f,f.swap} := by
      intro g hg
      obtain ⟨hg',hu'⟩ := mem_filter.mp hg
      simpa only [mem_insert, mem_singleton] using hu.2 g hg' hu'.1
    have hc : S.card ≤ 2 := (card_le_of_subset sub).trans (by
      simpa using card_insert_le f {f.swap})
    exact_mod_cast hc
  change (S.card : ℝ) ≤ _
  rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
  split <;> norm_num

theorem count_unique (hf : ∀ f ∈ F, f.1 ≠ f.2) (hz : 1/2 ≤ z) :
    (∑ j : Fin M, ∑ e in F, mass F z (uniqueAt F e j)) ≤
      2 * ∑ x : Dye n M, (hits (subEdges F) x : ℝ) * wt (subEdges F) z x := by
  simp only [mass, sum_filter]
  simp_rw [sum_comm (s := F) (t := (univ : Finset (Dye n M)))]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro x _
  let w := wt (subEdges F) z x
  have hw : 0 ≤ w := pow_nonneg (by linarith) _
  calc
    _ ≤ ∑ j : Fin M, (if hitAt F j x then (2:ℝ) else 0) * w := by
      apply sum_le_sum
      intro j _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (multiplicity F j hf x) hw
    _ = _ := by
      simp only [← sum_mul]
      have h : (∑ j : Fin M, if hitAt F j x then (2:ℝ) else 0) =
          2 * (hits (subEdges F) x : ℝ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        unfold hits hitAt
        congr 3
        ext; simp
      rw [h, mul_assoc]

end Exchange.Counting.Blocks.Insertion
end
end

section
open Finset BigOperators
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks
open Insertion

theorem weighted_hits_general {n M : ℕ} (hM : 0 < M) (F : Finset (Fin n × Fin n))
    (hf : ∀ e ∈ F, e.1 ≠ e.2) (hc : F.card ≤ M^2)
    (hd : ∀ v, (incident F v).card ≤ M) (z : ℝ) (hz : 1/2 ≤ z) (hz' : z ≤ 1) :
    (F.card : ℝ) * total F z M ≤
      32768 * M * ∑ x : Dye n M, (hits (subEdges F) x : ℝ) * wt (subEdges F) z x := by
  let c := 2 * (64 * (M:ℝ))^2
  have h : (∑ _j : Fin M, ∑ _e in F, total F z M / 2) ≤
      c * (2 * ∑ x : Dye n M, (hits (subEdges F) x : ℝ) * wt (subEdges F) z x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (count_unique F z hf hz) (show 0 ≤ c by
      dsimp [c]; positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [mul_sum]
    exact sum_le_sum fun e he =>
      (ready_mass F z e j hM hf hc hd hz hz').trans (Insertion.transfer F z e j hf he hz)
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, c] at h
  apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ)/2 by positivity)
  linarith only [h]

theorem weighted_hits {n k : ℕ} (hk : 2^80 ≤ k) (F : Finset (Fin n × Fin n))
    (hf : ∀ e ∈ F, e.1 ≠ e.2) (hc : F.card = k^23)
    (hd : ∀ v, (incident F v).card ≤ k^13) (z : ℝ) (hz : 1/2 ≤ z) (hz' : z ≤ 1) :
    (k:ℝ)^9 / 32768 * (∑ x : Dye n (k^14), wt (subEdges F) z x) ≤
      ∑ x : Dye n (k^14), (hits (subEdges F) x : ℝ) * wt (subEdges F) z x := by
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ (2:ℕ)^80) hk
  have hM : 0 < k^14 := pow_pos (show 0 < k from hk1) _
  have h := weighted_hits_general hM F hf
    (by rw [hc, ← pow_mul]; exact Nat.pow_le_pow_right hk1 (by decide))
    (fun v => (hd v).trans (Nat.pow_le_pow_right hk1 (by decide))) z hz hz'
  rw [hc, Nat.cast_pow, Nat.cast_pow] at h
  apply le_of_mul_le_mul_left _ (show 0 < 32768 * (k:ℝ)^14 by positivity)
  unfold total at h
  linarith only [h]

end Exchange.Counting.Blocks
end
end

section
namespace Exchange.Counting.Blocks

theorem dense_bound {n k : ℕ} (hk : 2^80 ≤ k) (E : Graph n) (h : ¬light E k) :
    avg (fun x : Dye n (k^14) => (1/2:ℝ)^(hits E x)) ≤ (1/(k:ℝ))^(k^8) :=
  dense_of_weighted hk E h (weighted_hits hk)

end Exchange.Counting.Blocks
end
