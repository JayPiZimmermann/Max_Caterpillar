import Proof.MaxWidth
open Finset BigOperators
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks.Gain
variable {n : ℕ}

def thinGraph (E : Graph n) (N M : ℕ) : Prop :=
  ∃ (Z : Finset (Fin n)) (F : Finset (Fin n × Fin n)), Z.card ≤ 2*N ∧ F.card ≤ N*M ∧
    ∀ i j, i ≠ j → E i j → i ∈ Z ∨ j ∈ Z ∨ (i,j) ∈ F

theorem bounded {N M : ℕ} (hm : 0 < M) (E : Graph n) (h : ¬thinGraph E N M) :
    ∃ F : Finset (Fin n × Fin n), (∀ e ∈ F, e.1 ≠ e.2 ∧ E e.1 e.2) ∧
      F.card = (N*M) ∧ ∀ v, (incident F v).card ≤ M := by
  let ok := fun F : Finset (Fin n × Fin n) =>
    (∀ e ∈ F, e.1 ≠ e.2 ∧ E e.1 e.2) ∧ F.card ≤ (N*M) ∧
      ∀ v, (incident F v).card ≤ M
  have hex : (univ.filter ok).Nonempty := ⟨∅, by simp [ok, incident]⟩
  obtain ⟨F, hF, hmax⟩ := exists_max_image _ card hex
  obtain ⟨hf, hc, hd⟩ := (mem_filter.mp hF).2
  refine ⟨F, hf, hc.antisymm ?_, hd⟩
  by_contra hl
  have hlt := lt_of_not_ge hl
  let Z := univ.filter fun v => M ≤ (incident F v).card
  apply h
  refine ⟨Z, F, ?_, hc, ?_⟩
  · apply le_of_mul_le_mul_right _ hm
    calc
      _ = ∑ _v in Z, M := by simp
      _ ≤ ∑ v in Z, (incident F v).card := sum_le_sum fun v hv => (mem_filter.mp hv).2
      _ ≤ 2 * F.card := incident_sum F Z
      _ ≤ 2 * (N*M) := Nat.mul_le_mul_left _ hc
      _ = _ := by rw [mul_assoc]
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

theorem growth {M N : ℕ} (m : ℕ) (hm : 0 < m) (E : Graph n)
    (hw : ∀ z : ℝ, 1/2 ≤ z → z ≤ 1 →
      (N:ℝ) / 32768 * mass (M := M) E z ≤
        ∑ x : Dye n (M), (hits E x : ℝ) * wt E z x) :
    (1 + (N:ℝ) / (65536 * m))^m * mass (M := M) E (1/2) ≤
      mass (M := M) E 1 := by
  let d : ℝ := 1 / (2 * m)
  let c : ℝ := 1 + (N:ℝ) / (65536 * m)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let W := mass (M := M) E
  have step : ∀ z, 1/2 ≤ z → z ≤ 1 → c * W z ≤ W (z+d) := by
    intro z hz hu
    have hz0 : 0 ≤ z := by linarith
    have he : c = 1 + d * ((N:ℝ) / 32768) := by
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

theorem average {M : ℕ} (hM : 0 < M) (E : Graph n) (F : Finset (Fin n × Fin n))
    (hf : ∀ e ∈ F, E e.1 e.2) {A : ℝ} (ha : 0 < A)
    (hmass : A * mass (M := M) (subEdges F) (1/2) ≤ mass (M := M) (subEdges F) 1) :
    avg (fun x : Dye n (M) => (1/2:ℝ)^(hits E x)) ≤ 1 / A := by
  have he : mass (M := M) (subEdges F) 1 = Fintype.card (Dye n (M)) := by
    simp only [mass, wt, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ]
  rw [he] at hmass
  haveI : NeZero (64*M) := ⟨by positivity⟩
  have hp : (0:ℝ) < Fintype.card (Dye n (M)) := by
    exact_mod_cast Fintype.card_pos
  unfold avg
  rw [div_le_div_iff hp (by positivity), one_mul, mul_comm]
  apply le_trans _ hmass
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum fun x _ => pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (hits_subEdges E F hf x)

lemma dense {N M m : ℕ} (hm : 0 < m) (hM : 0 < M) (hn : N ≤ M)
    (E : Graph n) (h : ¬ thinGraph E N M) :
    avg (fun x : Dye n M => (1/2:ℝ)^(hits E x)) ≤ 1 / (1 + (N:ℝ) / (65536 * m))^m := by
  obtain ⟨F,hf,hc,hd⟩ := bounded hM E h
  apply average hM E F (fun e he => (hf e he).2) (by positivity)
  apply growth m hm
  intro z hz hz'
  have H := weighted_hits_general hM F (fun e he => (hf e he).1)
    (by rw [hc,sq]; exact Nat.mul_le_mul_right _ hn) hd z hz hz'
  rw [hc,Nat.cast_mul] at H
  apply le_of_mul_le_mul_left _ (show 0 < 32768 * (M:ℝ) by positivity)
  unfold Insertion.total at H
  unfold mass
  linarith only [H]

end Exchange.Counting.Blocks.Gain
