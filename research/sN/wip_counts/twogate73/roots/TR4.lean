import research.sN.wip_counts.twogate73.roots.Star
import research.sN.wip_counts.twogate73.roots.Count3

/-! # Four invariant rows: no coordinate has three free avoiding pairs

`tr_rows` : if the three pairs avoiding `a` are free, two distinct invariant rows omit `a` and
read `b, c, d`.  `tr_four` : with exactly four invariant rows this is impossible: depending on
how many pairs through `a` are roots, either five pairwise distinct invariant rows appear, or
the four rows are the two rows above and two roots through `a`, and `star_false` applies.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73.R1R

open BigOperators
open MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipNormal73z2.C73

variable {h₁ h₂ : ℕ}

lemma freePair_swap_ab (net : ZNet 4 h₁ h₂) (a b c d : Fin 4) (hf : FreePair net a b c d) :
    FreePair net b a c d :=
  fun j hs hc hd => (hf j hs hc hd).symm

lemma five_le_card {α : Type*} [DecidableEq α] {Z : Finset α} {x1 x2 x3 x4 x5 : α}
    (m1 : x1 ∈ Z) (m2 : x2 ∈ Z) (m3 : x3 ∈ Z) (m4 : x4 ∈ Z) (m5 : x5 ∈ Z)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5) (h23 : x2 ≠ x3)
    (h24 : x2 ≠ x4) (h25 : x2 ≠ x5) (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h45 : x4 ≠ x5) :
    5 ≤ Z.card := by
  have hsub : ({x1, x2, x3, x4, x5} : Finset α) ⊆ Z := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hc : ({x1, x2, x3, x4, x5} : Finset α).card = 5 := by
    rw [Finset.card_insert_of_not_mem (by simp [h12, h13, h14, h15]),
      Finset.card_insert_of_not_mem (by simp [h23, h24, h25]),
      Finset.card_insert_of_not_mem (by simp [h34, h35]), Finset.card_doubleton h45]
  calc 5 = _ := hc.symm
    _ ≤ Z.card := Finset.card_le_of_subset hsub

lemma ne_of_coord (net : ZNet 4 h₁ h₂) {j j' : Fin h₁} {i : Fin 4}
    (h1 : net.A j i = 0) (h2 : net.A j' i ≠ 0) : j ≠ j' := fun e => h2 (e ▸ h1)

/-- Two distinct invariant rows omitting `a` and reading `b, c, d`. -/
theorem tr_rows (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (fbc : FreePair net b c a d) (fbd : FreePair net b d a c) (fcd : FreePair net c d a b) :
    ∃ P1 P2 : Fin h₁, P1 ≠ P2 ∧ net.s P1 = 0 ∧ net.s P2 = 0 ∧
      net.A P1 a = 0 ∧ net.A P2 a = 0 ∧
      net.A P1 b ≠ 0 ∧ net.A P1 c ≠ 0 ∧ net.A P1 d ≠ 0 ∧
      net.A P2 b ≠ 0 ∧ net.A P2 c ≠ 0 ∧ net.A P2 d ≠ 0 := by
  have hcov' : ∀ i : Fin 4, i = b ∨ i = c ∨ i = d ∨ i = a := by
    intro i
    rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]
  have f1 := freePair_swap_cd net b c a d fbc
  have f2 := freePair_swap_cd net b d a c fbd
  have f3 := freePair_swap_cd net c d a b fcd
  obtain ⟨j, hjs, hja, hj0⟩ := exists_zero_sum_row_avoiding net h a
  have hex : ∃ j', net.s j' = 0 ∧ net.A j' a = 0 ∧ ∀ t : ℝ, net.A j' ≠ t • net.A j := by
    by_contra hno
    push_neg at hno
    exact triple_ray net h k0 hk0 b c d a hbc hbd hab.symm hcd hac.symm had.symm hcov'
      f1 f2 f3 (net.A j) hja hjs hno
  obtain ⟨j', hj's, hj'a, hj't⟩ := hex
  have hj'0 : net.A j' ≠ 0 := by
    have := hj't 0
    rwa [zero_smul] at this
  have hjj' : j ≠ j' := by
    intro e
    apply hj't 1
    rw [one_smul, e]
  obtain ⟨s1, s2, s3⟩ := full_support_of_free net b c d a hbc hbd hab.symm hcd hac.symm
    had.symm hcov' f1 f2 f3 j hjs hja hj0
  obtain ⟨s4, s5, s6⟩ := full_support_of_free net b c d a hbc hbd hab.symm hcd hac.symm
    had.symm hcov' f1 f2 f3 j' hj's hj'a hj'0
  exact ⟨j, j', hjj', hjs, hj's, hja, hj'a, s1, s2, s3, s4, s5, s6⟩

/-- A root pair: an invariant row supported on `{a, b}` reading both coordinates. -/
lemma root_witness (net : ZNet 4 h₁ h₂) (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (hr : ¬ FreePair net a b c d) :
    ∃ j, net.s j = 0 ∧ net.A j c = 0 ∧ net.A j d = 0 ∧ net.A j a ≠ 0 ∧ net.A j b ≠ 0 := by
  unfold FreePair at hr
  push_neg at hr
  obtain ⟨j, hs, hc, hd, hne⟩ := hr
  have hsum := sum_four' (net.A j) a b c d hab hac had hbc hbd hcd hcov
  have hz : net.A j a + net.A j b = 0 := by
    have : net.s j = ∑ i, net.A j i := rfl
    rw [hc, hd] at hsum
    linarith
  refine ⟨j, hs, hc, hd, fun h0 => hne (by linarith), fun h0 => hne (by linarith)⟩

lemma mem_Z (net : ZNet 4 h₁ h₂) {j : Fin h₁} (hs : net.s j = 0) :
    j ∈ Finset.univ.filter fun j => net.s j = 0 := by
  simp [hs]

lemma four_eq {α : Type*} [DecidableEq α] {Z : Finset α} (hz : Z.card = 4) {x1 x2 x3 x4 : α}
    (m1 : x1 ∈ Z) (m2 : x2 ∈ Z) (m3 : x3 ∈ Z) (m4 : x4 ∈ Z)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h23 : x2 ≠ x3) (h24 : x2 ≠ x4)
    (h34 : x3 ≠ x4) : ∀ y ∈ Z, y = x1 ∨ y = x2 ∨ y = x3 ∨ y = x4 := by
  have hsub : ({x1, x2, x3, x4} : Finset α) ⊆ Z := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  have hc : ({x1, x2, x3, x4} : Finset α).card = 4 := by
    rw [Finset.card_insert_of_not_mem (by simp [h12, h13, h14]),
      Finset.card_insert_of_not_mem (by simp [h23, h24]), Finset.card_doubleton h34]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hz, hc])
  intro y hy
  rw [← heq] at hy
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hy

/-- **Four invariant rows exclude three free pairs avoiding a coordinate.** -/
theorem tr_four (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (hz : (Finset.univ.filter fun j => net.s j = 0).card = 4)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (fbc : FreePair net b c a d) (fbd : FreePair net b d a c) (fcd : FreePair net c d a b) :
    False := by
  classical
  obtain ⟨P1, P2, hP, sP1, sP2, aP1, aP2, bP1, cP1, dP1, bP2, cP2, dP2⟩ :=
    tr_rows net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov fbc fbd fcd
  have cov_b : ∀ i : Fin 4, i = b ∨ i = a ∨ i = c ∨ i = d := by
    intro i; rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]
  have cov_c : ∀ i : Fin 4, i = c ∨ i = a ∨ i = b ∨ i = d := by
    intro i; rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]
  have cov_d : ∀ i : Fin 4, i = d ∨ i = a ∨ i = b ∨ i = c := by
    intro i; rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]
  have cov_ac : ∀ i : Fin 4, i = a ∨ i = c ∨ i = b ∨ i = d := by
    intro i; rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]
  have cov_ad : ∀ i : Fin 4, i = a ∨ i = d ∨ i = b ∨ i = c := by
    intro i; rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]
  have Z4 : ¬ 5 ≤ (Finset.univ.filter fun j => net.s j = 0).card := by rw [hz]; norm_num
  have mZ := fun {j : Fin h₁} (hs : net.s j = 0) => mem_Z net hs
  by_cases fab : FreePair net a b c d <;> by_cases fac : FreePair net a c b d <;>
    by_cases fad : FreePair net a d b c
  · -- (T,T,T): rows avoiding `b` (two) and `c` (one)
    obtain ⟨Q1, Q2, hQ, sQ1, sQ2, bQ1, bQ2, aQ1, -, -, aQ2, -, -⟩ :=
      tr_rows net h k0 hk0 b a c d hab.symm hbc hbd hac had hcd cov_b fac fad
        (fun j hs hb ha => fcd j hs ha hb)
    obtain ⟨R1, -, -, sR1, -, cR1, -, aR1, bR1, -, -, -, -⟩ :=
      tr_rows net h k0 hk0 c a b d hac.symm hbc.symm hcd hab had hbd cov_c fab
        (freePair_swap_cd net a d b c fad) (fun j hs hc ha => fbd j hs ha hc)
    exact Z4 (five_le_card (mZ sP1) (mZ sP2) (mZ sQ1) (mZ sQ2) (mZ sR1) hP
      (ne_of_coord net aP1 aQ1) (ne_of_coord net aP1 aQ2) (ne_of_coord net aP1 aR1)
      (ne_of_coord net aP2 aQ1) (ne_of_coord net aP2 aQ2) (ne_of_coord net aP2 aR1) hQ
      (ne_of_coord net bQ1 bR1) (ne_of_coord net bQ2 bR1))
  · -- (T,T,F): only `{a,d}` is a root; rows avoiding `d`
    obtain ⟨S1, S2, hS, sS1, sS2, dS1, dS2, aS1, bS1, -, aS2, bS2, -⟩ :=
      tr_rows net h k0 hk0 d a b c had.symm hbd.symm hcd.symm hab hac hbc cov_d
        (freePair_swap_cd net a b c d fab) (freePair_swap_cd net a c b d fac)
        (fun j hs hd ha => fbc j hs ha hd)
    obtain ⟨Y, sY, bY, cY, aY, dY⟩ :=
      root_witness net a d b c had hab hac hbd.symm hcd.symm hbc cov_ad fad
    exact Z4 (five_le_card (mZ sP1) (mZ sP2) (mZ sS1) (mZ sS2) (mZ sY) hP
      (ne_of_coord net aP1 aS1) (ne_of_coord net aP1 aS2) (ne_of_coord net aP1 aY)
      (ne_of_coord net aP2 aS1) (ne_of_coord net aP2 aS2) (ne_of_coord net aP2 aY) hS
      (ne_of_coord net bY bS1).symm (ne_of_coord net bY bS2).symm)
  · -- (T,F,T): only `{a,c}` is a root; rows avoiding `c`
    obtain ⟨R1, R2, hR, sR1, sR2, cR1, cR2, aR1, bR1, -, aR2, bR2, -⟩ :=
      tr_rows net h k0 hk0 c a b d hac.symm hbc.symm hcd hab had hbd cov_c fab
        (freePair_swap_cd net a d b c fad) (fun j hs hc ha => fbd j hs ha hc)
    obtain ⟨Y, sY, bY, dY, aY, cY⟩ :=
      root_witness net a c b d hac hab had hbc.symm hcd hbd cov_ac fac
    exact Z4 (five_le_card (mZ sP1) (mZ sP2) (mZ sR1) (mZ sR2) (mZ sY) hP
      (ne_of_coord net aP1 aR1) (ne_of_coord net aP1 aR2) (ne_of_coord net aP1 aY)
      (ne_of_coord net aP2 aR1) (ne_of_coord net aP2 aR2) (ne_of_coord net aP2 aY) hR
      (ne_of_coord net bY bR1).symm (ne_of_coord net bY bR2).symm)
  · -- (T,F,F): roots `{a,c}`, `{a,d}`; `{a,b}` free
    obtain ⟨Y1, sY1, bY1, dY1, aY1, cY1⟩ :=
      root_witness net a c b d hac hab had hbc.symm hcd hbd cov_ac fac
    obtain ⟨Y2, sY2, bY2, cY2, aY2, dY2⟩ :=
      root_witness net a d b c had hab hac hbd.symm hcd.symm hbc cov_ad fad
    have hall := four_eq hz (mZ sP1) (mZ sP2) (mZ sY1) (mZ sY2) hP
      (ne_of_coord net aP1 aY1) (ne_of_coord net aP1 aY2) (ne_of_coord net aP2 aY1)
      (ne_of_coord net aP2 aY2) (ne_of_coord net dY1 dY2)
    refine star_false net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov fbc fbd fcd fab
      fun j hs _ ha => ?_
    rcases hall j (mZ hs) with rfl | rfl | rfl | rfl
    · exact absurd aP1 ha
    · exact absurd aP2 ha
    · exact Or.inr (Or.inl ⟨bY1, dY1⟩)
    · exact Or.inr (Or.inr ⟨bY2, cY2⟩)
  · -- (F,T,T): only `{a,b}` is a root; rows avoiding `b`
    obtain ⟨Q1, Q2, hQ, sQ1, sQ2, bQ1, bQ2, aQ1, cQ1, -, aQ2, cQ2, -⟩ :=
      tr_rows net h k0 hk0 b a c d hab.symm hbc hbd hac had hcd cov_b fac fad
        (fun j hs hb ha => fcd j hs ha hb)
    obtain ⟨Y, sY, cY, dY, aY, bY⟩ :=
      root_witness net a b c d hab hac had hbc hbd hcd hcov fab
    exact Z4 (five_le_card (mZ sP1) (mZ sP2) (mZ sQ1) (mZ sQ2) (mZ sY) hP
      (ne_of_coord net aP1 aQ1) (ne_of_coord net aP1 aQ2) (ne_of_coord net aP1 aY)
      (ne_of_coord net aP2 aQ1) (ne_of_coord net aP2 aQ2) (ne_of_coord net aP2 aY) hQ
      (ne_of_coord net cY cQ1).symm (ne_of_coord net cY cQ2).symm)
  · -- (F,T,F): roots `{a,b}`, `{a,d}`; `{a,c}` free
    obtain ⟨Y1, sY1, cY1, dY1, aY1, bY1⟩ :=
      root_witness net a b c d hab hac had hbc hbd hcd hcov fab
    obtain ⟨Y2, sY2, bY2, cY2, aY2, dY2⟩ :=
      root_witness net a d b c had hab hac hbd.symm hcd.symm hbc cov_ad fad
    have hall := four_eq hz (mZ sP1) (mZ sP2) (mZ sY1) (mZ sY2) hP
      (ne_of_coord net aP1 aY1) (ne_of_coord net aP1 aY2) (ne_of_coord net aP2 aY1)
      (ne_of_coord net aP2 aY2) (ne_of_coord net dY1 dY2)
    refine star_false net h k0 hk0 a c b d hac hab had hbc.symm hcd hbd cov_ac
      (freePair_swap_ab net b c a d fbc) fcd fbd fac fun j hs _ ha => ?_
    rcases hall j (mZ hs) with rfl | rfl | rfl | rfl
    · exact absurd aP1 ha
    · exact absurd aP2 ha
    · exact Or.inr (Or.inl ⟨cY1, dY1⟩)
    · exact Or.inr (Or.inr ⟨cY2, bY2⟩)
  · -- (F,F,T): roots `{a,b}`, `{a,c}`; `{a,d}` free
    obtain ⟨Y1, sY1, cY1, dY1, aY1, bY1⟩ :=
      root_witness net a b c d hab hac had hbc hbd hcd hcov fab
    obtain ⟨Y2, sY2, bY2, dY2, aY2, cY2⟩ :=
      root_witness net a c b d hac hab had hbc.symm hcd hbd cov_ac fac
    have hall := four_eq hz (mZ sP1) (mZ sP2) (mZ sY1) (mZ sY2) hP
      (ne_of_coord net aP1 aY1) (ne_of_coord net aP1 aY2) (ne_of_coord net aP2 aY1)
      (ne_of_coord net aP2 aY2) (ne_of_coord net cY1 cY2)
    refine star_false net h k0 hk0 a d b c had hab hac hbd.symm hcd.symm hbc cov_ad
      (freePair_swap_ab net b d a c fbd) (freePair_swap_ab net c d a b fcd) fbc fad
      fun j hs _ ha => ?_
    rcases hall j (mZ hs) with rfl | rfl | rfl | rfl
    · exact absurd aP1 ha
    · exact absurd aP2 ha
    · exact Or.inr (Or.inl ⟨dY1, cY1⟩)
    · exact Or.inr (Or.inr ⟨dY2, bY2⟩)
  · -- (F,F,F): three roots through `a`
    obtain ⟨Y1, sY1, cY1, dY1, aY1, bY1⟩ :=
      root_witness net a b c d hab hac had hbc hbd hcd hcov fab
    obtain ⟨Y2, sY2, bY2, dY2, aY2, cY2⟩ :=
      root_witness net a c b d hac hab had hbc.symm hcd hbd cov_ac fac
    obtain ⟨Y3, sY3, bY3, cY3, aY3, dY3⟩ :=
      root_witness net a d b c had hab hac hbd.symm hcd.symm hbc cov_ad fad
    exact Z4 (five_le_card (mZ sP1) (mZ sP2) (mZ sY1) (mZ sY2) (mZ sY3) hP
      (ne_of_coord net aP1 aY1) (ne_of_coord net aP1 aY2) (ne_of_coord net aP1 aY3)
      (ne_of_coord net aP2 aY1) (ne_of_coord net aP2 aY2) (ne_of_coord net aP2 aY3)
      (ne_of_coord net cY1 cY2) (ne_of_coord net dY1 dY3) (ne_of_coord net dY2 dY3))

end MaxCaterpillar.Fiber.WipTwoGate73.R1R
