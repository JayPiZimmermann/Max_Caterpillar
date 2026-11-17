import research.sN.wip_counts.twogate73.roots.Triangle

/-! # Three translation-invariant rows: the roots contain a perfect matching

For an exact bias-free network with exactly three translation-invariant first-hidden-layer
rows and a unique possible positive stationary second-hidden-layer neuron `k0`, two of the
invariant rows are positive multiples of `e_p - e_q` and `e_r - e_s` for a perfect matching
`{p,q}, {r,s}` of the inputs (`matching_root_rows_of_three`).

Proof: (A) no coordinate `d` has all three pairs of the other coordinates free
(`triple_ray` gives two full-support rows on the other coordinates; the omissions of those
three coordinates then force the third invariant row to vanish); (B) no three pairs forming
a triangle are all roots (`triangle_exclusion`); (C) a propositional argument.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73.R1R

open BigOperators
open MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipNormal73z2.C73

variable {h₁ h₂ : ℕ}

lemma freePair_swap_cd (net : ZNet 4 h₁ h₂) (a b c d : Fin 4) (hf : FreePair net a b c d) :
    FreePair net a b d c :=
  fun j hs hd hc => hf j hs hc hd

lemma eq_zero_of_four (A : Point 4) (a b c d : Fin 4)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (ha : A a = 0) (hb : A b = 0) (hc : A c = 0) (hd : A d = 0) : A = 0 := by
  funext i
  rcases hcov i with rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd

/-- If the three pairs avoiding `d` are free, a nonzero invariant row omitting `d` reads all
three other coordinates. -/
lemma full_support_of_free (net : ZNet 4 h₁ h₂) (a b c d : Fin 4) (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (fab : FreePair net a b c d) (fac : FreePair net a c b d) (fbc : FreePair net b c a d)
    (j : Fin h₁) (hs : net.s j = 0) (hd : net.A j d = 0) (hne : net.A j ≠ 0) :
    net.A j a ≠ 0 ∧ net.A j b ≠ 0 ∧ net.A j c ≠ 0 := by
  have hsum := sum_four' (net.A j) a b c d hab hac had hbc hbd hcd hcov
  have hs' : net.A j a + net.A j b + net.A j c = 0 := by
    have : net.s j = ∑ i, net.A j i := rfl
    rw [hd] at hsum
    linarith
  refine ⟨fun ha => ?_, fun hb => ?_, fun hc => ?_⟩
  · have e := fbc j hs ha hd
    apply hne
    exact eq_zero_of_four _ a b c d hcov ha (by linarith) (by linarith) hd
  · have e := fac j hs hb hd
    apply hne
    exact eq_zero_of_four _ a b c d hcov (by linarith) hb (by linarith) hd
  · have e := fab j hs hc hd
    apply hne
    exact eq_zero_of_four _ a b c d hcov (by linarith) (by linarith) hc hd

/-- **(A)** With three invariant rows, no coordinate has three free avoiding pairs. -/
theorem no_triple_free_of_three (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (hz : (Finset.univ.filter fun j => net.s j = 0).card = 3)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (fab : FreePair net a b c d) (fac : FreePair net a c b d) (fbc : FreePair net b c a d) :
    False := by
  classical
  obtain ⟨j, hjs, hjd, hj0⟩ := exists_zero_sum_row_avoiding net h d
  have hex : ∃ j', net.s j' = 0 ∧ net.A j' d = 0 ∧ ∀ t : ℝ, net.A j' ≠ t • net.A j := by
    by_contra hno
    push_neg at hno
    exact triple_ray net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov fab fac fbc (net.A j)
      hjd hjs hno
  obtain ⟨j', hj's, hj'd, hj't⟩ := hex
  have hj'0 : net.A j' ≠ 0 := by
    have := hj't 0
    rwa [zero_smul] at this
  have hjj' : j' ≠ j := by
    intro e
    apply hj't 1
    rw [one_smul, e]
  obtain ⟨sja, sjb, sjc⟩ := full_support_of_free net a b c d hab hac had hbc hbd hcd hcov
    fab fac fbc j hjs hjd hj0
  obtain ⟨sj'a, sj'b, sj'c⟩ := full_support_of_free net a b c d hab hac had hbc hbd hcd hcov
    fab fac fbc j' hj's hj'd hj'0
  set Z := Finset.univ.filter fun j => net.s j = 0 with hZ
  have hjZ : j ∈ Z := by simp [hZ, hjs]
  have hj'Z : j' ∈ Z.erase j := Finset.mem_erase.2 ⟨hjj', by simp [hZ, hj's]⟩
  have hcard : ((Z.erase j).erase j').card = 1 := by
    rw [Finset.card_erase_of_mem hj'Z, Finset.card_erase_of_mem hjZ, hz]
  have hmem : ∀ x, net.A j x ≠ 0 → net.A j' x ≠ 0 → ∃ r, r ∈ (Z.erase j).erase j' ∧
      net.A r x = 0 ∧ net.A r ≠ 0 := by
    intro x hx hx'
    obtain ⟨r, hrs, hrx, hr0⟩ := exists_zero_sum_row_avoiding net h x
    refine ⟨r, ?_, hrx, hr0⟩
    refine Finset.mem_erase.2 ⟨fun e => hx' (e ▸ hrx), Finset.mem_erase.2
      ⟨fun e => hx (e ▸ hrx), by simp [hZ, hrs]⟩⟩
  obtain ⟨ra, hra, hraa, hra0⟩ := hmem a sja sj'a
  obtain ⟨rb, hrb, hrbb, -⟩ := hmem b sjb sj'b
  obtain ⟨rc, hrc, hrcc, -⟩ := hmem c sjc sj'c
  have hle : ((Z.erase j).erase j').card ≤ 1 := le_of_eq hcard
  have e1 : rb = ra := Finset.card_le_one.1 hle rb hrb ra hra
  have e2 : rc = ra := Finset.card_le_one.1 hle rc hrc ra hra
  rw [e1] at hrbb
  rw [e2] at hrcc
  have hras : net.s ra = 0 := by
    have := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hra)
    simpa [hZ] using this
  have hsum := sum_four' (net.A ra) a b c d hab hac had hbc hbd hcd hcov
  have hrad : net.A ra d = 0 := by
    have : net.s ra = ∑ i, net.A ra i := rfl
    rw [hraa, hrbb, hrcc] at hsum
    linarith
  exact hra0 (eq_zero_of_four _ a b c d hcov hraa hrbb hrcc hrad)

/-- **(B)** With three invariant rows, the three pairs of a triangle are not all roots. -/
theorem no_root_triangle_of_three (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (hz : (Finset.univ.filter fun j => net.s j = 0).card = 3)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (rab : ¬ FreePair net a b c d) (rac : ¬ FreePair net a c b d)
    (rbc : ¬ FreePair net b c a d) : False := by
  classical
  unfold FreePair at rab rac rbc
  push_neg at rab rac rbc
  obtain ⟨j1, hs1, hc1, hd1, hne1⟩ := rab
  obtain ⟨j2, hs2, hb2, hd2, hne2⟩ := rac
  obtain ⟨j3, hs3, ha3, hd3, hne3⟩ := rbc
  have hsum : ∀ j, net.s j = net.A j a + net.A j b + net.A j c + net.A j d := fun j =>
    sum_four' (net.A j) a b c d hab hac had hbc hbd hcd hcov
  have hz1 : net.A j1 a + net.A j1 b = 0 := by
    have := hsum j1
    rw [hs1, hc1, hd1] at this
    linarith
  have hz2 : net.A j2 a + net.A j2 c = 0 := by
    have := hsum j2
    rw [hs2, hb2, hd2] at this
    linarith
  have hz3 : net.A j3 b + net.A j3 c = 0 := by
    have := hsum j3
    rw [hs3, ha3, hd3] at this
    linarith
  have h1a : net.A j1 a ≠ 0 := fun e => hne1 (by linarith)
  have h2c : net.A j2 c ≠ 0 := fun e => hne2 (by linarith)
  have h3b : net.A j3 b ≠ 0 := fun e => hne3 (by linarith)
  have h12 : j1 ≠ j2 := by
    intro e
    rw [e] at hc1
    exact h2c hc1
  have h13 : j1 ≠ j3 := by
    intro e
    rw [e] at h1a
    exact h1a ha3
  have h23 : j2 ≠ j3 := by
    intro e
    rw [e] at hb2
    exact h3b hb2
  set Z := Finset.univ.filter fun j => net.s j = 0 with hZ
  have hsub : ({j1, j2, j3} : Finset (Fin h₁)) ⊆ Z := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> simp [hZ, hs1, hs2, hs3]
  have hcard : ({j1, j2, j3} : Finset (Fin h₁)).card = 3 :=
    Finset.card_eq_three.2 ⟨j1, j2, j3, h12, h13, h23, rfl⟩
  have heq : ({j1, j2, j3} : Finset (Fin h₁)) = Z :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hz, hcard])
  apply triangle_exclusion net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov
  intro j hs
  have hj : j ∈ Z := by simp [hZ, hs]
  rw [← heq] at hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · exact ⟨hd1, Or.inr (Or.inr hc1)⟩
  · exact ⟨hd2, Or.inr (Or.inl hb2)⟩
  · exact ⟨hd3, Or.inl ha3⟩

/-- The propositional core: if every vertex has a non-free avoiding pair and no triangle
consists of non-free pairs, two non-free pairs form a perfect matching. -/
lemma prop_matching (F01 F02 F03 F12 F13 F23 : Prop)
    (A3 : ¬ (F01 ∧ F02 ∧ F12)) (A2 : ¬ (F01 ∧ F03 ∧ F13)) (A1 : ¬ (F02 ∧ F03 ∧ F23))
    (A0 : ¬ (F12 ∧ F13 ∧ F23)) (T3 : ¬ (¬ F01 ∧ ¬ F02 ∧ ¬ F12))
    (T2 : ¬ (¬ F01 ∧ ¬ F03 ∧ ¬ F13)) (T1 : ¬ (¬ F02 ∧ ¬ F03 ∧ ¬ F23))
    (T0 : ¬ (¬ F12 ∧ ¬ F13 ∧ ¬ F23)) :
    (¬ F01 ∧ ¬ F23) ∨ (¬ F02 ∧ ¬ F13) ∨ (¬ F03 ∧ ¬ F12) := by
  by_cases h01 : F01 <;> by_cases h02 : F02 <;> by_cases h03 : F03 <;>
    by_cases h12 : F12 <;> by_cases h13 : F13 <;> by_cases h23 : F23 <;>
    simp only [h01, h02, h03, h12, h13, h23, not_true, not_false_eq_true, and_self,
      and_true, true_and, and_false, false_and, or_false, or_true, false_or,
      true_or] at A3 A2 A1 A0 T3 T2 T1 T0 ⊢

/-- **(C)** With three invariant rows the root pairs contain a perfect matching. -/
theorem matching_roots_of_three (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (hz : (Finset.univ.filter fun j => net.s j = 0).card = 3) :
    (¬ FreePair net 0 1 2 3 ∧ ¬ FreePair net 2 3 0 1) ∨
    (¬ FreePair net 0 2 1 3 ∧ ¬ FreePair net 1 3 0 2) ∨
    (¬ FreePair net 0 3 1 2 ∧ ¬ FreePair net 1 2 0 3) := by
  have c0123 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have c0132 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 2 := by decide
  have c0231 : ∀ i : Fin 4, i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 1 := by decide
  have c1230 : ∀ i : Fin 4, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 0 := by decide
  have A3 : ¬ (FreePair net 0 1 2 3 ∧ FreePair net 0 2 1 3 ∧ FreePair net 1 2 0 3) :=
    fun ⟨f1, f2, f3⟩ => no_triple_free_of_three net h k0 hk0 hz 0 1 2 3 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) c0123 f1 f2 f3
  have A2 : ¬ (FreePair net 0 1 2 3 ∧ FreePair net 0 3 1 2 ∧ FreePair net 1 3 0 2) :=
    fun ⟨f1, f2, f3⟩ => no_triple_free_of_three net h k0 hk0 hz 0 1 3 2 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) c0132
      (freePair_swap_cd net 0 1 2 3 f1) f2 f3
  have A1 : ¬ (FreePair net 0 2 1 3 ∧ FreePair net 0 3 1 2 ∧ FreePair net 2 3 0 1) :=
    fun ⟨f1, f2, f3⟩ => no_triple_free_of_three net h k0 hk0 hz 0 2 3 1 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) c0231
      (freePair_swap_cd net 0 2 1 3 f1) (freePair_swap_cd net 0 3 1 2 f2) f3
  have A0 : ¬ (FreePair net 1 2 0 3 ∧ FreePair net 1 3 0 2 ∧ FreePair net 2 3 0 1) :=
    fun ⟨f1, f2, f3⟩ => no_triple_free_of_three net h k0 hk0 hz 1 2 3 0 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) c1230
      (freePair_swap_cd net 1 2 0 3 f1) (freePair_swap_cd net 1 3 0 2 f2)
      (freePair_swap_cd net 2 3 0 1 f3)
  have T3 : ¬ (¬ FreePair net 0 1 2 3 ∧ ¬ FreePair net 0 2 1 3 ∧ ¬ FreePair net 1 2 0 3) :=
    fun ⟨r1, r2, r3⟩ => no_root_triangle_of_three net h k0 hk0 hz 0 1 2 3 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) c0123 r1 r2 r3
  have T2 : ¬ (¬ FreePair net 0 1 2 3 ∧ ¬ FreePair net 0 3 1 2 ∧ ¬ FreePair net 1 3 0 2) :=
    fun ⟨r1, r2, r3⟩ => no_root_triangle_of_three net h k0 hk0 hz 0 1 3 2 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) c0132
      (fun hf => r1 (freePair_swap_cd net 0 1 3 2 hf)) r2 r3
  have T1 : ¬ (¬ FreePair net 0 2 1 3 ∧ ¬ FreePair net 0 3 1 2 ∧ ¬ FreePair net 2 3 0 1) :=
    fun ⟨r1, r2, r3⟩ => no_root_triangle_of_three net h k0 hk0 hz 0 2 3 1 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) c0231
      (fun hf => r1 (freePair_swap_cd net 0 2 3 1 hf))
      (fun hf => r2 (freePair_swap_cd net 0 3 2 1 hf)) r3
  have T0 : ¬ (¬ FreePair net 1 2 0 3 ∧ ¬ FreePair net 1 3 0 2 ∧ ¬ FreePair net 2 3 0 1) :=
    fun ⟨r1, r2, r3⟩ => no_root_triangle_of_three net h k0 hk0 hz 1 2 3 0 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) c1230
      (fun hf => r1 (freePair_swap_cd net 1 2 3 0 hf))
      (fun hf => r2 (freePair_swap_cd net 1 3 2 0 hf))
      (fun hf => r3 (freePair_swap_cd net 2 3 1 0 hf))
  exact prop_matching _ _ _ _ _ _ A3 A2 A1 A0 T3 T2 T1 T0

/-- A root pair gives an explicit invariant row `t (e_p - e_q)`, `t > 0`, `{p,q} = {a,b}`. -/
lemma root_row_of_not_free (net : ZNet 4 h₁ h₂) (a b c d : Fin 4) (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (hr : ¬ FreePair net a b c d) :
    ∃ j : Fin h₁, ∃ p q : Fin 4, ∃ t : ℝ, net.s j = 0 ∧ 0 < t ∧
      ((p = a ∧ q = b) ∨ (p = b ∧ q = a)) ∧
      ∀ i, net.A j i = t * (if i = p then 1 else 0) - t * (if i = q then 1 else 0) := by
  unfold FreePair at hr
  push_neg at hr
  obtain ⟨j, hs, hc, hd, hne⟩ := hr
  have hsum := sum_four' (net.A j) a b c d hab hac had hbc hbd hcd hcov
  have hz : net.A j a + net.A j b = 0 := by
    have : net.s j = ∑ i, net.A j i := rfl
    rw [hc, hd] at hsum
    linarith
  rcases lt_trichotomy (net.A j a) 0 with ha | ha | ha
  · refine ⟨j, b, a, net.A j b, hs, by linarith, Or.inr ⟨rfl, rfl⟩, fun i => ?_⟩
    rcases hcov i with rfl | rfl | rfl | rfl
    · simp [hab]
      linarith
    · simp [hab.symm]
    · simp [hac.symm, hbc.symm, hc]
    · simp [had.symm, hbd.symm, hd]
  · exact absurd (by linarith : net.A j a = net.A j b) hne
  · refine ⟨j, a, b, net.A j a, hs, ha, Or.inl ⟨rfl, rfl⟩, fun i => ?_⟩
    rcases hcov i with rfl | rfl | rfl | rfl
    · simp [hab]
    · simp [hab.symm]
      linarith
    · simp [hac.symm, hbc.symm, hc]
    · simp [had.symm, hbd.symm, hd]

/-- Two root pairs forming a perfect matching give two explicit root rows. -/
lemma matching_rows (net : ZNet 4 h₁ h₂) (a b c d : Fin 4) (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (hcov' : ∀ i : Fin 4, i = c ∨ i = d ∨ i = a ∨ i = b)
    (r1 : ¬ FreePair net a b c d) (r2 : ¬ FreePair net c d a b) :
    ∃ j k : Fin h₁, ∃ p q r s : Fin 4, ∃ ca cb : ℝ,
      j ≠ k ∧ p ≠ q ∧ r ≠ s ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ 0 < ca ∧ 0 < cb ∧
      net.s j = 0 ∧ net.s k = 0 ∧
      (∀ i, net.A j i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0)) ∧
      (∀ i, net.A k i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0)) := by
  obtain ⟨j, p, q, ca, hsj, hca, hpq, hj⟩ :=
    root_row_of_not_free net a b c d hab hac had hbc hbd hcd hcov r1
  obtain ⟨k, r, s, cb, hsk, hcb, hrs, hk⟩ :=
    root_row_of_not_free net c d a b hcd hac.symm hbc.symm had.symm hbd.symm hab hcov' r2
  have hd : p ≠ q ∧ r ≠ s ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hab, hcd, hac, had, hbc, hbd⟩
    · exact ⟨hab, hcd.symm, had, hac, hbd, hbc⟩
    · exact ⟨hab.symm, hcd, hbc, hbd, hac, had⟩
    · exact ⟨hab.symm, hcd.symm, hbd, hbc, had, hac⟩
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hd
  refine ⟨j, k, p, q, r, s, ca, cb, ?_, d1, d2, d3, d4, d5, d6, hca, hcb, hsj, hsk, hj, hk⟩
  intro e
  have h1 := hj p
  have h2 := hk p
  rw [e] at h1
  rw [h1] at h2
  simp [d1, d3, d4] at h2
  linarith

/-- **Three invariant rows: two root rows on a perfect matching.** -/
theorem matching_root_rows_of_three (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (hz : (Finset.univ.filter fun j => net.s j = 0).card = 3) :
    ∃ j k : Fin h₁, ∃ p q r s : Fin 4, ∃ ca cb : ℝ,
      j ≠ k ∧ p ≠ q ∧ r ≠ s ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ 0 < ca ∧ 0 < cb ∧
      net.s j = 0 ∧ net.s k = 0 ∧
      (∀ i, net.A j i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0)) ∧
      (∀ i, net.A k i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0)) := by
  rcases matching_roots_of_three net h k0 hk0 hz with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
  · exact matching_rows net 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) r1 r2
  · exact matching_rows net 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) r1 r2
  · exact matching_rows net 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) r1 r2

end MaxCaterpillar.Fiber.WipTwoGate73.R1R
