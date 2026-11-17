import research.sN.wip_counts.normal73z2.arch.Tail
import research.sN.wip_counts.normal73z2.arch.SevenRows

/-! # The three second-hidden-layer neurons of an exact `(h₁, 3)` network

* `exists_free_pair_of_card_lt_six` : with fewer than six translation-invariant
  first-hidden-layer rows, some pair `{a, b}` has no translation-invariant row that is a
  nonzero multiple of `e_a - e_b`.
* `three_roles` : in an exact bias-free network with three second-hidden-layer neurons and
  such a pair, the three neurons are
  `n` (positive slope along `+1`, positive output weight),
  `m` (positive slope along `-1`, negative output weight),
  `c` (zero slope along `+1`, positive output weight), and `c` or `n` has zero slope
  along `-1`.
* `max4_7_3_roles` : this holds for every exact `Network 4 7 3`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipNormal73z2.C73

open BigOperators
open MaxCaterpillar.Frontier

variable {h₁ h₂ : ℕ}

lemma card_pairs :
    ({{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))).card = 6 := by
  decide

/-- A translation-invariant row with zero `c`- and `d`-entries and different `a`- and
`b`-entries has support exactly `{a, b}`. -/
lemma support_eq_pair (A : Point 4) (a b c d : Fin 4) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (hsum : A a + A b + A c + A d = 0) (hc : A c = 0) (hd : A d = 0) (hne : A a ≠ A b) :
    (Finset.univ.filter fun i => A i ≠ 0) = {a, b} := by
  have ha : A a ≠ 0 := by
    intro h0
    apply hne
    linarith
  have hb : A b ≠ 0 := by
    intro h0
    apply hne
    linarith
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  rcases hcov i with rfl | rfl | rfl | rfl
  · simp [ha]
  · simp [hb]
  · simp [hc, hac.symm, hbc.symm]
  · simp [hd, had.symm, hbd.symm]

/-- The hypothesis of `exists_pos_zero_tail` for the pair `{a, b}`. -/
def FreePair (net : ZNet 4 h₁ h₂) (a b c d : Fin 4) : Prop :=
  ∀ j, net.s j = 0 → net.A j c = 0 → net.A j d = 0 → net.A j a = net.A j b

lemma mem_image_of_not_freePair (net : ZNet 4 h₁ h₂) (a b c d : Fin 4) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (hsum : ∀ A : Point 4, ∑ i, A i = A a + A b + A c + A d)
    (hnot : ¬ FreePair net a b c d) :
    ({a, b} : Finset (Fin 4)) ∈ (Finset.univ.filter fun j => net.s j = 0).image
      (fun j => Finset.univ.filter fun i => net.A j i ≠ 0) := by
  unfold FreePair at hnot
  push_neg at hnot
  obtain ⟨j, hs, hc, hd, hne⟩ := hnot
  rw [Finset.mem_image]
  refine ⟨j, by simp [hs], ?_⟩
  refine support_eq_pair (net.A j) a b c d hac had hbc hbd hcov ?_ hc hd hne
  rw [← hsum]
  exact hs

/-- With fewer than six translation-invariant first-hidden-layer rows, some pair of
coordinates is free. -/
theorem exists_free_pair_of_card_lt_six (net : ZNet 4 h₁ h₂)
    (hz : (Finset.univ.filter fun j => net.s j = 0).card < 6) :
    ∃ a b c d : Fin 4, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      (∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d) ∧ FreePair net a b c d := by
  by_cases h01 : FreePair net 0 1 2 3
  · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, h01⟩
  by_cases h02 : FreePair net 0 2 1 3
  · exact ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, h02⟩
  by_cases h03 : FreePair net 0 3 1 2
  · exact ⟨0, 3, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, h03⟩
  by_cases h12 : FreePair net 1 2 0 3
  · exact ⟨1, 2, 0, 3, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, h12⟩
  by_cases h13 : FreePair net 1 3 0 2
  · exact ⟨1, 3, 0, 2, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, h13⟩
  by_cases h23 : FreePair net 2 3 0 1
  · exact ⟨2, 3, 0, 1, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, h23⟩
  exfalso
  have m01 := mem_image_of_not_freePair net 0 1 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun A => by rw [Fin.sum_univ_four]) h01
  have m02 := mem_image_of_not_freePair net 0 2 1 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun A => by rw [Fin.sum_univ_four]; ring) h02
  have m03 := mem_image_of_not_freePair net 0 3 1 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun A => by rw [Fin.sum_univ_four]; ring) h03
  have m12 := mem_image_of_not_freePair net 1 2 0 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun A => by rw [Fin.sum_univ_four]; ring) h12
  have m13 := mem_image_of_not_freePair net 1 3 0 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun A => by rw [Fin.sum_univ_four]; ring) h13
  have m23 := mem_image_of_not_freePair net 2 3 0 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun A => by rw [Fin.sum_univ_four]; ring) h23
  have hsub : ({{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) ⊆
      (Finset.univ.filter fun j => net.s j = 0).image
        (fun j => Finset.univ.filter fun i => net.A j i ≠ 0) := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
    · exact m01
    · exact m02
    · exact m03
    · exact m12
    · exact m13
    · exact m23
  have h1 := Finset.card_le_of_subset hsub
  have h2 := Finset.card_image_le (s := Finset.univ.filter fun j => net.s j = 0)
    (f := fun j => Finset.univ.filter fun i => net.A j i ≠ 0)
  rw [card_pairs] at h1
  exact absurd (lt_of_le_of_lt (h1.trans h2) hz) (lt_irrefl 6)

lemma fin3_cases : ∀ n m c k : Fin 3, n ≠ m → n ≠ c → m ≠ c → k = n ∨ k = m ∨ k = c := by
  decide

/-- **The roles of the three second-hidden-layer neurons.** -/
theorem three_roles (net : ZNet 4 h₁ 3) (h : ∀ x, net.eval x = Maximum 4 x)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d) (hfree : FreePair net a b c d) :
    ∃ n m k : Fin 3, n ≠ m ∧ n ≠ k ∧ m ≠ k ∧
      0 < net.Tp n ∧ 0 < net.d n ∧
      0 < net.negIn.Tp m ∧ net.d m < 0 ∧
      net.Tp k = 0 ∧ 0 < net.d k ∧
      (net.negIn.Tp k = 0 ∨ net.negIn.Tp n = 0) := by
  obtain ⟨hsl, -⟩ := net.max_plus h
  obtain ⟨hsl', -⟩ := net.max_minus h
  obtain ⟨n, hTn, hdn⟩ := exists_pos_term net.d net.Tp (by
    unfold ZNet.slope at hsl; rw [hsl]; norm_num)
  obtain ⟨m, hTm', hdm⟩ := exists_neg_term net.d net.negIn.Tp (by
    unfold ZNet.slope at hsl'; simp only [ZNet.negIn] at hsl' ⊢; rw [hsl']; norm_num)
  obtain ⟨⟨k, hTk, hdk⟩, ⟨k', hTk', hdk'⟩⟩ :=
    exists_pos_zero_tail net h a b c d hab hac had hbc hbd hcd hcov hfree
  have hnm : n ≠ m := fun e => by rw [e] at hdn; linarith
  have hnk : n ≠ k := fun e => by rw [e] at hTn; linarith
  have hmk : m ≠ k := fun e => by rw [e] at hdm; linarith
  refine ⟨n, m, k, hnm, hnk, hmk, hTn, hdn, hTm', hdm, hTk, hdk, ?_⟩
  rcases fin3_cases n m k k' hnm hnk hmk with e | e | e
  · right
    rw [← e]
    exact hTk'
  · exfalso
    rw [e] at hdk'
    linarith
  · left
    rw [← e]
    exact hTk'

/-- **Roles for every exact network with three second-hidden-layer neurons and fewer than six
translation-invariant first-hidden-layer rows** (any first width). Here `net.toZ` is the
network without its biases (`Network.toZ_eval_of_max`), `Tp` the slope of a
second-hidden-layer preactivation along `+1` and `negIn.Tp` its slope along `-1`. -/
theorem max4_roles_of_few_invariant_rows (net : Network 4 h₁ 3)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hcard : (Finset.univ.filter fun j : Fin h₁ => ∑ i, net.W₁ j i = 0).card < 6) :
    ∃ n m k : Fin 3, n ≠ m ∧ n ≠ k ∧ m ≠ k ∧
      0 < net.toZ.Tp n ∧ 0 < net.w₃ n ∧
      0 < net.toZ.negIn.Tp m ∧ net.w₃ m < 0 ∧
      net.toZ.Tp k = 0 ∧ 0 < net.w₃ k ∧
      (net.toZ.negIn.Tp k = 0 ∨ net.toZ.negIn.Tp n = 0) := by
  have hz := net.toZ_eval_of_max hnet
  have hcard' : (Finset.univ.filter fun j => net.toZ.s j = 0).card < 6 := hcard
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hcov, hfree⟩ :=
    exists_free_pair_of_card_lt_six net.toZ hcard'
  exact three_roles net.toZ hz a b c d hab hac had hbc hbd hcd hcov hfree

/-- **Every exact (7,3) network has the three roles.** -/
theorem max4_7_3_roles (net : Network 4 7 3) (hnet : ∀ x, net.eval x = Maximum 4 x) :
    ∃ n m k : Fin 3, n ≠ m ∧ n ≠ k ∧ m ≠ k ∧
      0 < net.toZ.Tp n ∧ 0 < net.w₃ n ∧
      0 < net.toZ.negIn.Tp m ∧ net.w₃ m < 0 ∧
      net.toZ.Tp k = 0 ∧ 0 < net.w₃ k ∧
      (net.toZ.negIn.Tp k = 0 ∨ net.toZ.negIn.Tp n = 0) := by
  obtain ⟨p, z, n, -, hzdef, -, -, -, -, -, -, -, hz5, -⟩ :=
    C74.max4_seven_rows_pattern net hnet
  refine max4_roles_of_few_invariant_rows net hnet ?_
  rw [← hzdef]
  exact Nat.lt_succ_of_le hz5

end MaxCaterpillar.Fiber.WipNormal73z2.C73
