import research.sN.first_nine.ct.Util

/-!
# Six-row classification, package B: from a checked profile to the bowtie (`ct/Bowtie.lean`)

* `sigOf_mem_profilesOf`: the sign profile of six zero-sum rows is one of the enumerated
  profiles of its support pattern.
* `isBowtie_of_check`: a profile that passes `checkProfile` without contradiction, with all
  derived equations valid for `ell`, is a bowtie.
* `canonical`: `CheckerSound → ProfilesChecked → Canonical`.

All auxiliary declarations live in the namespace `CT.Bowtie`.
-/

set_option autoImplicit false

noncomputable section

namespace MaxCaterpillar.Frontier.FirstNine.CT

open BigOperators

namespace Bowtie

/-! ## Masks -/

theorem tb_zero (i : Nat) : tb 0 i = false := tb_of_lt (Nat.pos_pow_of_pos i (by norm_num))

theorem mem_nums30 (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 30) : n ∈ nums30 := by
  unfold nums30
  interval_cases n <;> decide

/-- A nonzero vector with zero sum has a negative and a positive entry. -/
theorem exists_neg_pos (a : Point 5) (h0 : ∑ i, a i = 0) (i : Fin 5) (hi : a i ≠ 0) :
    (∃ m, a m < 0) ∧ ∃ m, 0 < a m := by
  constructor
  · by_contra h
    push_neg at h
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => h m)).1 h0 i (Finset.mem_univ i)
    exact hi this
  · by_contra h
    push_neg at h
    have h' : ∑ m, (-a m) = 0 := by rw [Finset.sum_neg_distrib, h0, neg_zero]
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun m _ => neg_nonneg.2 (h m))).1 h' i (Finset.mem_univ i)
    exact hi (neg_eq_zero.1 this)

/-- A mask below `32` without bits is zero. -/
theorem eq_zero_of_tb (m : Nat) (hm : m < 32) (h0 : tb m 0 = false) (h1 : tb m 1 = false)
    (h2 : tb m 2 = false) (h3 : tb m 3 = false) (h4 : tb m 4 = false) : m = 0 := by
  revert h0 h1 h2 h3 h4
  interval_cases m <;> decide

theorem exists_ne_of_suppMask (a : Point 5) (h : suppMask a ≠ 0) : ∃ i, a i ≠ 0 := by
  by_contra hc
  push_neg at hc
  have hb : ∀ i : Fin 5, tb (suppMask a) (i : Nat) = false := by
    intro i
    rw [← Bool.not_eq_true, tb_suppMask]
    exact fun h' => h' (hc i)
  exact h (eq_zero_of_tb _ (maskOf_lt _) (hb 0) (hb 1) (hb 2) (hb 3) (hb 4))

/-- The row lemma of `sigOf_mem_profilesOf`. -/
theorem row_mem (a : Point 5) (h0 : ∑ i, a i = 0) :
    (negMask a, posMask a) ∈ rowChoices (suppMask a) := by
  have hadd := suppMask_eq_add a
  have hlt : suppMask a < 32 := maskOf_lt _
  by_cases hS : suppMask a = 0
  · have hn : negMask a = 0 := by omega
    have hp : posMask a = 0 := by omega
    rw [hS, hn, hp]
    show ((0 : Nat), (0 : Nat)) ∈ [((0 : Nat), (0 : Nat))]
    exact List.mem_singleton_self _
  · obtain ⟨i, hi⟩ := exists_ne_of_suppMask a hS
    obtain ⟨⟨m, hm⟩, ⟨m', hm'⟩⟩ := exists_neg_pos a h0 i hi
    have hn : negMask a ≠ 0 := by
      intro h
      have := (tb_negMask a m).2 hm
      rw [h, tb_zero] at this
      exact Bool.noConfusion this
    have hp : posMask a ≠ 0 := by
      intro h
      have := (tb_posMask a m').2 hm'
      rw [h, tb_zero] at this
      exact Bool.noConfusion this
    have hn1 : 1 ≤ negMask a := Nat.pos_of_ne_zero hn
    have hp1 : 1 ≤ posMask a := Nat.pos_of_ne_zero hp
    have hbeq : Nat.beq (suppMask a) 0 = false := by
      rw [← Bool.not_eq_true, nbeq_iff]; exact hS
    unfold rowChoices
    rw [hbeq, cond_false, lmap_eq, lfilter_eq, List.mem_map]
    refine ⟨negMask a, ?_, ?_⟩
    · rw [List.mem_filter]
      refine ⟨mem_nums30 _ (by omega) (by omega), ?_⟩
      have hsub : ∀ k : Fin 5,
          (!(tb (negMask a) (k : Nat)) || tb (suppMask a) (k : Nat)) = true := by
        intro k
        by_cases hk : a k < 0
        · rw [(tb_suppMask a k).2 (ne_of_lt hk)]; exact Bool.or_true _
        · have : tb (negMask a) (k : Nat) = false := by
            rw [← Bool.not_eq_true, tb_negMask]; exact hk
          rw [this]; rfl
      have hne : nne (negMask a) (suppMask a) = true := by
        rw [nne_iff]; intro h; omega
      unfold all5
      rw [hne]
      have e0 := hsub 0
      have e1 := hsub 1
      have e2 := hsub 2
      have e3 := hsub 3
      have e4 := hsub 4
      change (!(tb (negMask a) 0) || tb (suppMask a) 0) = true at e0
      change (!(tb (negMask a) 1) || tb (suppMask a) 1) = true at e1
      change (!(tb (negMask a) 2) || tb (suppMask a) 2) = true at e2
      change (!(tb (negMask a) 3) || tb (suppMask a) 3) = true at e3
      change (!(tb (negMask a) 4) || tb (suppMask a) 4) = true at e4
      show (true && ((!(tb (negMask a) 0) || tb (suppMask a) 0) &&
        (!(tb (negMask a) 1) || tb (suppMask a) 1) &&
        (!(tb (negMask a) 2) || tb (suppMask a) 2) &&
        (!(tb (negMask a) 3) || tb (suppMask a) 3) &&
        (!(tb (negMask a) 4) || tb (suppMask a) 4))) = true
      rw [e0, e1, e2, e3, e4]; rfl
    · show (negMask a, suppMask a - negMask a) = (negMask a, posMask a)
      have : suppMask a - negMask a = posMask a := by omega
      rw [this]

/-! ## Reading a checked profile -/

theorem lany_eqBeq {q : Nat × Nat} {l : List (Nat × Nat)} (h : lany (eqBeq q) l = true) :
    q ∈ l := by
  rw [lany_eq, List.any_eq_true] at h
  obtain ⟨x, hx, hb⟩ := h
  unfold eqBeq at hb
  rw [Bool.and_eq_true, nbeq_iff, nbeq_iff] at hb
  have : q = x := Prod.ext hb.1 hb.2
  rw [this]; exact hx

theorem prof_cases (n0 p0 n1 p1 n2 p2 n3 p3 n4 p4 n5 p5 : Nat)
    (h : lany (profBeq [(n0, p0), (n1, p1), (n2, p2), (n3, p3), (n4, p4), (n5, p5)])
      bowtieProfiles = true) :
    n0 = 1 ∧ p0 = 2 ∧ n1 = 1 ∧ p1 = 4 ∧ ((n2 = 2 ∧ p2 = 4) ∨ (n2 = 4 ∧ p2 = 2)) ∧
      n3 = 1 ∧ p3 = 8 ∧ n4 = 1 ∧ p4 = 16 ∧ ((n5 = 8 ∧ p5 = 16) ∨ (n5 = 16 ∧ p5 = 8)) := by
  rw [lany_eq] at h
  simp only [bowtieProfiles, List.any_cons, List.any_nil, profBeq_cons_cons, profBeq_nil_nil,
    Bool.or_eq_true, Bool.and_eq_true, nbeq_iff, Bool.or_false, and_true] at h
  tauto

theorem maskSum_five (C : Nat) (a : Point 5) :
    maskSum C a = (if tb C 0 = true then a 0 else 0) + (if tb C 1 = true then a 1 else 0) +
      (if tb C 2 = true then a 2 else 0) + (if tb C 3 = true then a 3 else 0) +
      (if tb C 4 = true then a 4 else 0) := by
  unfold maskSum
  rw [Fin.sum_univ_five]
  rfl

theorem tb_lits :
    (tb 1 0 = true ∧ tb 1 1 = false ∧ tb 1 2 = false ∧ tb 1 3 = false ∧ tb 1 4 = false) ∧
    (tb 2 0 = false ∧ tb 2 1 = true ∧ tb 2 2 = false ∧ tb 2 3 = false ∧ tb 2 4 = false) ∧
    (tb 4 0 = false ∧ tb 4 1 = false ∧ tb 4 2 = true ∧ tb 4 3 = false ∧ tb 4 4 = false) ∧
    (tb 8 0 = false ∧ tb 8 1 = false ∧ tb 8 2 = false ∧ tb 8 3 = true ∧ tb 8 4 = false) ∧
    (tb 16 0 = false ∧ tb 16 1 = false ∧ tb 16 2 = false ∧ tb 16 3 = false ∧
      tb 16 4 = true) := by
  decide

theorem maskSum_1 (a : Point 5) : maskSum 1 a = a 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := tb_lits.1
  rw [maskSum_five, h0, h1, h2, h3, h4]; simp
theorem maskSum_2 (a : Point 5) : maskSum 2 a = a 1 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := tb_lits.2.1
  rw [maskSum_five, h0, h1, h2, h3, h4]; simp
theorem maskSum_4 (a : Point 5) : maskSum 4 a = a 2 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := tb_lits.2.2.1
  rw [maskSum_five, h0, h1, h2, h3, h4]; simp
theorem maskSum_8 (a : Point 5) : maskSum 8 a = a 3 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := tb_lits.2.2.2.1
  rw [maskSum_five, h0, h1, h2, h3, h4]; simp
theorem maskSum_16 (a : Point 5) : maskSum 16 a = a 4 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := tb_lits.2.2.2.2
  rw [maskSum_five, h0, h1, h2, h3, h4]; simp

/-- The equations `e0Eqs` say `ell = e_0`. -/
theorem ell_eq (ell : Point 5) (eqs : List (Nat × Nat))
    (he : lall (fun q => lany (eqBeq q) eqs) e0Eqs = true)
    (heqs : ∀ q ∈ eqs, maskSum q.1 ell = (q.2 : ℝ)) : ell = unitVec 0 := by
  have he' : (lany (eqBeq (1, 1)) eqs && (lany (eqBeq (2, 0)) eqs &&
      (lany (eqBeq (4, 0)) eqs && (lany (eqBeq (8, 0)) eqs &&
        (lany (eqBeq (16, 0)) eqs && true))))) = true := he
  simp only [Bool.and_eq_true, and_true] at he'
  obtain ⟨h1, h2, h3, h4, h5⟩ := he'
  have e0 := heqs _ (lany_eqBeq h1)
  have e1 := heqs _ (lany_eqBeq h2)
  have e2 := heqs _ (lany_eqBeq h3)
  have e3 := heqs _ (lany_eqBeq h4)
  have e4 := heqs _ (lany_eqBeq h5)
  rw [maskSum_1] at e0
  rw [maskSum_2] at e1
  rw [maskSum_4] at e2
  rw [maskSum_8] at e3
  rw [maskSum_16] at e4
  simp only [Nat.cast_one, Nat.cast_zero] at e0 e1 e2 e3 e4
  funext m
  fin_cases m
  · show ell 0 = if (0 : Fin 5) = 0 then 1 else 0
    rw [if_pos rfl]; exact e0
  · show ell 1 = if (1 : Fin 5) = 0 then 1 else 0
    rw [if_neg (by decide)]; exact e1
  · show ell 2 = if (2 : Fin 5) = 0 then 1 else 0
    rw [if_neg (by decide)]; exact e2
  · show ell 3 = if (3 : Fin 5) = 0 then 1 else 0
    rw [if_neg (by decide)]; exact e3
  · show ell 4 = if (4 : Fin 5) = 0 then 1 else 0
    rw [if_neg (by decide)]; exact e4

theorem tb_pow : ∀ i m : Fin 5, tb (2 ^ (i : Nat)) (m : Nat) = true ↔ m = i := by
  decide

/-- A zero-sum row that is negative exactly at `i` and positive exactly at `k` is a positive
multiple of `e_k - e_i`. -/
theorem pair_row (a : Point 5) (i k : Fin 5) (n p : Nat) (hn : negMask a = n)
    (hp : posMask a = p) (hni : n = 2 ^ (i : Nat)) (hpk : p = 2 ^ (k : Nat)) (hik : i ≠ k)
    (h0 : ∑ m, a m = 0) :
    ∃ c : ℝ, 0 < c ∧ a = c • (unitVec k - unitVec i) := by
  have hneg : ∀ m, a m < 0 ↔ m = i := by
    intro m; rw [← tb_negMask, hn, hni]; exact tb_pow i m
  have hpos : ∀ m, 0 < a m ↔ m = k := by
    intro m; rw [← tb_posMask, hp, hpk]; exact tb_pow k m
  have hz : ∀ m, m ≠ i → m ≠ k → a m = 0 := by
    intro m h1 h2
    exact le_antisymm (not_lt.1 (fun h => h2 ((hpos m).1 h)))
      (not_lt.1 (fun h => h1 ((hneg m).1 h)))
  have hsum : ∑ m, a m = a i + a k :=
    Finset.sum_eq_add i k hik (fun m _ hm => hz m hm.1 hm.2)
      (fun h => absurd (Finset.mem_univ i) h) (fun h => absurd (Finset.mem_univ k) h)
  have hi : a i = -a k := by linarith
  refine ⟨a k, (hpos k).2 rfl, ?_⟩
  funext m
  show a m = a k * ((if m = k then 1 else 0) - (if m = i then 1 else 0))
  by_cases h1 : m = i
  · subst h1
    rw [if_neg hik, if_pos rfl, hi]; ring
  · by_cases h2 : m = k
    · subst h2
      rw [if_pos rfl, if_neg h1]; ring
    · rw [if_neg h1, if_neg h2, hz m h1 h2]; ring

end Bowtie

open Bowtie

/-! ## The package theorems -/

/-- The sign profile of zero-sum rows is one of the enumerated profiles of its supports. -/
theorem sigOf_mem_profilesOf (R : Fin 6 → Point 5) (h0 : ∀ k, ∑ i, R k i = 0) :
    sigOf R ∈ profilesOf (suppList R) := by
  rw [sigOf_eq, suppList_eq]
  simp only [profilesOf_cons, profilesOf_nil, lbind_eq, lmap_eq, List.mem_bind, List.mem_map]
  exact ⟨_, row_mem _ (h0 0), _, ⟨_, row_mem _ (h0 1), _, ⟨_, row_mem _ (h0 2), _,
    ⟨_, row_mem _ (h0 3), _, ⟨_, row_mem _ (h0 4), _, ⟨_, row_mem _ (h0 5), _,
      List.mem_singleton_self _, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- A profile that passes the check without contradiction is a bowtie profile with
`ell = e_0`, hence the rows form a bowtie. -/
theorem isBowtie_of_check (R : Fin 6 → Point 5) (ell : Point 5) (h0 : ∀ k, ∑ i, R k i = 0)
    (steps : List Step) (hc : checkProfile (sigOf R) steps = true)
    (hcontra : (runSteps (sigOf R) steps State.init).contra = false)
    (heqs : ∀ q ∈ (runSteps (sigOf R) steps State.init).eqs, maskSum q.1 ell = (q.2 : ℝ)) :
    IsBowtie R ell := by
  unfold checkProfile at hc
  rw [hcontra, Bool.false_or, Bool.and_eq_true] at hc
  obtain ⟨hprof, he⟩ := hc
  have hell : ell = unitVec 0 := ell_eq ell _ he heqs
  rw [sigOf_eq] at hprof
  obtain ⟨n0, p0, n1, p1, h2, n3, p3, n4, p4, h5⟩ := prof_cases _ _ _ _ _ _ _ _ _ _ _ _ hprof
  obtain ⟨c0, hc0, r0⟩ := pair_row (R 0) 0 1 _ _ n0 p0 (by decide) (by decide) (by decide) (h0 0)
  obtain ⟨c1, hc1, r1⟩ := pair_row (R 1) 0 2 _ _ n1 p1 (by decide) (by decide) (by decide) (h0 1)
  obtain ⟨c3, hc3, r3⟩ := pair_row (R 3) 0 3 _ _ n3 p3 (by decide) (by decide) (by decide) (h0 3)
  obtain ⟨c4, hc4, r4⟩ := pair_row (R 4) 0 4 _ _ n4 p4 (by decide) (by decide) (by decide) (h0 4)
  rcases h2 with ⟨n2, p2⟩ | ⟨n2, p2⟩ <;> rcases h5 with ⟨n5, p5⟩ | ⟨n5, p5⟩
  · obtain ⟨c2, hc2, r2⟩ :=
      pair_row (R 2) 1 2 _ _ n2 p2 (by decide) (by decide) (by decide) (h0 2)
    obtain ⟨c5, hc5, r5⟩ :=
      pair_row (R 5) 3 4 _ _ n5 p5 (by decide) (by decide) (by decide) (h0 5)
    refine ⟨![0, 2, 1, 4, 3], ![1, 0, 4, 3, 2, 5], ![c1, c0, c4, c3, c2, c5],
      by decide, by decide, ?_, hell, ?_⟩
    · intro k; fin_cases k
      exacts [hc1, hc0, hc4, hc3, hc2, hc5]
    · intro k; fin_cases k
      exacts [r1, r0, r4, r3, r2, r5]
  · obtain ⟨c2, hc2, r2⟩ :=
      pair_row (R 2) 1 2 _ _ n2 p2 (by decide) (by decide) (by decide) (h0 2)
    obtain ⟨c5, hc5, r5⟩ :=
      pair_row (R 5) 4 3 _ _ n5 p5 (by decide) (by decide) (by decide) (h0 5)
    refine ⟨![0, 2, 1, 3, 4], ![1, 0, 3, 4, 2, 5], ![c1, c0, c3, c4, c2, c5],
      by decide, by decide, ?_, hell, ?_⟩
    · intro k; fin_cases k
      exacts [hc1, hc0, hc3, hc4, hc2, hc5]
    · intro k; fin_cases k
      exacts [r1, r0, r3, r4, r2, r5]
  · obtain ⟨c2, hc2, r2⟩ :=
      pair_row (R 2) 2 1 _ _ n2 p2 (by decide) (by decide) (by decide) (h0 2)
    obtain ⟨c5, hc5, r5⟩ :=
      pair_row (R 5) 3 4 _ _ n5 p5 (by decide) (by decide) (by decide) (h0 5)
    refine ⟨![0, 1, 2, 4, 3], ![0, 1, 4, 3, 2, 5], ![c0, c1, c4, c3, c2, c5],
      by decide, by decide, ?_, hell, ?_⟩
    · intro k; fin_cases k
      exacts [hc0, hc1, hc4, hc3, hc2, hc5]
    · intro k; fin_cases k
      exacts [r0, r1, r4, r3, r2, r5]
  · obtain ⟨c2, hc2, r2⟩ :=
      pair_row (R 2) 2 1 _ _ n2 p2 (by decide) (by decide) (by decide) (h0 2)
    obtain ⟨c5, hc5, r5⟩ :=
      pair_row (R 5) 4 3 _ _ n5 p5 (by decide) (by decide) (by decide) (h0 5)
    refine ⟨![0, 1, 2, 3, 4], ![0, 1, 3, 4, 2, 5], ![c0, c1, c3, c4, c2, c5],
      by decide, by decide, ?_, hell, ?_⟩
    · intro k; fin_cases k
      exacts [hc0, hc1, hc3, hc4, hc2, hc5]
    · intro k; fin_cases k
      exacts [r0, r1, r3, r4, r2, r5]

theorem canonical (hCS : CheckerSound) (hPC : ProfilesChecked) : Canonical := by
  intro R ell h0 hF hfam
  obtain ⟨steps, hs⟩ := hPC (suppList R) hfam (sigOf R) (sigOf_mem_profilesOf R h0)
  obtain ⟨hc, he⟩ := hCS R ell h0 hF steps
  exact isBowtie_of_check R ell h0 steps hs hc he

end MaxCaterpillar.Frontier.FirstNine.CT

#print axioms MaxCaterpillar.Frontier.FirstNine.CT.sigOf_mem_profilesOf
#print axioms MaxCaterpillar.Frontier.FirstNine.CT.isBowtie_of_check
#print axioms MaxCaterpillar.Frontier.FirstNine.CT.canonical
