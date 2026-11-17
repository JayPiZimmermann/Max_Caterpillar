import research.sN.first_nine.ct.SuppData
import research.sN.first_nine.ct.Util

/-!
# Six-row classification: soundness of the support search (`ct/Supports.lean`, package S)

`leaves 6 []` contains, up to the order of the rows, every list of six admissible supports
satisfying C3 and C4 (`leaves_complete`); the kernel-checked certificate `checkLeaves_all`
carries each leaf to a canonical family, which gives `supportClassification`.
-/

set_option autoImplicit false

noncomputable section

namespace MaxCaterpillar.Frontier.FirstNine.CT

namespace Supp

theorem tb_zero (i : Nat) : tb 0 i = false := by
  rw [tb_eq, Nat.zero_div]; rfl

/-- The empty support satisfies no requirement. -/
theorem sat_zero (q : Nat × Nat) : sat q 0 = false := by
  unfold sat any5
  simp only [tb_zero, Bool.false_and, Bool.or_false, Bool.and_false]

theorem valid_cases {m : Nat} (h : validMaskB m = true) : m = 0 ∨ m ∈ allMasks := by
  unfold validMaskB at h
  rw [Bool.or_eq_true, nbeq_iff, lany_beq_iff] at h
  exact h

theorem valid_mem {m : Nat} (h : validMaskB m = true) : m ∈ 0 :: allMasks := by
  rcases valid_cases h with h | h
  · rw [h]; exact List.mem_cons_self _ _
  · exact List.mem_cons_of_mem _ h

theorem lany_sat_iff (q : Nat × Nat) (l : List Nat) :
    lany (sat q) l = true ↔ ∃ m, m ∈ l ∧ sat q m = true := by
  rw [lany_eq, List.any_eq_true]

theorem cover_iff (l : List Nat) :
    coverB l = true ↔ ∀ q, q ∈ reqs → ∃ m, m ∈ l ∧ sat q m = true := by
  unfold coverB
  rw [lall_eq, List.all_eq_true]
  constructor
  · intro h q hq; exact (lany_sat_iff q l).1 (h q hq)
  · intro h q hq; exact (lany_sat_iff q l).2 (h q hq)

theorem firstUnsat_some (chosen : List Nat) :
    ∀ (qs : List (Nat × Nat)) (q : Nat × Nat), firstUnsat chosen qs = some q →
      q ∈ qs ∧ lany (sat q) chosen = false
  | [], q, h => by rw [firstUnsat_nil] at h; exact Option.noConfusion h
  | q0 :: qs, q, h => by
    rw [firstUnsat_cons] at h
    cases h0 : lany (sat q0) chosen with
    | false =>
      rw [h0] at h
      have hq : q0 = q := Option.some.inj h
      rw [← hq]
      exact ⟨List.mem_cons_self _ _, h0⟩
    | true =>
      rw [h0] at h
      obtain ⟨h1, h2⟩ := firstUnsat_some chosen qs q h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem firstUnsat_none (chosen : List Nat) :
    ∀ (qs : List (Nat × Nat)), firstUnsat chosen qs = none →
      ∀ q, q ∈ qs → lany (sat q) chosen = true
  | [], _, q, hq => absurd hq (List.not_mem_nil q)
  | q0 :: qs, h, q, hq => by
    rw [firstUnsat_cons] at h
    cases h0 : lany (sat q0) chosen with
    | false =>
      rw [h0] at h
      exact Option.noConfusion h
    | true =>
      rw [h0] at h
      rcases List.mem_cons.1 hq with hq | hq
      · rw [hq]; exact h0
      · exact firstUnsat_none chosen qs h q hq

/-- `completions` enumerates every completion by admissible supports. -/
theorem mem_completions :
    ∀ (k : Nat) (chosen ms : List Nat), ms.length = k → (∀ m, m ∈ ms → m ∈ 0 :: allMasks) →
      ms.reverse ++ chosen ∈ completions k chosen
  | 0, chosen, ms, hlen, _ => by
    rw [List.length_eq_zero.1 hlen, completions_zero]
    exact List.mem_singleton_self _
  | k + 1, chosen, [], hlen, _ => by
    exact absurd hlen (Nat.succ_ne_zero k).symm
  | k + 1, chosen, m :: ms, hlen, hms => by
    rw [completions_succ, lbind_eq, List.mem_bind]
    refine ⟨m, hms m (List.mem_cons_self _ _), ?_⟩
    have h := mem_completions k (m :: chosen) ms (Nat.succ.inj hlen)
      (fun x hx => hms x (List.mem_cons_of_mem _ hx))
    rw [List.reverse_cons, List.append_assoc]
    exact h

/-- Completeness of the search, generalized to a partial choice. -/
theorem leaves_complete_aux :
    ∀ (n : Nat) (chosen l : List Nat), chosen.Subperm l → l.length = chosen.length + n →
      (∀ m, m ∈ l → validMaskB m = true) → coverB l = true →
      ∃ leaf, leaf ∈ leaves n chosen ∧ leaf.Perm l
  | 0, chosen, l, hsub, hlen, _, hcov => by
    have hperm : chosen.Perm l := hsub.perm_of_length_le (by rw [hlen]; exact le_refl _)
    refine ⟨chosen, ?_, hperm⟩
    rw [leaves_zero]
    cases hf : firstUnsat chosen reqs with
    | none => exact List.mem_singleton_self _
    | some q =>
      exfalso
      obtain ⟨hq, hno⟩ := firstUnsat_some chosen reqs q hf
      obtain ⟨m, hm, hsat⟩ := (cover_iff l).1 hcov q hq
      have : lany (sat q) chosen = true := (lany_sat_iff q chosen).2 ⟨m, hperm.mem_iff.2 hm, hsat⟩
      rw [hno] at this
      exact Bool.noConfusion this
  | n + 1, chosen, l, hsub, hlen, hval, hcov => by
    rw [leaves_succ]
    cases hf : firstUnsat chosen reqs with
    | none =>
      show ∃ leaf, leaf ∈ completions (n + 1) chosen ∧ leaf.Perm l
      obtain ⟨l', hp, hs⟩ := hsub
      obtain ⟨rest, hrest⟩ := hs.exists_perm_append
      have hl : l.Perm (rest ++ chosen) :=
        hrest.trans ((hp.append_right rest).trans List.perm_append_comm)
      have hrl : rest.length = n + 1 := by
        have h1 : chosen.length + (n + 1) = chosen.length + rest.length := by
          rw [← hlen, Nat.add_comm, ← List.length_append]; exact hl.length_eq
        exact (Nat.add_left_cancel h1).symm
      refine ⟨rest.reverse.reverse ++ chosen, ?_, ?_⟩
      · refine mem_completions (n + 1) chosen rest.reverse ?_ ?_
        · rw [List.length_reverse]; exact hrl
        · intro m hm
          refine valid_mem (hval m ?_)
          exact hl.mem_iff.2 (List.mem_append_left _ (List.mem_reverse.1 hm))
      · rw [List.reverse_reverse]; exact hl.symm
    | some q =>
      show ∃ leaf, leaf ∈ lbind (fun m => leaves n (m :: chosen)) (lfilter (sat q) allMasks)
        ∧ leaf.Perm l
      obtain ⟨hq, hno⟩ := firstUnsat_some chosen reqs q hf
      obtain ⟨m, hm, hsat⟩ := (cover_iff l).1 hcov q hq
      have hnot : m ∉ chosen := by
        intro hmc
        have : lany (sat q) chosen = true := (lany_sat_iff q chosen).2 ⟨m, hmc, hsat⟩
        rw [hno] at this
        exact Bool.noConfusion this
      have hsub' : (m :: chosen).Subperm l := List.cons_subperm_of_not_mem_of_mem hnot hm hsub
      have hmall : m ∈ allMasks := by
        rcases valid_cases (hval m hm) with h0 | h
        · rw [h0, sat_zero] at hsat
          exact Bool.noConfusion hsat
        · exact h
      obtain ⟨leaf, hleaf, hperm⟩ := leaves_complete_aux n (m :: chosen) l hsub'
        (by rw [List.length_cons, hlen]; omega) hval hcov
      refine ⟨leaf, ?_, hperm⟩
      rw [lbind_eq, List.mem_bind]
      refine ⟨m, ?_, hleaf⟩
      rw [lfilter_eq, List.mem_filter]
      exact ⟨hmall, hsat⟩

theorem listBeq_eq : ∀ (l l' : List Nat), listBeq l l' = true → l = l'
  | [], [], _ => rfl
  | [], b :: l', h => by rw [listBeq_nil_cons] at h; exact Bool.noConfusion h
  | a :: l, [], h => by rw [listBeq_cons_nil] at h; exact Bool.noConfusion h
  | a :: l, b :: l', h => by
    rw [listBeq_cons_cons, Bool.and_eq_true, nbeq_iff] at h
    rw [h.1, listBeq_eq l l' h.2]

end Supp

/-- Completeness of the search. -/
theorem leaves_complete (l : List Nat) (hlen : l.length = 6)
    (hval : ∀ m ∈ l, validMaskB m = true) (hcov : coverB l = true) :
    ∃ leaf ∈ leaves 6 [], leaf.Perm l :=
  Supp.leaves_complete_aux 6 [] l (List.nil_subperm) (by rw [hlen]; rfl) hval hcov

theorem checkLeaves_mem (ls : List (List Nat)) (cs : List Nat) (h : checkLeaves ls cs = true) :
    ∀ l ∈ ls, ∃ c, leafOK l c = true := by
  induction ls generalizing cs with
  | nil => intro l hl; exact absurd hl (List.not_mem_nil l)
  | cons l0 ls ih =>
    cases cs with
    | nil => rw [checkLeaves_cons_nil] at h; exact Bool.noConfusion h
    | cons c cs =>
      rw [checkLeaves_cons, Bool.and_eq_true] at h
      intro l hl
      rcases List.mem_cons.1 hl with hl | hl
      · rw [hl]; exact ⟨c, h.1⟩
      · exact ih cs h.2 l hl

theorem leafOK_sound (leaf : List Nat) (c : Nat) (h : leafOK leaf c = true) :
    ∃ σ : List Nat, ordOK σ = true ∧ isort (leaf.map (permMask σ)) ∈ families := by
  revert h
  unfold leafOK
  cases hF : lget? families (Nat.div c 32768) with
  | none => intro h; exact Bool.noConfusion h
  | some F =>
    intro h
    have h' : (ordOK (sigmaOf c) && listBeq (isort (lmap (permMask (sigmaOf c)) leaf)) F) = true :=
      h
    rw [Bool.and_eq_true] at h'
    refine ⟨sigmaOf c, h'.1, ?_⟩
    have he := Supp.listBeq_eq _ _ h'.2
    rw [lmap_eq] at he
    rw [he]
    rw [lget?_eq] at hF
    exact List.get?_mem hF

theorem isort_map_perm (f : Nat → Nat) {l l' : List Nat} (h : l.Perm l') :
    isort (l.map f) = isort (l'.map f) :=
  isort_congr (h.map f)

theorem supportClassification : SupportClassification := by
  intro l hlen hval hcov
  obtain ⟨leaf, hleaf, hperm⟩ := leaves_complete l hlen hval hcov
  obtain ⟨c, hc⟩ := checkLeaves_mem _ _ checkLeaves_all leaf hleaf
  obtain ⟨σ, hσ, hmem⟩ := leafOK_sound leaf c hc
  exact ⟨σ, hσ, by rw [← isort_map_perm (permMask σ) hperm]; exact hmem⟩

end MaxCaterpillar.Frontier.FirstNine.CT

#print axioms MaxCaterpillar.Frontier.FirstNine.CT.leaves_complete
#print axioms MaxCaterpillar.Frontier.FirstNine.CT.checkLeaves_mem
#print axioms MaxCaterpillar.Frontier.FirstNine.CT.leafOK_sound
#print axioms MaxCaterpillar.Frontier.FirstNine.CT.isort_map_perm
#print axioms MaxCaterpillar.Frontier.FirstNine.CT.supportClassification
