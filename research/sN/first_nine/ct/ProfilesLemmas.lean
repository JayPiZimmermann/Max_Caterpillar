import research.sN.first_nine.ct.Core

/-!
# Six-row classification: from the chunk theorems to a family (`ct/ProfilesLemmas.lean`)

Hand-written lemmas used by the generated file `ct/Profiles.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace MaxCaterpillar.Frontier.FirstNine.CT

/-- A positional check that succeeds gives a step list for every profile of the list. -/
theorem checkAllEnc_mem : ∀ (Ms : List (List SRow)) (cs : List Nat), checkAllEnc Ms cs = true →
    ∀ M ∈ Ms, ∃ steps : List Step, checkProfile M steps = true
  | [], _, _, M, hM => absurd hM (List.not_mem_nil M)
  | _ :: _, [], h, _, _ => by
    rw [checkAllEnc_cons_nil] at h
    exact absurd h (by decide)
  | M0 :: Ms, c :: cs, h, M, hM => by
    rw [checkAllEnc_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hM with rfl | hM'
    · exact ⟨_, h.1⟩
    · exact checkAllEnc_mem Ms cs h.2 M hM'

theorem lt_length_of_get? {α : Type} {l : List α} {i : Nat} {x : α} (h : l.get? i = some x) :
    i < l.length := by
  by_contra hge
  rw [List.get?_eq_none.2 (not_lt.1 hge)] at h
  exact Option.noConfusion h

/-- Every element of a list lies in one of its chunks of length `len`. -/
theorem mem_chunk {α : Type} (l : List α) (len : Nat) (hlen : 0 < len) (M : α) (hM : M ∈ l) :
    ∃ c, c * len < l.length ∧ M ∈ ltake (ldrop l (c * len)) len := by
  obtain ⟨i, hi⟩ := List.mem_iff_get?.1 hM
  refine ⟨i / len, lt_of_le_of_lt (Nat.div_mul_le_self i len) (lt_length_of_get? hi), ?_⟩
  rw [ltake_eq, ldrop_eq]
  apply List.get?_mem (n := i % len)
  have e : i / len * len + i % len = i := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod i len
  rw [List.get?_take (Nat.mod_lt i hlen), List.get?_drop, e]
  exact hi

/-- An element of a list is one of its entries `lgetD l n d` with `n` in range. -/
theorem mem_lgetD {α : Type} (l : List α) (d x : α) (hx : x ∈ l) :
    ∃ n, n < l.length ∧ lgetD l n d = x := by
  obtain ⟨n, hn⟩ := List.mem_iff_get?.1 hx
  refine ⟨n, lt_length_of_get? hn, ?_⟩
  rw [lgetD_eq, List.getD_eq_get?, hn]
  rfl

/-- The chunks `[c * 432, c * 432 + 432)`, `c < n`, cover a family with `N ≤ n * 432` profiles. -/
theorem family_cover (f N n : Nat) (hlen : llen (profilesOf (lgetD families f [])) = N)
    (hn : N ≤ n * 432)
    (h : ∀ c, c < n → ∃ cs : List Nat, checkAllEnc (chunkOf f (c * 432) 432) cs = true) :
    ∀ M ∈ profilesOf (lgetD families f []), ∃ steps : List Step, checkProfile M steps = true := by
  intro M hM
  obtain ⟨c, hc, hmem⟩ := mem_chunk _ 432 (by decide) M hM
  rw [← llen_eq, hlen] at hc
  have hcn : c < n := by
    by_contra hge
    have h1 : n * 432 ≤ c * 432 := Nat.mul_le_mul_right 432 (not_lt.1 hge)
    exact absurd (lt_of_lt_of_le hc (le_trans hn h1)) (lt_irrefl _)
  obtain ⟨cs, hcs⟩ := h c hcn
  exact checkAllEnc_mem _ _ hcs M hmem

theorem families_length : families.length = 46 := rfl

end MaxCaterpillar.Frontier.FirstNine.CT
