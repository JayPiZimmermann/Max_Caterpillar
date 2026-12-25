module

public import ExponentialMax.Grammar

@[expose] public section

namespace ExponentialMax
noncomputable section

variable {N : ℕ}

theorem Parse.size {m : Mode N} {a : Code} {L : List (Fin N)} {f : Fn N}
    (h : Parse m a L f) : a.size = L.length := by
  induction h with
  | node _ _ ihl ihr => simp [Code.size, ihl, ihr]; omega
  | stop => rfl
  | @edge _ _ _ _ _ _ _ _ s _ _ iha ihb =>
      rw [Code.size, iha, ihb]
      split <;> simp [Nat.add_comm]
  | empty => rfl
  | more _ _ iha ihb => simp [Code.size, iha, ihb]

theorem Parse.shallow {m : Mode N} {a : Code} {L : List (Fin N)} {f : Fn N}
    (h : Parse m a L f) : f ∈ shallow N := by
  induction h with
  | @node _ _ _ _ _ _ i k _ _ ihl ihr =>
      exact (ExponentialMax.shallow N).add_mem ((ExponentialMax.shallow N).add_mem ihl ihr)
        (nsmul_mem (coord_mem i) k)
  | stop => exact (ExponentialMax.shallow N).zero_mem
  | edge _ _ ha hb =>
      exact (ExponentialMax.shallow N).sub_mem
        ((ExponentialMax.shallow N).add_mem ha hb) (hinge_mem _ _)
  | empty => exact (ExponentialMax.shallow N).zero_mem
  | more _ _ ha hb => exact (ExponentialMax.shallow N).add_mem ha hb

private theorem Parse.tree_root_eq_of_list_eq
    {i j : Fin N} {a : Code} {L R : List (Fin N)} {f g : Fn N}
    (h : Parse (.tree i) a L f) (k : Parse (.tree j) a R g) (hLR : L = R) : i = j := by
  cases h with
  | @node l L₁ f₁ r R₁ g₁ i n hl hr =>
    cases k with
    | @node _ L₂ f₂ _ R₂ g₂ _ _ hl' hr' =>
      have hlen : L₁.length = L₂.length := (Parse.size hl).symm.trans (Parse.size hl')
      have hs := List.append_inj (by simpa [List.append_assoc] using hLR) hlen
      simpa using congrArg List.head? hs.2

private theorem Parse.unique_of_list_eq
    {m : Mode N} {a : Code} {L R : List (Fin N)} {f g : Fn N}
    (h : Parse m a L f) (k : Parse m a R g) (hLR : L = R) : f = g := by
  induction h generalizing R g with
  | @node l L₁ f₁ r R₁ g₁ i n hl _hr ihl ihr =>
    cases k with
    | @node _ L₂ f₂ _ R₂ g₂ j _ hl' hr' =>
      have hlen : L₁.length = L₂.length := (Parse.size hl).symm.trans (Parse.size hl')
      obtain ⟨hL, hrest⟩ := List.append_inj
        (by simpa [List.append_assoc] using hLR) hlen
      have hR : R₁ = R₂ := List.cons.inj hrest |>.2
      rw [ihl hl' hL, ihr hr' hR]
  | stop => cases k; rfl
  | @edge a U f₁ b B h₁ p i s ha hb iha ihb =>
    cases k with
    | @edge _ U₂ f₂ _ B₂ h₂ _ i' _ ha' hb' =>
      have hi : i = i' := Parse.tree_root_eq_of_list_eq ha ha' (by
        cases s
        · have hlen : U.length = U₂.length := (Parse.size ha).symm.trans (Parse.size ha')
          exact (List.append_inj hLR hlen).1
        · have hlen : B.length = B₂.length := (Parse.size hb).symm.trans (Parse.size hb')
          exact (List.append_inj hLR hlen).2)
      subst i'
      cases s
      · have hlen : U.length = U₂.length := (Parse.size ha).symm.trans (Parse.size ha')
        obtain ⟨hU, hB⟩ := List.append_inj hLR hlen
        rw [iha ha' hU, ihb hb' hB]
      · have hlen : B.length = B₂.length := (Parse.size hb).symm.trans (Parse.size hb')
        obtain ⟨hB, hU⟩ := List.append_inj hLR hlen
        rw [iha ha' hU, ihb hb' hB]
  | empty => cases k; rfl
  | @more a U f₁ b B h₁ i ha _hb iha ihb =>
    cases k with
    | @more _ U₂ f₂ _ B₂ h₂ i' ha' hb' =>
      have hlen : U.length = U₂.length := (Parse.size ha).symm.trans (Parse.size ha')
      obtain ⟨hU, hB⟩ := List.append_inj hLR hlen
      have hi : i = i' := Parse.tree_root_eq_of_list_eq ha ha' hU
      subst i'
      rw [iha ha' hU, ihb hb' hB]

theorem Parse.unique {m : Mode N} {a : Code} {L : List (Fin N)} {f g : Fn N}
    (h : Parse m a L f) (k : Parse m a L g) : f = g :=
  Parse.unique_of_list_eq h k rfl

private def Good (L : List (Fin N)) (r : ℕ) (a : Code) : Prop :=
  Valid .forest a ∧ a.marks = r ∧ ∃ f, Parse .forest a L f

private def decode (L : List (Fin N)) (a : Code) : Fn N :=
  Classical.epsilon (fun f => Parse .forest a L f)

private theorem decode_eq {L : List (Fin N)} {a : Code} {f : Fn N}
    (h : Parse .forest a L f) : decode L a = f := by
  classical
  exact Parse.unique (Classical.epsilon_spec ⟨f, h⟩) h

private theorem decode_shallow (L : List (Fin N)) (a : Code)
    (h : Good L r a) : decode L a ∈ shallow N := by
  obtain ⟨_, _, f, hf⟩ := h
  rw [decode_eq hf]
  exact hf.shallow

theorem bank (L : List (Fin N)) (r : ℕ) (K : Finset Code)
    (hK : ∀ a, Valid .forest a → a.size = L.length → a.marks = r → a ∈ K) :
    ∃ U : Finset (Fn N), U.card ≤ K.card ∧
      (∀ f ∈ U, f ∈ shallow N) ∧
      (∀ f, Has .forest L r f → f ∈ U) := by
  classical
  letI : DecidableEq (Fn N) := Classical.decEq _
  letI : DecidablePred (Good L r) := fun a => Classical.propDecidable _
  let V := K.filter (Good L r)
  refine ⟨V.image (decode L), Finset.card_image_le.trans (Finset.card_filter_le _ _), ?_, ?_⟩
  · intro f hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hf
    exact decode_shallow L a (Finset.mem_filter.mp ha).2
  · intro f ⟨a, ha, hva, hmarks⟩
    have haK : a ∈ K := hK a hva ha.size hmarks
    apply Finset.mem_image.mpr
    exact ⟨a, Finset.mem_filter.mpr ⟨haK, hva, hmarks, f, ha⟩, decode_eq ha⟩

end
end ExponentialMax
