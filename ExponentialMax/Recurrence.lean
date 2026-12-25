module

public import ExponentialMax.Pack
public import ExponentialMax.Average
public import ExponentialMax.Difference

@[expose] public section


namespace ExponentialMax
noncomputable section

variable {N : ℕ}
private theorem telescope {α : Type} (w : List α) (F : α → Fn N)
    (W : Submodule ℚ (Fn N))
    (h : ∀ p i j q, w = p ++ i :: j :: q → F i - F j ∈ W) :
    ∀ i ∈ w, ∀ j ∈ w, F i - F j ∈ W := by
  induction w with
  | nil => simp
  | cons a l ih =>
    have ht := ih (fun p i j q e => h (a :: p) i j q (by rw [e]; rfl))
    have ha : ∀ b ∈ l, F a - F b ∈ W := by
      intro b hb
      cases l with
      | nil => cases hb
      | cons c m =>
        simpa using W.add_mem (h [] a c m rfl) (ht c (by simp) b hb)
    intro i hi j hj
    rcases List.mem_cons.mp hi with rfl | hi₁ <;> rcases List.mem_cons.mp hj with rfl | hj₁
    · simp
    · exact ha _ hj₁
    · simpa using W.neg_mem (ha _ hi₁)
    · exact ht _ hi₁ _ hj₁

private theorem remove {p q : List (Fin N)} {i : Fin N}
    (h : (p ++ i :: q).Nodup) :
    (p ++ q).Nodup ∧ (p ++ i :: q).toFinset.erase i = (p ++ q).toFinset := by
  have hd := List.nodup_append.mp h
  have hp : i ∉ p.toFinset := fun hi =>
    hd.2.2 i (List.mem_toFinset.mp hi) i (by simp) rfl
  have hq : i ∉ q.toFinset := fun hi =>
    (List.nodup_cons.mp hd.2.1).1 (List.mem_toFinset.mp hi)
  constructor
  · exact h.sublist ((List.Sublist.cons i (List.Sublist.refl q)).append_left p)
  · rw [List.toFinset_append, List.toFinset_cons, Finset.erase_union_distrib,
      Finset.erase_insert hq, Finset.erase_eq_of_notMem hp, List.toFinset_append]

/-- At each step either one ordinary root is removed or the rate drops by one.
Differences along the list suffice to recover all the excesses and, at
positive rate, the negative of the level. -/
theorem Pack.expand (u : Fn N) (W : Submodule ℚ (Fn N)) (hsh : shallow N ≤ W)
    (L : List (Fin N)) (R : ℕ)
    (hW : ∀ g, Has .forest L R g → (fun x => relu ((u + g) x)) ∈ W)
    {w : List (Fin N)} {k r : ℕ} {f : Fn N}
    (h : Pack w L k f) (hn : w.Nodup) (hk : k + r = R) (ht : u + f ∈ W) :
    (∀ i ∈ w.toFinset, excess w.toFinset r i (u + f) ∈ W) ∧
      (r ≠ 0 → fixed w.toFinset r (u + f) ∈ W) := by
  classical
  suffices ∀ d : ℕ, ∀ {w : List (Fin N)} {k r : ℕ} {f : Fn N},
      w.length + r = d → Pack w L k f → w.Nodup → k + r = R → u + f ∈ W →
      (∀ i ∈ w.toFinset, excess w.toFinset r i (u + f) ∈ W) ∧
        (r ≠ 0 → fixed w.toFinset r (u + f) ∈ W) from this _ rfl h hn hk ht
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro w k r f hd h hn hk ht
    let F (i : Fin N) := excess w.toFinset r i (u + f)
    have pair : ∀ p i j q, w = p ++ i :: j :: q → F i - F j ∈ W := by
      intro p i j q he
      dsimp [F]
      subst w
      have hi : i ∈ (p ++ i :: j :: q).toFinset := by simp
      have hj : j ∈ (p ++ i :: j :: q).toFinset := by simp
      have hne : i ≠ j := by
        have hno := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
        exact fun hij => hno (by simp [hij])
      rw [excess_sub_excess r _ hi hj hne]
      obtain ⟨hl,el⟩ := remove (p := p ++ [i]) (q := q) (i := j) (by simpa using hn)
      simp only [List.append_assoc, List.singleton_append] at hl el
      obtain ⟨hr,er⟩ := remove hn
      rw [el, er, add_sub_assoc, add_sub_assoc]
      have hleft := ih ((p ++ i :: q).length + r) (by simp at hd ⊢; omega)
        rfl h.left hl hk (by rw [← add_sub_assoc]; exact W.sub_mem ht (hsh (hinge_mem j i)))
      have hright := ih ((p ++ j :: q).length + r) (by simp at hd ⊢; omega)
        rfl h.right hr hk (by rw [← add_sub_assoc]; exact W.sub_mem ht (hsh (hinge_mem i j)))
      exact W.sub_mem (hleft.1 i (by simp)) (hright.1 j (by simp))
    have allPairs := telescope w F W pair
    refine recover _ _ _ W ht ?_ ?_ ?_
    · intro hr
      have he : k = R := by omega
      exact hW f (he ▸ h.finish)
    · exact fun i hi j hj => allPairs i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj)
    · intro hr i hi
      obtain ⟨p,j,hw⟩ := (List.eq_nil_or_concat w).resolve_left (by
        intro he; simp [he] at hi)
      rw [List.concat_eq_append] at hw
      have hdif : excess w.toFinset r i (u + f) - excess w.toFinset r j (u + f) ∈ W :=
        allPairs i (List.mem_toFinset.mp hi) j (by simp [hw])
      suffices he : excess w.toFinset r j (u + f) - fixed w.toFinset r (u + f) ∈ W by
        simpa using W.add_mem hdif he
      subst w
      cases r with
      | zero => contradiction
      | succ r =>
        rw [excess_sub_fixed r _ (by simp : j ∈ (p ++ [j]).toFinset), add_assoc]
        have hl := ih ((p ++ [j]).length + r) (by omega)
          rfl h.mark hn (by omega) (by rw [← add_assoc]; exact W.add_mem ht (hsh (coord_mem j)))
        obtain ⟨hp,he⟩ := remove hn
        rw [List.append_nil] at hp he
        rw [he]
        have hd' := ih (p.length + (r+1)) (by simp at hd; omega) rfl h.drop hp hk ht
        exact W.sub_mem (hl.1 j (by simp)) (hd'.2 (by omega))

end
end ExponentialMax
