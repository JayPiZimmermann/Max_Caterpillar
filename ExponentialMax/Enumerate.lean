module

public import ExponentialMax.Lists

@[expose] public section

namespace ExponentialMax
noncomputable section

private theorem mem_nodeList {a b : Code} {k : ℕ} {l r : List Code} {ks : List ℕ}
    (ha : a ∈ l) (hb : b ∈ r) (hk : k ∈ ks) :
    Code.node a b k ∈ nodeList l r ks := by
  apply List.mem_flatMap.mpr
  exact ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨k, hk, rfl⟩⟩⟩

private theorem mem_consList {a b : Code} {s t : List Code}
    (ha : a ∈ s) (hb : b ∈ t) : Code.cons a b ∈ consList s t := by
  simp [consList, ha, hb]

private theorem tree_size_pos {a : Code} (h : Valid .tree a) : 0 < a.size := by
  cases h
  simp [Code.size]

mutual
  private theorem plainTree_mem {a : Code} (h : Valid .tree a)
      (hm : a.marks = 0) {d : ℕ} (hd : 2 * a.size ≤ d) :
      a ∈ plainTree d := by
    cases h with
    | @node l r k hl hr hml =>
      cases d with
      | zero => simp [Code.size] at hd
      | succ d =>
        have hmr : r.marks = 0 := by
          simp only [Code.marks, hml, zero_add] at hm
          omega
        have hk : k = 0 := by
          simp only [Code.marks, hml, zero_add] at hm
          omega
        have il := plainArm_mem hl hml (d := d) (by
          simp [Code.size] at hd ⊢
          omega)
        have ir := plainArm_mem hr hmr (d := d) (by
          simp [Code.size] at hd ⊢
          omega)
        subst k
        simpa [plainTree] using mem_nodeList il ir (by simp : 0 ∈ [0])

  private theorem plainArm_mem {a : Code} (h : Valid .arm a)
      (hm : a.marks = 0) {d : ℕ} (hd : 2 * a.size + 1 ≤ d) :
      a ∈ plainArm d := by
    cases h with
    | stop => cases d <;> simp [plainArm]
    | @edge a b ha hb hmb =>
      cases d with
      | zero => simp at hd
      | succ d =>
        have hma : a.marks = 0 := by
          simp only [Code.marks, hmb, add_zero] at hm
          exact hm
        have ia := plainTree_mem ha hma (d := d) (by
          simp [Code.size] at hd ⊢
          omega)
        have ib := plainArm_mem hb hmb (d := d) (by
          have hpos := tree_size_pos ha
          simp [Code.size] at hd ⊢
          omega)
        simp [plainArm, mem_consList ia ib]

  private theorem tree_mem {a : Code} (h : Valid .tree a)
      {d : ℕ} (hd : 2 * a.size + a.marks ≤ d) :
      a ∈ trees d := by
    cases h with
    | @node l r k hl hr hml =>
      cases d with
      | zero => simp [Code.size] at hd
      | succ d =>
        have il := plainArm_mem hl hml (d := d) (by
          simp [Code.size, Code.marks, hml] at hd ⊢
          omega)
        have ir := arm_mem hr (d := d) (by
          simp [Code.size, Code.marks, hml] at hd ⊢
          omega)
        have ik : k < d + 1 := by
          simp [Code.size, Code.marks, hml] at hd
          omega
        simpa [trees] using mem_nodeList il ir (List.mem_range.mpr ik)

  private theorem arm_mem {a : Code} (h : Valid .arm a)
      {d : ℕ} (hd : 2 * a.size + a.marks + 1 ≤ d) :
      a ∈ arms d := by
    cases h with
    | stop => cases d <;> simp [arms]
    | @edge a b ha hb hmb =>
      cases d with
      | zero => simp at hd
      | succ d =>
        have hpos := tree_size_pos ha
        have ia := tree_mem ha (d := d) (by
          simp [Code.size, Code.marks, hmb] at hd ⊢
          omega)
        have ib := plainArm_mem hb hmb (d := d) (by
          simp [Code.size] at hd ⊢
          omega)
        simp [arms, mem_consList ia ib]

  private theorem forest_mem {a : Code} (h : Valid .forest a)
      {d : ℕ} (hd : 2 * a.size + a.marks + 1 ≤ d) :
      a ∈ forests d := by
    cases h with
    | empty => cases d <;> simp [forests]
    | @more a b ha hb =>
      cases d with
      | zero => simp at hd
      | succ d =>
        have hpos := tree_size_pos ha
        have ia := tree_mem ha (d := d) (by
          simp [Code.size, Code.marks] at hd ⊢
          omega)
        have ib := forest_mem hb (d := d) (by
          simp [Code.size, Code.marks] at hd ⊢
          omega)
        simp [forests, mem_consList ia ib]
end

theorem mem_forests {a : Code} {d : ℕ} (h : Valid .forest a)
    (hd : 2 * a.size + a.marks + 1 ≤ d) : a ∈ forests d :=
  forest_mem h hd

end
end ExponentialMax
