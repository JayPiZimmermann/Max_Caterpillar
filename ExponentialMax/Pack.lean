module

public import ExponentialMax.Grammar

@[expose] public section

namespace ExponentialMax
noncomputable section

variable {N : ℕ}

private theorem tree_single (i : Fin N) :
    Has (.tree i) [i] 0 0 := by
  refine ⟨.node .nil .nil 0, ?_, ?_, by simp [Code.marks]⟩
  · simpa using Parse.node (k := 0) Parse.stop Parse.stop
  · exact Valid.node Valid.stop Valid.stop rfl

private theorem forest_empty : Has (.forest : Mode N) [] 0 0 :=
  ⟨.nil, Parse.empty, Valid.empty, rfl⟩

private theorem forest_more {i : Fin N} {U V : List (Fin N)} {k l : ℕ}
    {f g : Fn N} (ha : Has (.tree i) U k f) (hb : Has .forest V l g) :
    Has .forest (U ++ V) (k + l) (f + g) := by
  obtain ⟨a, ha, va, hma⟩ := ha
  obtain ⟨b, hb, vb, hmb⟩ := hb
  refine ⟨.cons a b, Parse.more ha hb, Valid.more va vb, ?_⟩
  simp [Code.marks, hma, hmb]

private theorem tree_marks_zero_parts {i : Fin N} {a : Code} {U : List (Fin N)}
    {f : Fn N} (ha : Parse (.tree i) a U f) (va : Valid .tree a)
    (hm : a.marks = 0) :
    ∃ l r k L R g h,
      a = .node l r k ∧ U = L ++ [i] ++ R ∧ f = g + h + k • X i ∧
      Parse (.arm i false) l L g ∧ Parse (.arm i true) r R h ∧
      Valid .arm l ∧ Valid .arm r ∧ l.marks = 0 ∧ r.marks = 0 ∧ k = 0 := by
  cases ha with
  | @node l L g r R h _ k hl hr =>
      cases va with
      | node vl vr hml =>
          have hmr : r.marks = 0 := by
            simp only [Code.marks] at hm
            omega
          have hk : k = 0 := by
            simp only [Code.marks] at hm
            omega
          exact ⟨l, r, k, L, R, g, h, rfl, rfl, rfl, hl, hr, vl, vr,
            hml, hmr, hk⟩

private theorem tree_left {i j : Fin N} {U V : List (Fin N)} {k : ℕ}
    {f g : Fn N} (ha : Has (.tree i) U 0 f) (hb : Has (.tree j) V k g) :
    Has (.tree i) (U ++ V) k (f + g - edge j i) := by
  obtain ⟨a, pa, va, hma⟩ := ha
  obtain ⟨b, pb, vb, hmb⟩ := hb
  obtain ⟨l, r, n, L, R, u, v, rfl, rfl, rfl, pl, pr, vl, vr,
    hml, hmr, rfl⟩ := tree_marks_zero_parts pa va hma
  let r' := Code.cons b r
  have pr' : Parse (.arm i true) r' (R ++ V) (g + v - edge j i) := by
    simpa [r', add_comm g v] using
      (Parse.edge (s := true) (p := i) pb pr)
  have vr' : Valid .arm r' := by
    exact Valid.edge vb vr hmr
  have vt : Valid .tree (.node l r' 0) := Valid.node vl vr' hml
  refine ⟨.node l r' 0, ?_, vt, ?_⟩
  · convert Parse.node pl pr' using 1
    · simp [List.append_assoc]
    · ext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Nat.cast_zero,
        zero_mul, add_zero]
      ring
  · simp only [Code.marks, r']
    rw [hml, hmb, hmr]
    omega

private theorem tree_right {i j : Fin N} {U V : List (Fin N)} {k : ℕ}
    {f g : Fn N} (ha : Has (.tree i) U 0 f) (hb : Has (.tree j) V k g) :
    Has (.tree j) (U ++ V) k (f + g - edge i j) := by
  obtain ⟨a, pa, va, hma⟩ := ha
  obtain ⟨b, pb, vb, hmb⟩ := hb
  cases pb with
  | @node l L u r R v _ n pl pr =>
      cases vb with
      | node vl vr hml =>
          let l' := Code.cons a l
          have pl' : Parse (.arm j false) l' (U ++ L) (f + u - edge i j) := by
            simpa [l'] using (Parse.edge (s := false) (p := j) pa pl)
          have vl' : Valid .arm l' := Valid.edge va vl hml
          have hz : l'.marks = 0 := by simp [l', Code.marks, hma, hml]
          have vt : Valid .tree (.node l' r n) := Valid.node vl' vr hz
          refine ⟨.node l' r n, ?_, vt, ?_⟩
          · convert Parse.node pl' pr using 1
            · simp [List.append_assoc]
            · ext x
              simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
              ring
          · simpa [Code.marks, l', hma] using hmb

private theorem tree_mark {i : Fin N} {U : List (Fin N)} {k : ℕ} {f : Fn N}
    (ha : Has (.tree i) U k f) : Has (.tree i) U (k + 1) (f + X i) := by
  obtain ⟨a, pa, va, hma⟩ := ha
  cases pa with
  | @node l L u r R v _ n pl pr =>
      cases va with
      | node vl vr hml =>
          refine ⟨.node l r (n + 1), ?_, Valid.node vl vr hml, ?_⟩
          · convert Parse.node (k := n + 1) pl pr using 1
            ext x
            simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
            change u x + v x + (n : ℝ) * x i + x i =
              u x + v x + ((n + 1 : ℕ) : ℝ) * x i
            push_cast
            ring
          · simp only [Code.marks] at hma ⊢
            omega

/-- A prefix of live tree roots followed by a forest of detached trees.
Only the last live tree may contain marks. -/
inductive Pack : List (Fin N) → List (Fin N) → ℕ → Fn N → Prop where
  | empty : Pack [] [] 0 0
  | detached {i : Fin N} : Has (.tree i) U a g → Pack [] V b h →
      Pack [] (U ++ V) (a + b) (g + h)
  | last {i : Fin N} : Has (.tree i) U a g → Pack [] V b h →
      Pack [i] (U ++ V) (a + b) (g + h)
  | front {i j : Fin N} : Has (.tree i) U 0 g → Pack (j :: w) V k h →
      Pack (i :: j :: w) (U ++ V) k (g + h)

namespace Pack

variable {L p q w : List (Fin N)} {i j : Fin N} {k : ℕ} {f : Fn N}

private theorem peel {a b : Fin N} {w : List (Fin N)}
    (h : Pack (a :: b :: w) L k f) :
    ∃ U V g h', L = U ++ V ∧ f = g + h' ∧
      Has (.tree a) U 0 g ∧ Pack (b :: w) V k h' := by
  cases h with
  | front ha tail => exact ⟨_, _, _, _, rfl, rfl, ha, tail⟩

private theorem one (h : Pack [i] L k f) :
    ∃ U V a b g h', L = U ++ V ∧ k = a + b ∧ f = g + h' ∧
      Has (.tree i) U a g ∧ Pack [] V b h' := by
  cases h with
  | last ha tail => exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, ha, tail⟩

theorem start (L : List (Fin N)) : Pack L L 0 0 := by
  induction L with
  | nil => exact Pack.empty
  | cons i L ih =>
      cases L with
      | nil => simpa using Pack.last (tree_single i) Pack.empty
      | cons j L =>
          have tail : Pack (j :: L) (j :: L) 0 0 := by simpa using ih
          simpa using Pack.front (tree_single i) tail

theorem finish (h : Pack w L k f) : Has .forest L k f := by
  induction h with
  | empty => exact forest_empty
  | detached ha _ ih => exact forest_more ha ih
  | last ha _ ih => exact forest_more ha ih
  | front ha _ ih => simpa using forest_more ha ih

set_option maxHeartbeats 800000 in
theorem left (h : Pack (p ++ i :: j :: q) L k f) :
    Pack (p ++ i :: q) L k (f - edge j i) := by
  induction p generalizing L k f with
  | nil =>
      simp only [List.nil_append] at h ⊢
      cases q with
      | nil =>
          obtain ⟨U, V, g, h', rfl, rfl, ha, tail⟩ := peel h
          obtain ⟨U', V', a, b, g', h'', rfl, rfl, rfl, hb, det⟩ := one tail
          convert Pack.last (tree_left ha hb) det using 1
          · simp [List.append_assoc]
          · funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
      | cons a q =>
          obtain ⟨U, V, g, h', rfl, rfl, ha, tail⟩ := peel h
          obtain ⟨U', V', g', h'', rfl, rfl, hb, rest⟩ := peel tail
          convert Pack.front (tree_left ha hb) rest using 1
          · simp [List.append_assoc]
          · funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
  | cons a p ih =>
      simp only [List.cons_append] at h ⊢
      cases p with
      | nil =>
          cases h with
          | front ha tail =>
              convert Pack.front ha (ih tail) using 1
              · simp
              · funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
      | cons b p =>
          cases h with
          | front ha tail =>
              convert Pack.front ha (ih tail) using 1
              · simp
              · funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring

set_option maxHeartbeats 800000 in
theorem right (h : Pack (p ++ i :: j :: q) L k f) :
    Pack (p ++ j :: q) L k (f - edge i j) := by
  induction p generalizing L k f with
  | nil =>
      simp only [List.nil_append] at h ⊢
      cases q with
      | nil =>
          obtain ⟨U, V, g, h', rfl, rfl, ha, tail⟩ := peel h
          obtain ⟨U', V', a, b, g', h'', rfl, rfl, rfl, hb, det⟩ := one tail
          convert Pack.last (tree_right ha hb) det using 1
          · simp [List.append_assoc]
          · funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
      | cons a q =>
          obtain ⟨U, V, g, h', rfl, rfl, ha, tail⟩ := peel h
          obtain ⟨U', V', g', h'', rfl, rfl, hb, rest⟩ := peel tail
          convert Pack.front (tree_right ha hb) rest using 1
          · simp [List.append_assoc]
          · funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
  | cons a p ih =>
      simp only [List.cons_append] at h ⊢
      cases p with
      | nil =>
          cases h with
          | front ha tail =>
              convert Pack.front ha (ih tail) using 1
              · simp
              · funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
      | cons b p =>
          cases h with
          | front ha tail =>
              convert Pack.front ha (ih tail) using 1
              · simp
              · funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring

theorem mark (h : Pack (p ++ [i]) L k f) :
    Pack (p ++ [i]) L (k + 1) (f + X i) := by
  induction p generalizing L k f with
  | nil =>
      simp only [List.nil_append] at h ⊢
      obtain ⟨U, V, a, b, g, h', rfl, rfl, rfl, ha, tail⟩ := one h
      convert Pack.last (tree_mark ha) tail using 1
      · omega
      · funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
  | cons a p ih =>
      simp only [List.cons_append] at h ⊢
      cases p with
      | nil =>
          cases h with
          | front ha tail =>
              convert Pack.front ha (ih tail) using 1
              · simp
              · funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
      | cons b p =>
          cases h with
          | front ha tail =>
              convert Pack.front ha (ih tail) using 1
              · simp
              · funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring

theorem drop (h : Pack (p ++ [i]) L k f) : Pack p L k f := by
  induction p generalizing L k f with
  | nil =>
      simp only [List.nil_append] at h ⊢
      obtain ⟨U, V, a, b, g, h', rfl, rfl, rfl, ha, tail⟩ := one h
      exact Pack.detached ha tail
  | cons a p ih =>
      simp only [List.cons_append] at h ⊢
      cases p with
      | nil =>
          obtain ⟨U, V, g, h', rfl, rfl, ha, tail⟩ := peel h
          simpa using Pack.last ha (ih tail)
      | cons b p =>
          cases h with
          | front ha tail => exact Pack.front ha (ih tail)

end Pack
end
end ExponentialMax
