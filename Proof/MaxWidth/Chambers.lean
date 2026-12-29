import Proof.MaxWidth.Forms
import Mathlib.Algebra.BigOperators.Basic
import Mathlib.Algebra.BigOperators.Order
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.NormedSpace.FiniteDimension
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Permutation
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real
noncomputable section
namespace ShortVC.Outer
open BigOperators Set Filter MaxWidth MaxWidth.LowerBounds.VertexCover
variable {n : ℕ}

structure OrderData (n : ℕ) where
  sign : Fin n → Fin n → ℝ
  antisymm : ∀ i j, sign j i = -sign i j

/-- Extend the chamber formula linearly by signing each coordinate difference. -/
abbrev Form (n : ℕ) := Point n →ₗ[ℝ] ℝ
def lin (C : OrderData n) (B : BraidForm n) : Form n :=
  let p : Fin n → Form n := LinearMap.proj
  (∑ i, B.linear i • p i) +
    (1 / 2 : ℝ) • ∑ i, ∑ j, (B.coeff i j * C.sign i j) • (p i - p j)

theorem lin_apply (C : OrderData n) (B : BraidForm n) (x : Point n) :
    lin C B x = (∑ i, B.linear i * x i) +
      (1 / 2 : ℝ) * ∑ i, ∑ j, B.coeff i j * C.sign i j * (x i - x j) := by
  simp [lin,LinearMap.sum_apply]

theorem dotEq (C D : OrderData n) (B : BraidForm n) (x : Point n)
    (h : ∀ i j, C.sign i j ≠ D.sign i j → B.coeff i j ≠ 0 → x i = x j) :
    lin C B x = lin D B x := by
  rw [lin_apply,lin_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : C.sign i j = D.sign i j
  · rw [e]
  by_cases b : B.coeff i j = 0
  · simp [b]
  simp [h i j e b]

def cone (R : Fin n → Fin n → Prop) : Set (Point n) :=
  {x | ∀ i j, R i j → x j < x i}

theorem cone_open (R : Fin n → Fin n → Prop) : IsOpen (cone R) := by
  classical
  have he : cone R = ⋂ p : {p : Fin n × Fin n // R p.1 p.2},
      {x : Point n | x p.val.2 < x p.val.1} := by
    ext x
    exact ⟨fun h => mem_iInter.mpr fun p => h _ _ p.property,
      fun h i j hij => mem_iInter.mp h ⟨(i,j),hij⟩⟩
  rw [he]
  exact isOpen_iInter_of_finite fun p => isOpen_lt (continuous_apply _) (continuous_apply _)

theorem cone_convex (R : Fin n → Fin n → Prop) : Convex ℝ (cone R) := by
  intro x hx y hy a b ha hb hab i j hij
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases ha.eq_or_lt with h|h
  · subst a
    simp only [zero_mul,zero_add] at hab ⊢
    rw [hab,one_mul,one_mul]
    exact hy i j hij
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx i j hij) h)
    (mul_le_mul_of_nonneg_left (hy i j hij).le hb)

def pos (C : OrderData n) (i j : Fin n) := C.sign i j = 1

def total (C : OrderData n) := ∀ i j, i ≠ j → pos C i j ∨ pos C j i

theorem weak_valid (C : OrderData n) (ht : total C) (x : Point n)
    (hx : ∀ i j, pos C i j → x j ≤ x i) :
    ∀ i j, |x i - x j| = C.sign i j * (x i - x j) := by
  intro i j
  by_cases h : i = j
  · simp [h]
  rcases ht i j h with p|p
  · rw [abs_of_nonneg (sub_nonneg.mpr (hx _ _ p)),show C.sign i j = 1 from p,one_mul]
  · rw [abs_of_nonpos (sub_nonpos.mpr (hx _ _ p)),C.antisymm j i,
      show C.sign j i = 1 from p,neg_one_mul]

theorem win [NeZero n] (C : OrderData n) (w : Fin n) (hw : ∀ j, j ≠ w → pos C w j)
    (x : Point n) (hx : x ∈ cone (pos C)) : Maximum n x = x w := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro j _
    by_cases h : j = w
    · exact le_of_eq (congrArg x h)
    exact (hx w j (hw j h)).le
  exact Finset.le_sup' x (Finset.mem_univ w)

def cmp : List (Fin n) → Fin n → Fin n → ℝ
  | [], _, _ => 0
  | k :: l, i, j => if i = j then 0 else if i = k then 1 else if j = k then -1 else cmp l i j

def orderSigns (l : List (Fin n)) : OrderData n where
  sign := cmp l
  antisymm i j := by
    induction l with
    | nil => simp [cmp]
    | cons k l ih =>
      by_cases h : i = j
      · simp [cmp,h]
      by_cases a : i = k
      · subst i; simp [cmp,h,Ne.symm h]
      by_cases b : j = k
      · subst j; simp [cmp,h,Ne.symm h]
      simp [cmp,h,Ne.symm h,a,b,ih]

def height : List (Fin n) → Point n
  | [] => 0
  | k :: l => fun i => if i = k then (l.length : ℝ) + 1 else height l i

theorem height_le (l : List (Fin n)) (i : Fin n) : height l i ≤ l.length := by
  induction l with
  | nil => simp [height]
  | cons k l ih =>
    simp only [height,List.length_cons,Nat.cast_succ]
    split
    · exact le_refl _
    · linarith

theorem strict (l : List (Fin n)) : height l ∈ cone (pos (orderSigns l)) := by
  intro i j
  change cmp l i j = 1 → _
  induction l with
  | nil => simp [cmp]
  | cons k l ih =>
    by_cases h : i = j
    · simp [cmp,h]
    by_cases a : i = k
    · subst i
      simp only [height,if_pos rfl,if_neg (Ne.symm h)]
      intro _
      exact lt_of_le_of_lt (height_le l j) (lt_add_one _)
    by_cases b : j = k
    · simp [cmp,h,a,b]
    simpa [cmp,height,h,a,b] using ih

theorem complete (l : List (Fin n)) (hl : ∀ i, i ∈ l) : total (orderSigns l) := by
  intro i j h
  change cmp l i j = 1 ∨ cmp l j i = 1
  have hi := hl i
  clear hl
  induction l with
  | nil => simp at hi
  | cons k l ih =>
    by_cases a : i = k
    · subst i; simp [cmp,h]
    by_cases b : j = k
    · subst j; simp [cmp,h,Ne.symm h]
    simpa [cmp,h,Ne.symm h,a,b] using ih ((List.mem_cons.mp hi).resolve_left a)

def block (a b c : Fin n) : Bool → Bool → List (Fin n)
  | true, true => [a,b,c]
  | true, false => [c,a,b]
  | false, true => [b,a,c]
  | false, false => [c,b,a]

def collapse (a b c i : Fin n) := if i = a ∨ i = b ∨ i = c then a else i

theorem affine (a b c : Fin n) (hac : a ≠ c) (hbc : b ≠ c) (p s : List (Fin n)) (i j : Fin n) :
    cmp (p ++ [c,b,a] ++ s) i j = cmp (p ++ [c,a,b] ++ s) i j +
      cmp (p ++ [b,a,c] ++ s) i j - cmp (p ++ [a,b,c] ++ s) i j := by
  induction p with
  | cons k p ih =>
    simp only [List.cons_append,cmp]
    by_cases h : i = j
    · simp [h]
    by_cases hi : i = k
    · simp only [if_neg h,if_pos hi]; ring
    by_cases hj : j = k
    · simp only [if_neg h,if_neg hi,if_pos hj]; ring
    simp only [if_neg h,if_neg hi,if_neg hj]; exact ih
  | nil =>
    by_cases h : i = j
    · simp [cmp,h]
    by_cases hi : i = c
    · subst i
      simp [cmp,h,Ne.symm hac,Ne.symm hbc,Ne.symm h]
      split_ifs <;> norm_num
    by_cases hj : j = c
    · subst j
      simp [cmp,h,Ne.symm hac,Ne.symm hbc]
      split_ifs <;> norm_num
    simp [cmp,h,hi,hj]

theorem collapse_cmp (a b c : Fin n) (p s : List (Fin n))
    (ha : a ∉ p) (hb : b ∉ p) (hc : c ∉ p) (i j : Fin n)
    (h : collapse a b c i ≠ collapse a b c j) (e d : Bool) :
    cmp (p ++ block a b c e d ++ s) i j =
      cmp (p ++ [a] ++ s) (collapse a b c i) (collapse a b c j) := by
  have ne : i ≠ j := fun hij => h (congrArg _ hij)
  induction p with
  | cons k p ih =>
    simp only [List.mem_cons,not_or] at ha hb hc
    have eq (u : Fin n) : collapse a b c u = k ↔ u = k := by
      unfold collapse
      split
      · rename_i hu
        rcases hu with rfl|rfl|rfl <;> simp [ha.1,hb.1,hc.1]
      · rfl
    simp only [List.cons_append,cmp,if_neg ne,if_neg h,eq,ih ha.2 hb.2 hc.2]
    split_ifs <;> first | rfl | exact ih ha.2 hb.2 hc.2
  | nil =>
    simp only [List.nil_append,List.cons_append,List.nil_append,cmp,if_neg h]
    by_cases hi : i = a ∨ i = b ∨ i = c
    · have hj : ¬(j = a ∨ j = b ∨ j = c) := by
        intro hj
        exact h (by simp [collapse,hi,hj])
      simp only [not_or] at hj
      rw [show collapse a b c i = a by simp [collapse,hi]]
      rcases hi with rfl|rfl|rfl <;> cases e <;> cases d <;>
        simp [block,cmp,ne,hj.1,hj.2.1,hj.2.2]
    · rw [show collapse a b c i = i by simp [collapse,hi]]
      simp only [not_or] at hi
      by_cases hj : j = a ∨ j = b ∨ j = c
      · rw [show collapse a b c j = a by simp [collapse,hj]]
        rcases hj with rfl|rfl|rfl <;> cases e <;> cases d <;>
          simp [block,cmp,ne,hi.1,hi.2.1,hi.2.2]
      · rw [show collapse a b c j = j by simp [collapse,hj]]
        simp only [not_or] at hj
        cases e <;> cases d <;> simp [block,cmp,ne,hi.1,hi.2.1,hi.2.2,hj.1,hj.2.1,hj.2.2]
variable [NeZero n]
def top (l : List (Fin n)) := l.headD (0 : Fin n)

theorem top_pos (l : List (Fin n)) (hl : ∀ i, i ∈ l) (j : Fin n)
    (hj : j ≠ top l) : pos (orderSigns l) (top l) j := by
  cases l with
  | nil => simpa using hl j
  | cons k l =>
    change j ≠ k at hj
    change cmp (k :: l) k j = 1
    simp [cmp,Ne.symm hj]
end ShortVC.Outer

namespace ShortVC.Outer
open BigOperators Set Filter MaxWidth MaxWidth.LowerBounds.VertexCover
open scoped Topology Classical
variable {n m : ℕ}

theorem eval_lin (C : OrderData n) (ht : total C) (B : BraidForm n)
    (x : Point n) (hx : x ∈ cone (pos C)) : B.eval x = lin C B x := by
  simp only [BraidForm.eval,lin_apply,weak_valid C ht x (fun i j p => (hx i j p).le),mul_assoc]

def onSide (g : Form n) (x d : Point n) := 0 < g x ∨ (g x = 0 ∧ 0 < g d)
def slope (g : Form n) (x d : Point n) := if onSide g x d then g d else 0

theorem signs (g : Form n) (x : Point n) (h : g x ≠ 0) :
    ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ (0 < g y ↔ 0 < g x) := by
  have c := g.continuous_of_finiteDimensional
  rcases h.lt_or_lt with a|a
  · filter_upwards [c.continuousAt.eventually (gt_mem_nhds a)] with y hy
    exact ⟨ne_of_lt hy,iff_of_false (not_lt.mpr (le_of_lt hy)) (not_lt.mpr a.le)⟩
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds a)] with y hy
  exact ⟨ne_of_gt hy,iff_of_true hy a⟩

theorem small (x d : Point n) {P : Point n → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ P (x + r • d) := by
  have c : Continuous (fun r : ℝ => x + r • d) := continuous_const.add (continuous_id.smul continuous_const)
  have e : ∀ᶠ r : ℝ in 𝓝 0, P (x + r • d) :=
    c.continuousAt.eventually (by simpa using h)
  have a : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have b : ∀ᶠ r : ℝ in 𝓝 0, r < 1 := gt_mem_nhds zero_lt_one
  exact (a.and ((b.and e).filter_mono nhdsWithin_le_nhds)).exists

theorem step (g : Form n) (x d : Point n) {r : ℝ} (hr : 0 < r)
    (h : g x ≠ 0 → g (x+r • d) ≠ 0 ∧ (0 < g (x+r • d) ↔ 0 < g x)) :
    (g d ≠ 0 → g (x+r • d) ≠ 0) ∧ (0 < g (x+r • d) ↔ onSide g x d) := by
  by_cases a : g x = 0
  · simp only [onSide,map_add,map_smul,smul_eq_mul,a,zero_add,lt_self_iff_false,
      false_or,eq_self_iff_true,true_and]
    exact ⟨mul_ne_zero hr.ne',⟨fun h => pos_of_mul_pos_right h hr.le,mul_pos hr⟩⟩
  simpa only [onSide,a,false_and,or_false] using
    And.intro (fun _ : g d ≠ 0 => (h a).1) (h a).2

variable [NeZero n] {B : BraidForm n} {F : Fin m → BraidForm n} {o : Fin m → ℝ}
abbrev Rep (B : BraidForm n) (F : Fin m → BraidForm n) (o : Fin m → ℝ) :=
  IsBraidUnitRepresentation n m (Maximum n) B F o

theorem slopes (H : Rep B F o) (C : OrderData n) (ht : total C)
    (w : Fin n) (hw : ∀ j, j ≠ w → pos C w j) (x : Point n) (hx : x ∈ cone (pos C))
    (d : Point n) :
    d w = lin C B d + ∑ i, o i * slope (lin C (F i)) x d := by
  let G := fun i => lin C (F i)
  have eq (y : Point n) (hy : y ∈ cone (pos C)) :
      y w = lin C B y + ∑ i, o i * relu (G i y) := by
    simpa only [win C w hw y hy,BraidForm.unit,eval_lin C ht _ y hy,G] using H.2 y
  have c : Continuous (fun r : ℝ => x + r • d) := continuous_const.add (continuous_id.smul continuous_const)
  have hc : ∀ᶠ r : ℝ in 𝓝 0, x + r • d ∈ cone (pos C) :=
    c.continuousAt.eventually ((cone_open _).eventually_mem (by simpa using hx))
  have hs : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i, relu (G i x + r * G i d) =
      relu (G i x) + r * slope (G i) x d := by
    refine eventually_all.mpr fun i => ?_
    have h : slope (G i) x d = Exchange.D (G i x) (G i d) := by
      by_cases a : G i x = 0
      · simp [slope,onSide,a,Exchange.D,relu,max_def]
        split_ifs <;> linarith
      simp [slope,onSide,a,Exchange.D]
    rw [h]
    exact Exchange.slope _ _
  have posr : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hy,a⟩ := (posr.and ((hc.filter_mono nhdsWithin_le_nhds).and hs)).exists
  have e := eq _ hy
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_smul] at e
  simp only [a,mul_add,Finset.sum_add_distrib,mul_left_comm (o _) r,← Finset.mul_sum] at e
  apply mul_left_cancel₀ hr.ne'
  dsimp only [G] at *
  linarith [eq x hx]
end ShortVC.Outer

/-! Shift the base point along v. The selected slopes stay fixed while the other signs stabilize. -/

namespace ShortVC.Outer
open BigOperators Set Filter MaxWidth MaxWidth.LowerBounds.VertexCover
open scoped Topology Classical
variable {n m : ℕ} [NeZero n] {B : BraidForm n} {F : Fin m → BraidForm n} {o : Fin m → ℝ}
variable (C : OrderData n) (v : Point n)

def selected (g : Form n) (v x d : Point n) := if g v = 0 then slope g x d else 0
def R (F : Fin m → BraidForm n) (o : Fin m → ℝ) (C : OrderData n) (v x d : Point n) :=
  ∑ i, o i * selected (lin C (F i)) v x d

def rest (B : BraidForm n) (F : Fin m → BraidForm n) (o : Fin m → ℝ)
    (C : OrderData n) (M : Fin m → Prop) : Form n :=
  lin C B + ∑ i, (if M i then o i else 0) • lin C (F i)

theorem localRule (H : Rep B F o) (C : OrderData n) (ht : total C) (w : Fin n) (hw : ∀ j, j ≠ w → pos C w j) (v : Point n) (x : Point n) (hx : x ∈ cone (pos C)) (M : Fin m → Prop)
    (hm : ∀ i, let g := lin C (F i)
               (g v ≠ 0 → g x ≠ 0) ∧ (M i ↔ g v ≠ 0 ∧ 0 < g x)) (d : Point n) :
    d w - R F o C v x d = rest B F o C M d := by
  rw [slopes H C ht w hw x hx d]
  simp only [rest,R,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,add_sub_assoc,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨a,b⟩ := hm i
  rw [b]
  by_cases e : lin C (F i) v = 0
  · simp [selected,e]
  simp only [selected,e,if_false,ne_eq,not_false_eq_true,true_and,mul_zero,sub_zero,
    slope,onSide,a e,false_and,or_false]
  split <;> simp

theorem shiftR (F : Fin m → BraidForm n) (o : Fin m → ℝ) (x d : Point n) (r : ℝ) :
    R F o C v (x + r • v) d = R F o C v x d := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : lin C (F i) v = 0 <;> simp [selected,e,slope,onSide]
  split <;> simp

theorem nearSigns (G : Fin m → Form n) (x : Point n) :
    ∀ᶠ y in 𝓝 x, ∀ i, G i x ≠ 0 → G i y ≠ 0 ∧ (0 < G i y ↔ 0 < G i x) :=
  eventually_all.mpr fun i => eventually_all.mpr fun h => signs (G i) x h

theorem fixed (H : Rep B F o) (C : OrderData n) (ht : total C)
    (w : Fin n) (hw : ∀ j, j ≠ w → pos C w j) (v x : Point n) (hx : x ∈ cone (pos C)) :
    ∃ L : Form n, ∀ᶠ y in 𝓝 x, ∀ d, d w - R F o C v y d = L d := by
  let G := fun i => lin C (F i)
  obtain ⟨r,hr,_,hz,h⟩ := small x v (((cone_open _).eventually_mem hx).and (nearSigns G x))
  let z := x + r • v
  let M := fun i => G i v ≠ 0 ∧ 0 < G i z
  refine ⟨rest B F o C M,?_⟩
  have c : Continuous (fun y : Point n => y + r • v) := continuous_id.add continuous_const
  filter_upwards [c.continuousAt.eventually (((cone_open _).eventually_mem hz).and
    (nearSigns G z))] with y hy
  intro d
  rw [← shiftR C v F o y d r]
  apply localRule H C ht w hw v _ hy.1
  intro i
  have a := (step (G i) x v hr (h i)).1
  exact ⟨fun e => (hy.2 i (a e)).1,and_congr_right fun e => (hy.2 i (a e)).2.symm⟩

theorem same (H : Rep B F o) (C : OrderData n) (ht : total C)
    (w : Fin n) (hw : ∀ j, j ≠ w → pos C w j) (v d x y : Point n)
    (hx : x ∈ cone (pos C)) (hy : y ∈ cone (pos C)) :
    R F o C v x d = R F o C v y d := by
  have loc : ∀ u ∈ cone (pos C), ∀ᶠ z in 𝓝[cone (pos C)] u,
      R F o C v u d = R F o C v z d := by
    intro u hu
    obtain ⟨L,hL⟩ := fixed H C ht w hw v u hu
    filter_upwards [hL.filter_mono nhdsWithin_le_nhds] with z hz
    exact sub_right_inj.mp ((hL.self_of_nhds d).trans (hz d).symm)
  exact (cone_convex _).isPreconnected.induction₂ (fun u z => R F o C v u d = R F o C v z d)
    loc (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hx hy
end ShortVC.Outer

namespace ShortVC.Outer
open BigOperators Set Filter MaxWidth MaxWidth.LowerBounds.VertexCover
open scoped Topology Classical
variable {n m : ℕ}

def delta (l : Fin n) : Point n := fun i => if i = l then 1 else 0
def flat (C : OrderData n) (l : Fin n) : Point n := fun i => C.sign i l

theorem weakFlat (C : OrderData n) (ht : total C) (y : Point n)
    (hy : y ∈ cone (pos C)) (l : Fin n) (r : ℝ) (hr : 0 < r) (hu : r < 1) :
    ∀ i j, pos C i j → (flat C l + r • delta l) j ≤ (flat C l + r • delta l) i := by
  intro i j h
  have lt := hy i j h
  have diag : C.sign l l = 0 := by linarith [C.antisymm l l]
  simp only [flat, delta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases a : i = l
  · subst i
    have d : j ≠ l := ne_of_apply_ne y lt.ne
    rw [if_neg d, if_pos rfl, C.antisymm l j, diag, show C.sign l j = 1 from h]
    linarith
  by_cases b : j = l
  · subst j
    rw [if_neg a, if_pos rfl, diag, show C.sign i l = 1 from h]
    linarith
  rw [if_neg a,if_neg b]
  rcases ht i l a with u|u <;> rcases ht j l b with v|v
  · rw [show C.sign i l = 1 from u,show C.sign j l = 1 from v]
  · rw [show C.sign i l = 1 from u,C.antisymm l j,show C.sign l j = 1 from v]
    linarith
  · exact (lt_asymm lt (lt_trans (hy _ _ u) (hy _ _ v))).elim
  · rw [C.antisymm l i,C.antisymm l j,show C.sign l i = 1 from u,show C.sign l j = 1 from v]

def part (v : Point n) (l : Fin n) (B : BraidForm n) (C : OrderData n) :=
  selected (lin C B) v (flat C l) (delta l)

theorem partEq (C D : OrderData n) (B : BraidForm n) (l : Fin n)
    (v : Point n)
    (hf : flat C l = flat D l)
    (h : ∀ i j, C.sign i j ≠ D.sign i j → B.coeff i j ≠ 0 →
      flat D l i = flat D l j ∧ v i = v j) : part v l B C = part v l B D := by
  have he : lin C B (delta l) = lin D B (delta l) := by
    apply dotEq
    intro i j e _
    have hi : i ≠ l := by
      rintro rfl
      exact e (by rw [C.antisymm j i,D.antisymm j i,show C.sign j i = D.sign j i from congrFun hf j])
    have hj : j ≠ l := by rintro rfl; exact e (congrFun hf i)
    simp [delta,hi,hj]
  have hw := dotEq C D B v (fun i j e b => (h i j e b).2)
  have ha := dotEq C D B (flat D l) (fun i j e b => (h i j e b).1)
  simp only [part,selected,slope,onSide,hf,he,hw,ha]
  split_ifs <;> rfl

theorem changed (p q : List (Fin n)) (a b i j : Fin n)
    (h : ShortVC.Outer.cmp (p ++ a::b::q) i j ≠ ShortVC.Outer.cmp (p ++ b::a::q) i j) :
    (i = a ∧ j = b ∨ i = b ∧ j = a) ∧ i ∉ p ∧ j ∉ p := by
  induction p with
  | nil =>
    simp only [List.nil_append,ShortVC.Outer.cmp] at h
    split_ifs at h <;> simp_all
  | cons k p ih =>
    by_cases u : i = k
    · simp [ShortVC.Outer.cmp,u] at h
    by_cases v : j = k
    · simp [ShortVC.Outer.cmp,v,u] at h
    by_cases w : i = j
    · simp [ShortVC.Outer.cmp,w] at h
    simp only [List.cons_append,ShortVC.Outer.cmp,if_neg u,if_neg v,if_neg w] at h
    simpa [u,v] using ih h

theorem sameSide (p q : List (Fin n)) (a b l : Fin n)
    (ha : a ∉ p) (hb : b ∉ p) (al : a ≠ l) (bl : b ≠ l) :
    ShortVC.Outer.cmp (p ++ b::a::q) a l = ShortVC.Outer.cmp (p ++ b::a::q) b l := by
  induction p with
  | nil =>
    by_cases e : a = b
    · rw [e]
    simp [ShortVC.Outer.cmp,e,al,bl,Ne.symm bl]
  | cons k p ih =>
    simp only [List.mem_cons,not_or] at ha hb
    simp [ShortVC.Outer.cmp,ha.1,hb.1,al,bl,ih ha.2 hb.2]

def flag (X : Finset (Fin n)) : Point n := fun i => if i ∈ X then 1 else 0

def Invariant {α : Type} (X C : Finset α) (l : α) (f : List α → ℝ) : Prop :=
  ∀ (p q : List α) (a b : α), a ≠ l → b ≠ l →
    ((a ∈ C ∨ b ∈ C) → ¬ (a ∈ X ↔ b ∈ X) → False) →
    f (p ++ a::b::q) = f (p ++ b::a::q)

theorem crossInvariant (X C : Finset (Fin n)) (l : Fin n) (B : BraidForm n)
    (hc : ∀ i j, B.graph.Adj i j → ¬ (i ∈ X ↔ j ∈ X) → i ∈ C ∨ j ∈ C) :
    Invariant X C l (fun w => part (flag X) l B (orderSigns w)) := by
  intro p q a b al bl h
  apply partEq _ _ B l (flag X)
  · funext i
    by_contra e
    rcases (changed p q a b i l e).1 with ⟨_,u⟩|⟨_,u⟩
    · exact bl u.symm
    · exact al u.symm
  intro i j e ne
  have eq (m : ¬ (a ∈ X ↔ b ∈ X) → a ∈ C ∨ b ∈ C) : flag X a = flag X b := by
    have d : a ∈ X ↔ b ∈ X := by_contra fun e => h (m e) e
    simp only [flag,d]
  obtain ⟨u,hi,hj⟩ := changed p q a b i j e
  rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨sameSide p q _ _ l hi hj al bl,eq (hc i j ne)⟩
  · exact ⟨(sameSide p q _ _ l hj hi al bl).symm,(eq fun e => (hc i j ne (fun d => e d.symm)).symm).symm⟩
end ShortVC.Outer

/-! Approach a weak order from its strict chamber to read off one coordinate of the statistic. -/

namespace ShortVC.Outer
open BigOperators Set Filter MaxWidth MaxWidth.LowerBounds.VertexCover
open scoped Topology Classical
variable {n m : ℕ} [NeZero n] {B : BraidForm n} {F : Fin m → BraidForm n} {o : Fin m → ℝ}

theorem approach (C : OrderData n) (y : Point n) (hy : y ∈ cone (pos C))
    (G : Fin m → Form n) (x d : Point n)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i j, pos C i j → (x+r • d) j ≤ (x+r • d) i) :
    ∃ z ∈ cone (pos C), ∀ i, G i d ≠ 0 → G i z ≠ 0 ∧ (0 < G i z ↔ onSide (G i) x d) := by
  have c : Continuous (fun r : ℝ => x + r • d) := continuous_const.add (continuous_id.smul continuous_const)
  have e : ∀ᶠ r : ℝ in 𝓝 0, ∀ i, G i x ≠ 0 → G i (x+r • d) ≠ 0 ∧ (0 < G i (x+r • d) ↔ 0 < G i x) :=
    (c.continuousAt (x := (0:ℝ))).eventually (by simpa only [zero_smul,add_zero] using nearSigns G x)
  have a : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hx,hs⟩ := (a.and (h.and (e.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨s,hs',_,hu⟩ := small (x+r • d) y (nearSigns G (x+r • d))
  refine ⟨x+r • d+s • y,?_,fun i hi => ?_⟩
  · intro i j hij
    exact add_lt_add_of_le_of_lt (hx i j hij) (mul_lt_mul_of_pos_left (hy i j hij) hs')
  have b := step (G i) x d hr (hs i)
  have k := hu i (b.1 hi)
  exact ⟨k.1,k.2.trans b.2⟩

def contribution (F : Fin m → BraidForm n) (o : Fin m → ℝ) (X : Finset (Fin n))
    (l : Fin n) (i : Fin m) (w : List (Fin n)) :=
  o i * part (flag X) l (F i) (orderSigns w)

def statistic (F : Fin m → BraidForm n) (o : Fin m → ℝ) (X : Finset (Fin n))
    (l : Fin n) (w : List (Fin n)) := ∑ i, contribution F o X l i w

theorem decompose (H : Rep B F o) (X : Finset (Fin n)) (l : Fin n)
    (w : List (Fin n)) (hw : ∀ i, i ∈ w) :
    statistic F o X l w = R F o (orderSigns w) (flag X) (height w) (delta l) := by
  let C := orderSigns w
  let G := fun i => lin C (F i)
  have ht := complete w hw
  have a : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have b : ∀ᶠ r : ℝ in 𝓝 0, r < 1 := gt_mem_nhds zero_lt_one
  obtain ⟨z,hz,h⟩ := approach C _ (strict w) G (flat C l) (delta l)
    ((a.and (b.filter_mono nhdsWithin_le_nhds)).mono fun r hr =>
      weakFlat C ht _ (strict w) l r hr.1 hr.2)
  rw [same H C ht _ (top_pos w hw) _ _ _ z (strict w) hz]
  apply Finset.sum_congr rfl
  intro i _
  change o i * selected (G i) _ (flat C l) _ = o i * selected (G i) _ z _
  by_cases e : G i (delta l) = 0
  · simp only [selected,slope,e,ite_self]
  obtain ⟨u,v⟩ := h i e
  have eq : onSide (G i) z (delta l) ↔ onSide (G i) (flat C l) (delta l) := by
    simpa only [onSide,u,false_and,or_false] using v
  simp only [selected,slope,eq]
end ShortVC.Outer

namespace ShortVC.Outer
open BigOperators Finset
variable {α : Type} [DecidableEq α] [Fintype α]
abbrev Blocks (α : Type) := List (Finset α × α)
abbrev Test (α : Type) := (α → ℝ) → ℝ
abbrev Eval (α : Type) := (α → ℝ) → Finset α → (List α → ℝ) → ℝ

structure Closed (N : Test α → Prop) : Prop where
  congr : ∀ {f g}, N f → (∀ z, Function.Injective z → f z = g z) → N g
  sum : ∀ (T : Finset (Finset α)) (f : Finset α → Test α),
    (∀ i ∈ T, N (f i)) → N (fun z => ∑ i in T, f i z)

structure Rules (P : Eval α) : Prop where
  one : ∀ z l f, P z {l} f = f [l]
  scale : ∀ z S (c : ℝ) f, P z S (fun w => c * f w) = c * P z S f
  split : ∀ z, Function.Injective z → ∀ (S : Finset α) l v,
    l ∈ S → v ∈ S → l ≠ v → ∀ f,
    (z l - z v) * P z S f =
    ∑ A in S.powerset.filter (fun A => l ∈ A ∧ v ∉ A),
      P z A (fun a => P z (S \ A) (fun b => f (a ++ b) - f (b ++ a)))

def run (P : Eval α) (l : α) (f : List α → ℝ) :
    Blocks α → (α → ℝ) → List α → ℝ
  | [], _, w => f w
  | (B,v)::D, z, w => (z l - z v)⁻¹ *
      P z B (fun b => run P l f D z (w ++ b) - run P l f D z (b ++ w))

inductive Reach (X : Finset α) (l : α) : Finset α → Blocks α → Prop
  | start : Reach X l univ []
  | step {S A : Finset α} {D : Blocks α} {v : α} :
      Reach X l S D → A ⊆ S → l ∈ A → v ∈ S → v ∉ A →
      (v ∈ X → S ⊆ X) → Reach X l A ((S \ A,v)::D)

theorem pivot {X S : Finset α} {l : α} (hl : l ∈ X) (hs : l ∈ S)
    (hne : S ≠ {l}) : ∃ v ∈ S, l ≠ v ∧ (v ∈ X → S ⊆ X) := by
  by_cases h : S ⊆ X
  · by_contra hn
    apply hne
    ext v
    rw [mem_singleton]
    exact ⟨fun hv => by_contra fun e => hn ⟨v,hv,Ne.symm e,fun _ => h⟩,
      fun e => e.symm ▸ hs⟩
  · obtain ⟨v,hv,hx⟩ := not_subset.mp h
    exact ⟨v,hv,fun e => hx (e ▸ hl),fun a => (hx a).elim⟩

theorem descend {P : Eval α} (p : Rules P) {N : Test α → Prop} (n : Closed N)
    {X : Finset α} {l : α} (hl : l ∈ X) (f : List α → ℝ)
    (finish : ∀ D, Reach X l {l} D → N (fun z => run P l f D z [l]))
    (S : Finset α) (hs : l ∈ S) (D : Blocks α) (hd : Reach X l S D) :
    N (fun z => P z S (run P l f D z)) := by
  induction S using Finset.strongInductionOn generalizing D with
  | _ S ih =>
    by_cases e : S = {l}
    · subst S
      exact n.congr (finish D hd) (fun z _ => (p.one z l _).symm)
    obtain ⟨v,hv,hn,hx⟩ := pivot hl hs e
    let T := S.powerset.filter (fun A => l ∈ A ∧ v ∉ A)
    let F := fun A z => P z A (run P l f ((S \ A,v)::D) z)
    apply n.congr (n.sum T F ?_)
    · intro z hz
      have h := p.split z hz S l v hs hv hn (run P l f D z)
      have hnz := sub_ne_zero.mpr (hz.ne hn)
      change (∑ A in T, F A z) = P z S _
      conv_rhs => rw [← inv_mul_cancel_left₀ hnz (P z S _), h, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      dsimp only [F]
      simp only [run, p.scale]
    · intro A hA
      obtain ⟨ha,la,va⟩ := mem_filter.mp hA
      have sub := mem_powerset.mp ha
      exact ih A ((ssubset_iff_of_subset sub).mpr ⟨v,hv,va⟩) la _
        (.step hd sub la hv va hx)

theorem reduce {P : Eval α} (p : Rules P) {N : Test α → Prop} (n : Closed N)
    {X : Finset α} {l : α} (hl : l ∈ X) (f : List α → ℝ)
    (finish : ∀ D, Reach X l {l} D → N (fun z => run P l f D z [l])) :
    N (fun z => P z univ f) :=
  descend p n hl f finish univ (mem_univ _) [] .start
end ShortVC.Outer
