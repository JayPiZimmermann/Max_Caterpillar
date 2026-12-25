module

public import ExponentialMax.Lists
public import ExponentialMax.Parameters

@[expose] public section

open Polynomial

namespace ExponentialMax.Poly
noncomputable section

def wt (a : Code) : Polynomial ℝ :=
  Polynomial.C (z ^ a.size) * Polynomial.X ^ a.marks

def totalWeight (l : List Code) : Polynomial ℝ := (l.map wt).sum

def powers (d : ℕ) : Polynomial ℝ :=
  ((List.range d).map (fun i => (Polynomial.X : Polynomial ℝ) ^ i)).sum

@[simp] theorem wt_nil : wt .nil = 1 := by
  simp [wt, Code.size, Code.marks]

@[simp] theorem wt_cons (a b : Code) : wt (.cons a b) = wt a * wt b := by
  simp only [wt, Code.size, Code.marks, pow_add, map_mul]
  ring

@[simp] theorem wt_node (l r : Code) (k : ℕ) :
    wt (.node l r k) = Polynomial.C z * wt l * wt r * Polynomial.X ^ k := by
  simp only [wt, Code.size, Code.marks, pow_add, pow_succ, map_mul]
  norm_num
  ring

theorem wt_nonneg (a : Code) (r : ℕ) : 0 ≤ (wt a).coeff r := by
  rw [wt, coeff_C_mul]
  exact mul_nonneg (pow_nonneg z_pos.le _) (by
    simp [coeff_X_pow]
    split <;> norm_num)

theorem positive (l : List Code) (r : ℕ) : 0 ≤ (totalWeight l).coeff r := by
  induction l with
  | nil => simp [totalWeight]
  | cons a l ih =>
      simp only [totalWeight, List.map_cons, List.sum_cons, coeff_add]
      exact add_nonneg (wt_nonneg a r) ih

@[simp] theorem totalWeight_nil : totalWeight [] = 0 := rfl

@[simp] theorem totalWeight_singleton_nil : totalWeight [.nil] = 1 := by
  simp [totalWeight]

@[simp] theorem totalWeight_cons (a : Code) (l : List Code) :
    totalWeight (a :: l) = wt a + totalWeight l := by
  simp [totalWeight]

theorem totalWeight_append (l r : List Code) :
    totalWeight (l ++ r) = totalWeight l + totalWeight r := by
  simp [totalWeight, List.map_append]

private theorem totalWeight_map_cons (a : Code) (l : List Code) :
    totalWeight (l.map fun b => Code.cons a b) = wt a * totalWeight l := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih, mul_add]

theorem totalWeight_consList (l r : List Code) :
    totalWeight (consList l r) = totalWeight l * totalWeight r := by
  induction l with
  | nil => simp [consList]
  | cons a l ih =>
      change totalWeight ((r.map fun b => Code.cons a b) ++ consList l r) = _
      rw [totalWeight_append, totalWeight_map_cons, ih, totalWeight_cons]
      ring

private theorem totalWeight_map_node (a b : Code) (ks : List ℕ) :
    totalWeight (ks.map fun k => Code.node a b k) =
      Polynomial.C z * wt a * wt b *
        ((ks.map fun k => (Polynomial.X : Polynomial ℝ) ^ k).sum) := by
  induction ks with
  | nil => simp
  | cons k ks ih => simp [ih, mul_add]

private theorem totalWeight_bind_node_right (a : Code) (r : List Code)
    (ks : List ℕ) :
    totalWeight (r.flatMap fun b => ks.map fun k => Code.node a b k) =
      Polynomial.C z * wt a * totalWeight r *
        ((ks.map fun k => (Polynomial.X : Polynomial ℝ) ^ k).sum) := by
  induction r with
  | nil => simp
  | cons b r ih =>
      change totalWeight ((ks.map fun k => Code.node a b k) ++
        (r.flatMap fun b => ks.map fun k => Code.node a b k)) = _
      rw [totalWeight_append, totalWeight_map_node, ih, totalWeight_cons]
      ring

theorem totalWeight_nodeList (l r : List Code) (ks : List ℕ) :
    totalWeight (nodeList l r ks) = Polynomial.C z * totalWeight l *
      totalWeight r * ((ks.map fun k => (Polynomial.X : Polynomial ℝ) ^ k).sum) := by
  induction l with
  | nil => simp [nodeList]
  | cons a l ih =>
      change totalWeight ((r.flatMap fun b => ks.map fun k => Code.node a b k) ++
        nodeList l r ks) = _
      rw [totalWeight_append, totalWeight_bind_node_right, ih, totalWeight_cons]
      ring

@[simp] theorem plainTree_weight_succ (d : ℕ) :
    totalWeight (plainTree (d + 1)) =
      Polynomial.C z * totalWeight (plainArm d) ^ 2 := by
  rw [plainTree, totalWeight_nodeList]
  simp
  ring

@[simp] theorem plainArm_weight_succ (d : ℕ) :
    totalWeight (plainArm (d + 1)) =
      1 + totalWeight (plainTree d) * totalWeight (plainArm d) := by
  rw [plainArm, totalWeight_cons, totalWeight_consList]
  simp

@[simp] theorem trees_weight_succ (d : ℕ) :
    totalWeight (trees (d + 1)) = Polynomial.C z * totalWeight (plainArm d) *
      totalWeight (arms d) * powers (d + 1) := by
  rw [trees, totalWeight_nodeList]
  rfl

@[simp] theorem arms_weight_succ (d : ℕ) :
    totalWeight (arms (d + 1)) =
      1 + totalWeight (trees d) * totalWeight (plainArm d) := by
  rw [arms, totalWeight_cons, totalWeight_consList]
  simp

@[simp] theorem forests_weight_succ (d : ℕ) :
    totalWeight (forests (d + 1)) =
      1 + totalWeight (trees d) * totalWeight (forests d) := by
  rw [forests, totalWeight_cons, totalWeight_consList]
  simp

end
end ExponentialMax.Poly
