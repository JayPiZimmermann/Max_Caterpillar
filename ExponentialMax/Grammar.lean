module

public import ExponentialMax.Basic

@[expose] public section

/-!
# Ordered trees of comparisons

Ordinary comparisons connect two adjacent blocks. A comparison with the
fixed position records a mark at the surviving root. A mark can be made
only on the rightmost live block, so marks lie on the right spine of
each tree. The right children are stored in reverse order.
-/

namespace ExponentialMax
noncomputable section

inductive Code where
  | nil
  | cons (a b : Code)
  | node (l r : Code) (k : ℕ)
  deriving DecidableEq

def Code.size : Code → ℕ
  | .nil => 0
  | .cons a b => a.size + b.size
  | .node l r _ => 1 + l.size + r.size

def Code.marks : Code → ℕ
  | .nil => 0
  | .cons a b => a.marks + b.marks
  | .node l r k => l.marks + r.marks + k

inductive Kind where
  | tree | arm | forest

inductive Valid : Kind → Code → Prop where
  | node : Valid .arm l → Valid .arm r → l.marks = 0 →
      Valid .tree (.node l r k)
  | stop : Valid .arm .nil
  | edge : Valid .tree a → Valid .arm b → b.marks = 0 →
      Valid .arm (.cons a b)
  | empty : Valid .forest .nil
  | more : Valid .tree a → Valid .forest b → Valid .forest (.cons a b)

inductive Mode (N : ℕ) where
  | tree (i : Fin N)
  | arm (p : Fin N) (right : Bool)
  | forest

variable {N : ℕ}
def Mode.kind : Mode N → Kind
  | .tree _ => .tree
  | .arm _ _ => .arm
  | .forest => .forest

inductive Parse : Mode N → Code → List (Fin N) → Fn N → Prop where
  | node {i : Fin N} {k : ℕ} : Parse (.arm i false) l L f → Parse (.arm i true) r R g →
      Parse (.tree i) (.node l r k) (L ++ [i] ++ R) (f + g + k • X i)
  | stop {p : Fin N} {s : Bool} : Parse (.arm p s) .nil [] 0
  | edge {p i : Fin N} {s : Bool} : Parse (.tree i) a U f → Parse (.arm p s) b B h →
      Parse (.arm p s) (.cons a b) (if s then B ++ U else U ++ B)
        (f + h - ExponentialMax.edge i p)
  | empty : Parse .forest .nil [] 0
  | more {i : Fin N} : Parse (.tree i) a U f → Parse .forest b B h →
      Parse .forest (.cons a b) (U ++ B) (f + h)

def Has (m : Mode N) (L : List (Fin N)) (k : ℕ) (f : Fn N) : Prop :=
  ∃ a, Parse m a L f ∧ Valid m.kind a ∧ a.marks = k

end
end ExponentialMax
