module

public import ExponentialMax.Grammar

@[expose] public section

/-!
# Finite lists of ordered trees

The depth cutoff makes each enumeration finite. Only the rightmost child
can have marks, and it is stored first in the right arm.
-/

namespace ExponentialMax

def nodeList (l r : List Code) (ks : List ℕ) := l.flatMap fun a =>
  r.flatMap fun b => ks.map fun k => Code.node a b k

def consList (s t : List Code) := s.flatMap fun a => t.map fun b => Code.cons a b

mutual
  def plainTree : ℕ → List Code
    | 0 => []
    | d+1 => nodeList (plainArm d) (plainArm d) [0]
  def plainArm : ℕ → List Code
    | 0 => [.nil]
    | d+1 => .nil :: consList (plainTree d) (plainArm d)
end

mutual
  def trees : ℕ → List Code
    | 0 => []
    | d+1 => nodeList (plainArm d) (arms d) (List.range (d+1))
  def arms : ℕ → List Code
    | 0 => [.nil]
    | d+1 => .nil :: consList (trees d) (plainArm d)
end

def forests : ℕ → List Code
  | 0 => [.nil]
  | d+1 => .nil :: consList (trees d) (forests d)

end ExponentialMax
