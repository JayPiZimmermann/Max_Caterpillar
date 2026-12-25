module

public import ExponentialMax.Definitions
public import Mathlib.Tactic

@[expose] public section

/-!
# Functions in the water-filling construction

The first hidden layer spans `shallow N` over the rationals. A readout may
also use the ReLU of each member of a finite family. The compiler carries
the shallow remainder through the second hidden layer with two neurons.

The water level is an intermediate quantity in the proof. Only functions
in the first hidden layer span become inputs to the second hidden layer.
-/


namespace ExponentialMax
noncomputable section
variable {N : ℕ}

def shallow (N : ℕ) : Submodule ℚ (Point N → ℝ) :=
  Submodule.span ℚ ({f | ∃ i : Fin N, f = fun x => x i} ∪
    {f | ∃ i j : Fin N, f = fun x => relu (x i - x j)})

def readout {N : ℕ} (K : Set (Point N → ℝ)) : Submodule ℚ (Point N → ℝ) :=
  shallow N ⊔ Submodule.span ℚ ((fun f : Point N → ℝ => fun x => relu (f x)) '' K)

theorem coord_mem (i : Fin N) : (fun x : Point N => x i) ∈ shallow N :=
  Submodule.subset_span (Or.inl ⟨i, rfl⟩)

theorem hinge_mem (i j : Fin N) : (fun x : Point N => relu (x i - x j)) ∈ shallow N :=
  Submodule.subset_span (Or.inr ⟨i, j, rfl⟩)

abbrev Fn (N : ℕ) := Point N → ℝ
def X (i : Fin N) : Fn N := fun x => x i
def edge (i j : Fin N) : Fn N := fun x => relu (x i - x j)

/-- The amount required to bring the coordinates above z down to z,
after allowing r fixed positions. -/
def cost (S : Finset (Fin N)) (r : ℕ) (x : Point N) (z : ℝ) : ℝ :=
  (∑ i ∈ S, relu (x i - z)) - (r : ℝ) * z

def budget (r : ℕ) (t : ℝ) : ℝ := if r = 0 then relu t else t

/-- Only the excesses above the level matter when the rate and budget vanish.
In that case any level above the coordinates gives the same answer. -/
def level (S : Finset (Fin N)) (r : ℕ) (x : Point N) (t : ℝ) : ℝ :=
  Classical.epsilon (fun z => cost S r x z = budget r t)

def excess (S : Finset (Fin N)) (r : ℕ) (i : Fin N) (t : Fn N) : Fn N :=
  fun x => relu (x i - level S r x (t x))

def fixed (S : Finset (Fin N)) (r : ℕ) (t : Fn N) : Fn N :=
  fun x => -level S r x (t x)

def offset (L : Finset (Fin N)) : Fn N := -∑ j ∈ L, X j

end
end ExponentialMax
