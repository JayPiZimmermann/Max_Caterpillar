import Definitions
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Topology.Instances.Real
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Braid forms and their interaction graphs

A braid form has a linear part and one coefficient for each unordered
comparison direction. We store the coefficients in a symmetric matrix
with zero diagonal. The factor `1 / 2` in `eval` compensates for counting
both orientations. The graph records the nonzero comparisons.
-/

open BigOperators

namespace MaxWidth.LowerBounds.VertexCover

noncomputable section

/-- A zero-sum linear form plus a finite sum of absolute coordinate
differences.  The zero-sum property of the linear part is exposed separately
as `BraidForm.IsZeroSum`. -/
structure BraidForm (n : ℕ) where
  linear : Point n
  coeff : Fin n → Fin n → ℝ
  coeff_symm : ∀ i j, coeff i j = coeff j i
  coeff_diag : ∀ i, coeff i i = 0

namespace BraidForm

variable {n : ℕ}

/-- Evaluation of a braid form. -/
def eval (B : BraidForm n) (y : Point n) : ℝ :=
  (∑ i, B.linear i * y i) +
    (1 / 2 : ℝ) * ∑ i, ∑ j, B.coeff i j * |y i - y j|

/-- The interaction graph contains precisely the comparison directions with
nonzero merged coefficient. -/
def graph (B : BraidForm n) : SimpleGraph (Fin n) where
  Adj i j := B.coeff i j ≠ 0
  symm i j hij := by
    change B.coeff j i ≠ 0
    rw [← B.coeff_symm i j]
    exact hij
  loopless i := by
    change ¬ B.coeff i i ≠ 0
    intro hi
    exact hi (B.coeff_diag i)

/-- A common shift of all coordinates leaves the linear part unchanged
exactly when its coefficients sum to zero. -/
def IsZeroSum (B : BraidForm n) : Prop := ∑ i, B.linear i = 0

/-- The outer ReLU unit associated with a braid form. -/
def unit (B : BraidForm n) (y : Point n) : ℝ := relu (B.eval y)

/-- A vertex cover of the interaction graph with at most `t` labels. -/
def HasVertexCoverAtMost (B : BraidForm n) (t : ℕ) : Prop :=
  ∃ C : Finset (Fin n), C.card ≤ t ∧
    ∀ i j, B.graph.Adj i j → i ∈ C ∨ j ∈ C

end BraidForm

/-- A finite functional representation by a shallow braid form and outer ReLU
units of zero-sum braid forms.  This is the exact normal form excluded by the
vertex-cover theorem. -/
def IsBraidUnitRepresentation (n m : ℕ) (target : Point n → ℝ)
    (shallow : BraidForm n) (forms : Fin m → BraidForm n)
    (output : Fin m → ℝ) : Prop :=
  (∀ r, (forms r).IsZeroSum) ∧
    ∀ y, target y = shallow.eval y + ∑ r, output r * (forms r).unit y

/-- The vertex-cover obstruction at arity `n` and threshold `t`.
Every representation of the maximum has a unit whose interaction graph has no vertex cover of size at most `t`.

We use the case n = 2t + 5. -/
def VertexCoverObstruction (n t : ℕ) [NeZero n] : Prop :=
  ∀ (m : ℕ) (shallow : BraidForm n) (forms : Fin m → BraidForm n)
    (output : Fin m → ℝ),
    IsBraidUnitRepresentation n m (Maximum n) shallow forms output →
      ∃ r, ¬(forms r).HasVertexCoverAtMost t

end

end MaxWidth.LowerBounds.VertexCover
namespace MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
variable {N : ℕ}
noncomputable def rowSupport (a : Point N) : Finset (Fin N) :=
  Finset.univ.filter fun i => a i ≠ 0

@[simp] theorem mem_rowSupport (a : Point N) (i : Fin N) :
    i ∈ rowSupport a ↔ a i ≠ 0 := by
  classical
  simp [rowSupport]
end MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
noncomputable section
namespace Exchange
open MaxWidth Filter Topology

lemma relu_of_nonneg {u : ℝ} (h : 0 ≤ u) : relu u = u := max_eq_right h

lemma relu_of_nonpos {u : ℝ} (h : u ≤ 0) : relu u = 0 := max_eq_left h
lemma relu_mul_pos {t : ℝ} (ht : 0 < t) (u : ℝ) : relu (t * u) = t * relu u := by
  unfold relu
  rw [mul_max_of_nonneg _ _ ht.le, mul_zero]
lemma eventually_small (b : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), |ε * b| < β := by
  have ht : Tendsto (fun ε : ℝ => |ε * b|) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => |ε * b|) := (continuous_id.mul continuous_const).abs
    simpa using hc.tendsto (0 : ℝ)
  exact (ht.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hβ)
lemma stable (a b : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (a < 0 → a+t*b < 0) ∧ (0 < a → 0 < a+t*b) := by
  rcases lt_trichotomy a 0 with h|h|h
  · filter_upwards [eventually_small b (neg_pos.mpr h)] with t ht
    exact ⟨fun _ => by linarith [(abs_lt.mp ht).2], fun h' => by linarith⟩
  · simp [h]
  · filter_upwards [eventually_small b h] with t ht
    exact ⟨fun h' => by linarith, fun _ => by linarith [(abs_lt.mp ht).1]⟩

def D (a b : ℝ) := if a = 0 then relu b else if 0 < a then b else 0

lemma slope (a b : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    relu (a + t*b) = relu a + t * D a b := by
  filter_upwards [stable a b, self_mem_nhdsWithin] with t h ht
  change 0 < t at ht
  rcases lt_trichotomy a 0 with l|l|l
  · simp [D,l.ne,not_lt.mpr l.le,relu_of_nonpos l.le,relu_of_nonpos (h.1 l).le]
  · simp [l,D,relu_mul_pos ht,relu_of_nonneg le_rfl]
  · simp [D,l.ne',l,relu_of_nonneg l.le,relu_of_nonneg (h.2 l).le]


end Exchange
