import research.sN.wip_counts.planar73.s73.Reduction

/-! # Reducing H2 to the planar base problem (input scaling)

The base identity `C73.BaseExact r g h a b` has target `max (x2, x3)`, which does not depend on
`x0, x1`. Evaluating it at `(l x0, l x1, x2, x3)` (`l ≥ 0`) gives the base identity for the
data scaled by `l` on the `x0, x1` side (`baseExact_scale`; `relu (l u) = l relu u`). For
`l ∈ [0,1]` this is a path of exact `paired7` networks (`joined_planar`) ending at a *planar*
point: seventh row supported on `x2, x3`, base neurons using only `relu (x2-x3)`, `relu x3`,
`relu (-x3)` and the seventh feature.

* `PlanarBaseConnectedHyp` : H2 restricted to planar points (OPEN).
* `baseConnected_of_planar` : `PlanarBaseConnectedHyp → BaseConnectedHyp`.
* `max4_7_3_count_one_of_planar` : `NormalFormHyp → PlanarBaseConnectedHyp →
  HasComponentCount 4 7 3 1`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73.R1S73

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipPlanar73.C73 MaxCaterpillar.Fiber.Padding

/-- Indicator of the `x0, x1` side of the inputs. -/
def pA : Fin 4 → ℝ := ![1, 1, 0, 0]

/-- Indicator of the paired features that live on the `x0, x1` side. -/
def qA : Fin 6 → ℝ := ![1, 0, 1, 1, 0, 0]

/-- Input scale factor: `l` on `x0, x1`, `1` on `x2, x3`. -/
noncomputable def scA (l : ℝ) (i : Fin 4) : ℝ := l * pA i + (1 - pA i)

/-- Feature scale factor: `l` on `relu (x0-x1), relu x1, relu (-x1)`, `1` otherwise. -/
noncomputable def wA (l : ℝ) (j : Fin 6) : ℝ := l * qA j + (1 - qA j)

lemma relu_mul_nonneg {l : ℝ} (hl : 0 ≤ l) (u : ℝ) : relu (l * u) = l * relu u := by
  rcases eq_or_lt_of_le hl with h0 | hpos
  · rw [← h0, zero_mul, zero_mul, relu_of_nonpos le_rfl]
  · exact relu_mul_pos hpos u

lemma pairedFeatures_scale (l : ℝ) (hl : 0 ≤ l) (x : Point 4) (j : Fin 6) :
    pairedFeatures (fun i => scA l i * x i) j = wA l j * pairedFeatures x j := by
  fin_cases j <;> simp [pairedFeatures, scA, wA, pA, qA] <;>
    first
    | exact relu_mul_nonneg hl _
    | (rw [← relu_mul_nonneg hl]; congr 1; ring)

/-- **Input scaling preserves the base identity.** -/
theorem baseExact_scale {r : Point 4} {g h : Fin 6 → ℝ} {a b : ℝ} (hb : BaseExact r g h a b)
    (l : ℝ) (hl : 0 ≤ l) :
    BaseExact (fun i => scA l i * r i) (fun j => wA l j * g j) (fun j => wA l j * h j) a b := by
  intro x
  have e := hb (fun i => scA l i * x i)
  have hs : ∀ c : Fin 6 → ℝ, (∑ j, c j * pairedFeatures (fun i => scA l i * x i) j) =
      ∑ j, (wA l j * c j) * pairedFeatures x j := by
    intro c
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pairedFeatures_scale l hl x j]
    ring
  have hlin : lin r (fun i => scA l i * x i) = lin (fun i => scA l i * r i) x := by
    unfold lin
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h2 : scA l 2 = 1 := by simp [scA, pA]
  have h3 : scA l 3 = 1 := by simp [scA, pA]
  rw [hs g, hs h, hlin] at e
  simp only [h2, h3, one_mul] at e
  exact e

lemma continuous_scA (i : Fin 4) : Continuous fun l : ℝ => scA l i := by
  unfold scA
  exact (continuous_id.mul continuous_const).add continuous_const

lemma continuous_wA (j : Fin 6) : Continuous fun l : ℝ => wA l j := by
  unfold wA
  exact (continuous_id.mul continuous_const).add continuous_const

lemma paired7Fiber_congr {r r' : Point 4} {g g' h h' : Fin 6 → ℝ} {a a' b b' : ℝ}
    (hr : r = r') (hg : g = g') (hh : h = h') (ha : a = a') (hb' : b = b')
    (hb1 : BaseExact r g h a b) (hb2 : BaseExact r' g' h' a' b') :
    paired7Fiber r g h a b hb1 = paired7Fiber r' g' h' a' b' hb2 := by
  subst hr hg hh ha hb'
  rfl

/-- **Every exact `paired7` network is joined to a planar one.** -/
theorem joined_planar {r : Point 4} {g h : Fin 6 → ℝ} {a b : ℝ} (hb : BaseExact r g h a b) :
    Joined (paired7Fiber r g h a b hb)
      (paired7Fiber (fun i => scA 0 i * r i) (fun j => wA 0 j * g j) (fun j => wA 0 j * h j)
        a b (baseExact_scale hb 0 le_rfl)) := by
  have hJ := joined_paired7 (fun t => fun i => scA t i * r i) (fun t => fun j => wA t j * g j)
    (fun t => fun j => wA t j * h j) (fun _ => a) (fun _ => b)
    (continuous_pi fun i => (continuous_scA i).mul continuous_const)
    (continuous_pi fun j => (continuous_wA j).mul continuous_const)
    (continuous_pi fun j => (continuous_wA j).mul continuous_const)
    continuous_const continuous_const (fun t ht _ => baseExact_scale hb t ht)
  have e1 := paired7Fiber_congr (r := fun i => scA 1 i * r i) (r' := r)
    (g := fun j => wA 1 j * g j) (g' := g) (h := fun j => wA 1 j * h j) (h' := h)
    (a := a) (a' := a) (b := b) (b' := b)
    (funext fun i => by simp [scA]) (funext fun j => by simp [wA])
    (funext fun j => by simp [wA]) rfl rfl (baseExact_scale hb 1 zero_le_one) hb
  rw [e1] at hJ
  exact hJ.symm

/-- **(H2 on planar points, OPEN).** Every exact `paired7` network whose seventh row and base
neurons ignore `x0, x1` lies in the component of the padded `maxFourNet`. -/
def PlanarBaseConnectedHyp : Prop :=
  ∀ (r : Point 4) (g h : Fin 6 → ℝ) (a b : ℝ) (hb : BaseExact r g h a b),
    r 0 = 0 → r 1 = 0 → g 0 = 0 → g 2 = 0 → g 3 = 0 → h 0 = 0 → h 2 = 0 → h 3 = 0 →
    (ConnectedComponents.mk (quotientMk (paired7Fiber r g h a b hb)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (padFiber 1 sgn63))

theorem baseConnected_of_planar (hP : PlanarBaseConnectedHyp) : BaseConnectedHyp := by
  intro r g h a b hb
  have hJ := joined_planar hb
  rw [quotient_component_eq_of_joined hJ]
  refine hP _ _ _ a b _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [scA, wA, pA, qA]

/-- **Conditional count, planar form.** -/
theorem max4_7_3_count_one_of_planar (h1 : NormalFormHyp) (hP : PlanarBaseConnectedHyp) :
    HasComponentCount 4 7 3 1 :=
  max4_7_3_count_one_of_hyps h1 (baseConnected_of_planar hP)

end MaxCaterpillar.Fiber.WipPlanar73.R1S73
