import MaxCaterpillar.Definitions
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Tallavarjula–Rastegar two-hidden-layer MAX network: shared definitions

Source: S. Tallavarjula, S. A. Rastegar, *Two Hidden Layers Suffice for Exact ReLU
Representation*, Zenodo preprint v1.0.1 (14 Oct 2026), doi:10.5281/zenodo.23377648
(PDF md5 3f553605acec43df00f433f224e73158).  Equation numbers below refer to that paper.
Positions of a chain are indexed by `Fin (m + 1)`: position `0` is the root, position
`Fin.succ j` (`j : Fin m`) is the paper's position `j + 1`.  The paper's `d` is `m + 1`.
-/

open BigOperators MeasureTheory

namespace MaxCaterpillar.TR

/-- The incremental maximum `F_d(x) = max(0, x₁, …, x_d) − max(x₁, …, x_d) = relu(−max x)`,
eq. (2.1), with `d = m + 1`. -/
noncomputable def Fd (m : ℕ) (x : Fin (m + 1) → ℝ) : ℝ := relu (-(Maximum (m + 1) x))

/-- The signed shallow source `G_J(u)` of eq. (3.1):
`∑_{S ⊆ J} (−1)^|S| relu(−u₀ − ∑_{j ∈ S} u_j − ∑_{j ∉ S} relu(u_j))`. -/
noncomputable def source (m : ℕ) (J : Finset (Fin m)) (u : Fin (m + 1) → ℝ) : ℝ :=
  ∑ S in J.powerset, (-1 : ℝ) ^ S.card *
    relu (-(u 0) - ∑ j in S, u (Fin.succ j) - ∑ j in Finset.univ \ S, relu (u (Fin.succ j)))

/-- The selected set `J(π, M) = M ∪ {j : π_j > π_0}` of eq. (5.1). -/
def Jset {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m)) : Finset (Fin m) :=
  M ∪ Finset.univ.filter (fun j => π 0 < π (Fin.succ j))

/-- The chain map `L_{π,M}` of eq. (4.1): `(L x) 0 = w = x_{π 0}`, and for a tail position
`succ j`, `z_j = ∑_{i ≤ succ j} x_{π i}` if `j ∈ M` (masked) and `z_j = x_{π (succ j)}` otherwise. -/
noncomputable def Lmap {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m))
    (x : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons (x (π 0)) (fun j =>
    if j ∈ M then ∑ i in Finset.univ.filter (fun i : Fin (m + 1) => i ≤ Fin.succ j), x (π i)
    else x (π (Fin.succ j)))

/-- The masked positions strictly after position `i`. -/
def laterMasked {m : ℕ} (M : Finset (Fin m)) (i : Fin (m + 1)) : Finset (Fin m) :=
  M.filter (fun j => i < Fin.succ j)

/-- The coframe `v = L_{π,M}^{-T} y` of eq. (6.3): `v_i = y_{π i} − y_{π k(i)}`, where `k(i)` is
the nearest masked position after `i`, and `v_i = y_{π i}` if there is none. -/
noncomputable def coframe {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m))
    (y : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  y (π i) - (if h : (laterMasked M i).Nonempty
    then y (π (Fin.succ ((laterMasked M i).min' h))) else 0)

/-- The transpose `L_{π,M}^T`: for a label `ℓ` at position `p = π⁻¹ ℓ`,
`(Tᵤ)_ℓ = u_p + ∑_{q masked, q > p} u_q`.  It inverts `coframe`. -/
noncomputable def Tmap {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m))
    (u : Fin (m + 1) → ℝ) (ℓ : Fin (m + 1)) : ℝ :=
  u (π.symm ℓ) + ∑ j in laterMasked M (π.symm ℓ), u (Fin.succ j)

/-- `g_{π,M}(x) = G_{J(π,M)}(L_{π,M}^{-T} x)` (Lemma 9). -/
noncomputable def chainSource {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m))
    (x : Fin (m + 1) → ℝ) : ℝ :=
  source m (Jset π M) (coframe π M x)

/-- The right side of the shallow identity (5.2):
`(1/d!) ∑_π ∑_M (−1)^|M| g_{π,M}(x)`. -/
noncomputable def shallowSum (m : ℕ) (x : Fin (m + 1) → ℝ) : ℝ :=
  (1 / (Nat.factorial (m + 1) : ℝ)) *
    ∑ π : Equiv.Perm (Fin (m + 1)), ∑ M : Finset (Fin m), (-1 : ℝ) ^ M.card * chainSource π M x

/-- The rational chain factor `w^{d−3} / ∏_j z_j (w − z_j)` of eqs. (3.3), (4.2), `d = m + 1`. -/
noncomputable def chainFactor (m : ℕ) (w : ℝ) (z : Fin m → ℝ) : ℝ :=
  w ^ ((m : ℤ) - 2) / ∏ j, (z j * (w - z j))

/-- The convergence condition (3.2): `w > 0`, `z_j > w` for selected `j`, `0 < z_j < w` otherwise. -/
def Polarized {m : ℕ} (J : Finset (Fin m)) (w : ℝ) (z : Fin m → ℝ) : Prop :=
  0 < w ∧ (∀ j ∈ J, w < z j) ∧ ∀ j, j ∉ J → 0 < z j ∧ z j < w

/-- The transform chamber `C = {0 < ξ₀ < ξ₁ < ⋯ < ξ_{d−1}}` of eq. (5.1). -/
def chamber (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  {ξ | 0 < ξ 0 ∧ ∀ i : Fin m, ξ (Fin.castSucc i) < ξ (Fin.succ i)}

/-- The bilateral Laplace transform `∫ e^{⟨ξ,x⟩} f(x) dx` (positive exponent convention). -/
noncomputable def laplace {d : ℕ} (f : (Fin d → ℝ) → ℝ) (ξ : Fin d → ℝ) : ℝ :=
  ∫ x, Real.exp (∑ i, ξ i * x i) * f x

/-- Absolute convergence of the transform at `ξ`. -/
def LaplaceIntegrable {d : ℕ} (f : (Fin d → ℝ) → ℝ) (ξ : Fin d → ℝ) : Prop :=
  Integrable (fun x => Real.exp (∑ i, ξ i * x i) * f x)

/-- The second width of the TR network for `N` inputs, eq. (1.3):
`2 + ∑_{r=1}^{N−1} (r−1)! (4^r − 3^r)`, written with `m = r − 1`. -/
def trSecondWidth (N : ℕ) : ℕ :=
  2 + ∑ m in Finset.range (N - 1), Nat.factorial m * (4 ^ (m + 1) - 3 ^ (m + 1))

end MaxCaterpillar.TR
