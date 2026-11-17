# Formalizing the Tallavarjula–Rastegar two-hidden-layer MAX network

STATUS 2026-11-14: DONE. `tr_net` and `shallow_identity` are proved (F_Main.lean, F_Shallow.lean), every lane step was independently checked, and the whole directory was rebuilt from source (Audit_Final.lean, Receipt.lean). Only the optional integrality step N4 remains.

Source: S. Tallavarjula, S. A. Rastegar, *Two Hidden Layers Suffice for Exact ReLU Representation*,
Zenodo preprint v1.0.1-preprint (14 Oct 2026), doi:10.5281/zenodo.23377648, ZeroResist Labs
community; PDF `two_hidden_layers_JMLR_SUBMIT_READY_manuscript.pdf`, md5
3f553605acec43df00f433f224e73158 (text copy for reading:
`/tmp/claude-11851069/-home-fe-jzimmermann-code-MaxCaterpillar/1a03ec61-5851-4711-a07b-e7ba51e698fa/scratchpad/zr/trpdf/tr_raw.txt`,
one token per line; the PDF itself is `tr.pdf` next to it).

Headline to formalize (their Theorem 2, in this repository's network model):

```lean
theorem tr_net (N : ℕ) [NeZero N] :
    ∃ net : Network N (firstWidth N) (trSecondWidth N),
      (∀ x, net.eval x = Maximum N x) ∧ net.HasRationalWeights ∧ net.HasZeroBiases
```

with `firstWidth N = N.choose 2 + N + 1` (the repository's caterpillar first width; identical to
the paper's first-layer library (6.4)) and `trSecondWidth N = 2 + ∑_{m < N−1} m! (4^(m+1) − 3^(m+1))`
= `2 + ∑_{r=1}^{N−1} (r−1)! (4^r − 3^r)` (their (1.3)). Table 1 of the paper: N = 2,3,4,5,6 give
second widths 3, 10, 84, 1134, 19878 (and first widths 4, 7, 11, 16, 22).

All definitions are in `Defs.lean` (namespace `MaxCaterpillar.TR`, compiled; import
`research.sN.tr_two_layers.Defs`). Lanes must use them verbatim and must not redefine them.

## 1. The mathematics (paper → Lean names)

Notation: `d = m + 1`, positions `Fin (m+1)` (root `0`, tail positions `Fin.succ j`),
labels `Fin (m+1)`, `π : Equiv.Perm (Fin (m+1))` sends positions to labels, mask `M : Finset (Fin m)`.

* `Fd m x = relu (−Maximum (m+1) x)` = `max(0,x) − max x` = `min_i relu(−x_i)` (2.1). It vanishes
  unless every coordinate is negative.
* `source m J u` = `G_J(u)` (3.1). Lemma 5: if `j ∈ J` and `0 ≤ u (succ j)` then `source m J u = 0`
  (pair `S` with `S Δ {j}`: equal preactivations because `u_j = relu u_j`, opposite signs).
* `Jset π M = M ∪ {j | π 0 < π (succ j)}` (5.1).
* `Lmap π M x` : `w = x (π 0)`, `z_j = ∑_{i ≤ succ j} x (π i)` if `j ∈ M`, else `x (π (succ j))` (4.1).
* `coframe π M y` = `L^{-T} y` (6.3); `Tmap π M u` = `L^T u`, i.e. `(T u)_ℓ = u_p + ∑_{q ∈ M, q > p} u_q`
  with `p = π.symm ℓ`. Facts to prove (lane T3): `coframe π M (Tmap π M u) = u`,
  `Tmap π M (coframe π M y) = y`, `∑ i, ξ i * Tmap π M u i = ∑ i, Lmap π M ξ i * u i`, and `Tmap π M`
  is a linear equivalence of determinant ±1 (volume preserving). Check on m = 1, π = id,
  M = {0}: `coframe` gives `(x₀ − x₁, x₁)`, `Lmap ξ = (ξ₀, ξ₀ + ξ₁)`.
* `chainSource π M x = source m (Jset π M) (coframe π M x)` = `g_{π,M}(x)`.
* `shallowSum m x = (1/(m+1)!) ∑_π ∑_M (−1)^|M| chainSource π M x` = right side of (5.2).
* `chainFactor m w z = w^(m−2) / ∏_j z_j (w − z_j)` (zpow; `w^{d−3}` of the paper).
* `Polarized J w z` = (3.2). `chamber m` = `{0 < ξ 0 ∧ ∀ i, ξ (castSucc i) < ξ (succ i)}` = (5.1),
  an open nonempty set (e.g. `ξ i = i + 1`); on it all coordinates are positive and strictly
  increasing (`Fin.strictMono_iff_lt_succ`).
* `laplace f ξ = ∫ x, exp(∑ i, ξ i * x i) * f x` over `Fin d → ℝ` with Lebesgue (pi) measure;
  `LaplaceIntegrable f ξ`.

Sanity check of the whole identity at m = 1 (paper Appendix A, with labels `0,1` for `x,y`):
`2 min(relu(−x), relu(−y)) = G₁(x,y) − G₁(x−y,y) + G∅(y,x) − G₁(y−x,x)`, where
`G∅(u,v) = relu(−u − relu v)`, `G₁(u,v) = relu(−u − relu v) − relu(−u − v)`; at `(x,y) = (−2,−1)` the
four values are `−1, −1, 1, −1` and the sum is `2`. Every lane should test its statements on this case.

## 2. Targets (exact Lean statements; namespace `MaxCaterpillar.TR`)

### Lane T (transforms)

T1 (Lemma 4). For `ξ` with all coordinates positive:
```lean
theorem laplace_Fd (m : ℕ) (ξ : Fin (m + 1) → ℝ) (hξ : ∀ i, 0 < ξ i) :
    LaplaceIntegrable (Fd m) ξ ∧ laplace (Fd m) ξ = 1 / ((∑ i, ξ i) * ∏ i, ξ i)
```
Route: on the negative orthant `Fd m x = min_i (−x_i) = ∫_0^∞ ∏_i 1[x_i < −s] ds` (layer cake), zero
elsewhere; Tonelli/Fubini and `MeasureTheory.integral_fin_nat_prod_eq_prod` give
`∫_0^∞ ∏_i e^{−ξ_i s}/ξ_i ds = 1/((∑ξ)(∏ξ))`.

T2 (Lemma 5 + Proposition 6).
```lean
theorem source_eq_zero_of_nonneg (m : ℕ) (J : Finset (Fin m)) (u : Fin (m + 1) → ℝ)
    (j : Fin m) (hj : j ∈ J) (hu : 0 ≤ u (Fin.succ j)) : source m J u = 0
theorem laplace_source (m : ℕ) (J : Finset (Fin m)) (w : ℝ) (z : Fin m → ℝ)
    (h : Polarized J w z) :
    LaplaceIntegrable (source m J) (Fin.cons w z) ∧
      laplace (source m J) (Fin.cons w z) = chainFactor m w z
```
Route (paper §3): integrate `u₀` first: for real `A`, `w > 0`,
`∫ e^{w u₀} relu(−u₀ − A) du₀ = e^{−wA}/w²` (3.4). Then `∑_{S⊆J} (−1)^|S| ∏_{j∈S} e^{−w u_j} ∏_{j∉S} e^{−w relu u_j}`
factorizes (`Finset.prod_add` / `prod_sub` over `J`) as
`∏_{j∈J} (e^{−w relu u_j} − e^{−w u_j}) ∏_{j∉J} e^{−w relu u_j}`, and
`∫_ℝ e^{z u}(e^{−w relu u} − e^{−w u}) du = 1/z − 1/(z−w) = w/(z(w−z))` for `z > w > 0`,
`∫_ℝ e^{z u − w relu u} du = 1/z + 1/(w−z) = w/(z(w−z))` for `0 < z < w`. Split `ℝ^{m+1} ≃ ℝ × ℝ^m` by
`MeasurableEquiv.piFinSuccAbove` at `0` (`MeasureTheory.volume_preserving_piFinSuccAbove`),
use `integral_prod`, `integrable_prod_iff'`, `integral_fin_nat_prod_eq_prod`. Integrability: the
summand for `S` is nonzero only where `u_j < 0` for all `j ∈ J` (Lemma 5 for the whole sum), and on
that region each summand is a product of integrable one-variable functions.

T3 (Lemma 9).
```lean
theorem polarized_of_chamber {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m))
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ chamber m) :
    Polarized (Jset π M) (Lmap π M ξ 0) (fun j => Lmap π M ξ (Fin.succ j))
theorem laplace_chainSource {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m))
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ chamber m) :
    LaplaceIntegrable (chainSource π M) ξ ∧
      laplace (chainSource π M) ξ = chainFactor m (Lmap π M ξ 0) (fun j => Lmap π M ξ (Fin.succ j))
```
Route: change of variables `x = Tmap π M u` (so `coframe π M x = u`), `⟨ξ, T u⟩ = ⟨L ξ, u⟩`, `|det T| = 1`
(`T` is unitriangular after reindexing positions by `π`: `Matrix.det_of_lowerTriangular`,
`Matrix.det_reindex_self`; then `MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar` or
`addHaar_preimage_linearMap` with `integral_map_equiv`), then T2.

### Lane C (chain identity, pure algebra; Theorem 8)

```lean
theorem chain_identity (m : ℕ) {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ chamber m) :
    1 / ((∑ i, ξ i) * ∏ i, ξ i) =
      (1 / (Nat.factorial (m + 1) : ℝ)) * ∑ π : Equiv.Perm (Fin (m + 1)), ∑ M : Finset (Fin m),
        (-1 : ℝ) ^ M.card * chainFactor m (Lmap π M ξ 0) (fun j => Lmap π M ξ (Fin.succ j))
```
Route (paper §4), with `w = ξ (π 0)`, tail `β_j = ξ (π (succ j))`, prefix sums `q_j = ∑_{i ≤ j} β_i`,
`p_j = w + q_j`, `s = ∑ ξ`:
C1 `∑_M (−1)^|M| chainFactor = w^(m−2) ∏_j (a_w(β_j) − a_w(p_j))`, `a_w(t) = 1/(t(w−t))`
   (`Finset.prod_sub`/`prod_add` over the mask);
C2 `a_w(β_j) − a_w(p_j) = (q_j + β_j) p_{j−1} / (β_j (w − β_j) p_j q_j)` and the telescoping
   `∏ p_{j−1}/p_j = w/s`, giving `w^(m−1) / (s ∏_j β_j (w − β_j)) · ∏_j (1 + β_j/q_j)` (4.5);
C3 `K`: for `a : Fin m → ℝ` positive,
   `∑ σ : Equiv.Perm (Fin m), ∏ j, (1 + a (σ j) / ∑_{i ≤ j} a (σ i)) = (m+1)!`
   (condition on the last element with `Equiv.Perm.decomposeFin` after reversing, or on the first
   element with suffix sums; `Equiv.Perm.decomposeFin_symm_apply_zero/succ`);
C4 group `∑_π` by the root `π 0` (`Equiv.Perm.decomposeFin`: `π (succ j) = (π 0).succAbove (π' j)`),
   the prefactor is tail-order independent, C3 removes the tail sum, and
   `∑_p ξ_p^m / ∏_{q≠p} (ξ_p − ξ_q) = 1` (Lagrange interpolation of `X^m` at the `m+1` distinct nodes:
   `Lagrange.eq_interpolate`, compare the coefficient of `X^m`; or a direct induction).
All denominators are nonzero on the chamber (positive, distinct coordinates).

### Lane U (Laplace uniqueness; replaces the paper's Lemma 10 by an elementary argument)

Final statement:
```lean
theorem laplace_uniqueness {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg : Continuous g)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hi : ∀ ξ ∈ U, LaplaceIntegrable g ξ) (h0 : ∀ ξ ∈ U, laplace g ξ = 0) : ∀ x, g x = 0
```
Mathlib (Dec 2023) has no Fourier inversion and no mgf/charFun uniqueness, so prove it in three steps.

U1 (one-sided Weierstrass). For `f : ℝ → ℝ` AEStronglyMeasurable, `s₀ : ℝ`:
```lean
theorem ae_zero_Iio_of_moments (f : ℝ → ℝ) (hf : AEStronglyMeasurable f volume) (s₀ : ℝ)
    (hi : IntegrableOn (fun x => Real.exp (s₀ * x) * f x) (Set.Iio 0))
    (h0 : ∀ n : ℕ, ∫ x in Set.Iio 0, Real.exp ((s₀ + n) * x) * f x = 0) :
    ∀ᵐ x, x < 0 → f x = 0
```
Route: substitute `y = exp x` (`MeasureTheory.integral_image_eq_integral_abs_deriv_smul` with
`exp '' Iio 0 = Ioo 0 1`): `k(y) = y^(s₀−1) f(log y)` is integrable on `(0,1)` and
`∫_0^1 y^n k(y) dy = 0` for all `n`; polynomials are dense in `C([0,1])`
(`polynomialFunctions_closure_eq_top`), so `∫ φ k = 0` for every continuous `φ`, in particular for
every smooth compactly supported `φ` on `(0,1)`; `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`
gives `k = 0` a.e. on `(0,1)`, hence `f = 0` a.e. on `(−∞,0)` (compare `∫_{x<0} e^{s₀x}|f| = ∫_0^1 |k| = 0`,
or pull the null set back through `exp`).

U2 (two-sided, one variable).
```lean
theorem ae_zero_of_laplace_eq_zero_Ioo (f : ℝ → ℝ) (hf : AEStronglyMeasurable f volume)
    {a b : ℝ} (hab : a < b)
    (hi : ∀ s ∈ Set.Ioo a b, Integrable (fun x => Real.exp (s * x) * f x))
    (h0 : ∀ s ∈ Set.Ioo a b, ∫ x, Real.exp (s * x) * f x = 0) : f =ᵐ[volume] 0
```
Route: `Φ₋(z) = ∫ x in Iio 0, cexp(z x) f x` is holomorphic on `{a < re z}`
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le` with `|x e^{zx} f| ≤ ε⁻¹ e^{(re z₀ − 2ε) x}|f|` for
`x < 0`) and bounded on `{re z ≥ s₀}` by `∫_{x<0} e^{s₀x}|f|`; `Φ₊(z) = ∫ x in Ici 0, …` is holomorphic on
`{re z < b}` and bounded on `{re z ≤ s₁}`. On the strip `Φ₋ + Φ₊` is analytic (`DifferentiableOn.analyticOn`)
and vanishes on the real segment, so it vanishes on the strip
(`AnalyticOn.eqOn_zero_of_preconnected_of_frequently_eq_zero`; the strip is convex, hence
preconnected). The function equal to `Φ₋` on `{a < re}` and to `−Φ₊` on `{re < b}` is entire and bounded,
hence constant (`Differentiable.apply_eq_apply_of_bounded`), and `Φ₋(s) → 0` as `s → +∞`
(`tendsto_integral_filter_of_dominated_convergence`), so `Φ₋ = 0` on `{a < re}` and `Φ₊ = 0` on
`{re < b}`. U1 at `s₀ + n` gives `f = 0` a.e. on `(−∞,0)`; the mirror image (`x ↦ −x`, `s₁ − n`) gives
`f = 0` a.e. on `(0,∞)`.

U3 (induction on the dimension). Prove for AEStronglyMeasurable `g` on `Fin d → ℝ` with the hypotheses
on a sup-norm ball `Metric.ball c ε` (which is a product of intervals, `ball_pi`):
`g =ᵐ[volume] 0`. Base `d = 0` (the space is a point and `laplace g ξ = g x`). Step: split
`Fin (d+1) → ℝ ≃ ℝ × (Fin d → ℝ)` by `MeasurableEquiv.piFinSuccAbove _ (Fin.last d)`
(`MeasureTheory.volume_preserving_piFinSuccAbove`); for fixed `ξ'` in the small ball, Fubini gives
`∫_s e^{ts} G_{ξ'}(s) ds = 0` for `t` in an interval, with `G_{ξ'}(s) = ∫_{x'} e^{⟨ξ',x'⟩} g(s,x') dx'`
(`MeasureTheory.integral_prod`, `Integrable.integral_prod_left`, `Integrable.prod_right_ae`); U2 gives
`G_{ξ'} = 0` a.e. for each `ξ'`; a countable dense set of `ξ'` and continuity of `ξ' ↦ G_{ξ'}(s)`
(dominated convergence: `e^{⟨ξ',x'⟩} ≤ ∑_{corners c} e^{⟨c,x'⟩}` on a smaller closed box) give one null set
for all `ξ'`; the induction hypothesis applies to a.e. slice `g(s,·)`; conclude `g = 0` a.e.
Finally `Continuous.ae_eq_iff_eq` (the pi Lebesgue measure is an open-positive Haar measure) gives
`∀ x, g x = 0`, and a general open `U` contains a ball.

### Lane N (the network; §6 of the paper)

Inputs are `Fin (n+1)`; the root coordinate is `x 0` (the paper's `X_n`); use the repository's
compact first layer `MaxNN.Caterpillar.Corrections.compactFeat n : (Fin (n+1) → ℝ) → Fin (compactWidth n) → ℝ`
(file `MaxNN/Constructions/Paramid/Caterpillar/Corrections/CompactFeatures.lean`): `relu(x 0)`,
`relu(−x 0)`, `relu(x (i+1) − x 0)`, `relu(x a − x b)` for unordered pairs; `compactWidth n = firstWidth (n+1)`
(`MaxCaterpillar.compactWidth_eq_firstWidth`). Coefficient vectors with evaluation lemmas:
`compactCoordCoeff i` (`sum_compactCoordCoeff` + `compactCoordLin_feat`: gives `x i`),
`compactHingeCoeff a b` (`sum_compactHingeCoeff` + `compactHingeLin_feat`: gives `relu (x a − x b)` for
ANY `a b`), `compactUnitCoeff u`; rationality `ratVec_compactCoordCoeff`, `ratVec_compactHingeCoeff`,
`ratVec_compactUnitCoeff` and `RatVec` algebra in `MaxCaterpillar/Compilation.lean`.

N1 (telescoping, (6.1)–(6.2)). With `x : Fin (n+1) → ℝ` and, for `m < n`, the local inputs
`y^{(m)} : Fin (m+1) → ℝ`, `y^{(m)} p = x (castLE p) − x (m+1)` (so `y^{(m)} 0 = x 0 − x (m+1)`):
```lean
theorem maximum_eq_root_add_sum (n : ℕ) (x : Fin (n + 1) → ℝ) :
    Maximum (n + 1) x = x 0 + ∑ m : Fin n, Fd m (fun p => x (Fin.castLE (by omega) p) - x (Fin.succ m))
```
(check the exact index bookkeeping; the m-th term is `max(0, x₁−x₀, …, x_{m+1}−x₀) − max(0, x₁−x₀, …, x_m−x₀)`).

N2 (second layer). Index type of the second layer: `Fin 2 ⊕ Σ (m : Fin n), Σ (π : Equiv.Perm (Fin (m+1))),
Σ (M : Finset (Fin m)), {S : Finset (Fin m) // S ⊆ Jset π M}` (Fintype). Width count:
```lean
theorem card_trIndex (n : ℕ) : Fintype.card (trIndex n) = trSecondWidth (n + 1)
```
via `∑_M 2^{|Jset π M|} = 4^h 3^{m−h}` when the root label `π 0` has `h` larger labels among the tail
(a masked or larger-label position contributes 2 choices of `S`-membership; `M` splits as
`(M ∩ larger) × (M ∖ larger)`), `∑_π = m! ∑_{h<m+1} 4^h 3^{m−h} = m! (4^{m+1} − 3^{m+1})`.
Unit `(m, π, M, S)`: preactivation `−v 0 − ∑_{j∈S} v (succ j) − ∑_{j∉S} relu (v (succ j))` with
`v = coframe π M y^{(m)}` (6.6); every `v i` equals `x a − x b` for explicit `a ≠ b` (`a = castLE (π i)`,
`b = castLE (π k(i))` or `b = m+1`), so the unit's weight row is an integer combination of
`compactCoordCoeff` and `compactHingeCoeff` rows; output weight `(−1)^{|M|+|S|} / (m+1)!`.
Baseline units: `compactUnitCoeff compactPosZeroIdx` with output `+1` and `compactUnitCoeff compactNegZeroIdx`
with output `−1` (`relu (relu (x 0)) − relu (relu (−x 0)) = x 0`). All biases zero.
Prove `trNet_eval`: `(trNet n).eval x = x 0 + ∑ m : Fin n, shallowSum m (y^{(m)})`, plus
`HasRationalWeights`, `HasZeroBiases`.

N3 (conditional assembly, so that the lane finishes independently):
```lean
theorem tr_net_of_shallow (hS : ∀ m (x : Fin (m + 1) → ℝ), Fd m x = shallowSum m x) (N : ℕ) [NeZero N] :
    ∃ net : Network N (firstWidth N) (trSecondWidth N),
      (∀ x, net.eval x = Maximum N x) ∧ net.HasRationalWeights ∧ net.HasZeroBiases
```
(cast the widths with `Network.cast_first_eval/props`, `Network.cast_second_eval/props` from
`MaxCaterpillar/Compilation.lean`; `N = n + 1`).

Optional N4 (extra claims of Theorem 2): first-layer weights in `{−1, 0, 1}`, integer second-layer
weights, output weights `±1` or `±1/(m+1)!` (common denominator dividing `(N−1)!`).

### Lane S (support, then final assembly)

S1 (basics): `continuous_Fd`, `continuous_source`, `continuous_chainSource`, `continuous_shallowSum`,
`isOpen_chamber`, `chamber_nonempty` (witness `fun i => (i : ℝ) + 1`), `chamber_pos` (all coordinates
positive), `chamber_strictMono`.

Final (after all lanes): 
```lean
theorem shallow_identity (m : ℕ) (x : Fin (m + 1) → ℝ) : Fd m x = shallowSum m x
```
from `laplace_uniqueness` applied to `g = Fd m − shallowSum m` on `chamber m`, using `laplace_Fd`,
`laplace_chainSource` (linearity: `integral_finset_sum`, `integral_sub`, `integral_mul_left`) and
`chain_identity`; then `tr_net := tr_net_of_shallow shallow_identity`. Keep one `Check.lean` that
restates `tr_net` and the width formula as `example`s and prints axioms.

## 3. Conventions and tooling

* Lean 4.4.0 with Mathlib of 21 Dec 2023 (`.lake/packages/mathlib`): names of that era
  (`AnalyticOn` not `AnalyticOnNhd`, `IsROrC`, `Finset.sum_powerset_insert`, `Fin.cons`, `zpow`);
  no `Real.fourierIntegral` inversion, no `charFun`, no `mgf` uniqueness. Grep the local Mathlib
  before guessing a name.
* Compile only through the cn wrapper from the repository root, never on the head node:
  `mkdir -p .lake/build/lib/research/sN/tr_two_layers && /data/cluster/users/jzimmermann/maxcat_cpu/cn -c 1 -m 12G 'lake env lean -o .lake/build/lib/research/sN/tr_two_layers/<File>.olean research/sN/tr_two_layers/<File>.lean' > research/sN/tr_two_layers/<File>.log 2>&1; echo EXIT=$? >> research/sN/tr_two_layers/<File>.log`.
  Imports: `research.sN.tr_two_layers.<File>`. At most 2 concurrent cn jobs per agent.
* No `sorry`, `admit`, `native_decide`, new `axiom`s. Receipts: `#print axioms` must show only
  `propext`, `Classical.choice`, `Quot.sound`.
* Each lane writes only its own files (prefix `T_`, `C_`, `U_`, `N_`, `S_`); shared `Defs.lean` is
  read-only. Keep `LOG.md` (one line per runner) and `HANDOFF.md` when handing off.
