# The Tallavarjula–Rastegar two-hidden-layer MAX network, formalized (14 November 2026)

Source: S. Tallavarjula and S. A. Rastegar, *Two Hidden Layers Suffice for Exact ReLU
Representation*, Zenodo preprint v1.0.1 (14 Oct 2026), doi:10.5281/zenodo.23377648 (ZeroResist
Labs). The site zeroresist.com does not list the paper; it is in the authors' Zenodo community.

## Result

**Lean (package), independently checked and rebuilt from source (31 files).**
`research/sN/tr_two_layers/F_Main.lean`:

```lean
theorem MaxCaterpillar.TR.tr_net (N : ℕ) [NeZero N] :
    ∃ net : Network N (firstWidth N) (trSecondWidth N),
      (∀ x, net.eval x = Maximum N x) ∧ net.HasRationalWeights ∧ net.HasZeroBiases
```

with `firstWidth N = N.choose 2 + N + 1` (the caterpillar first width) and
`trSecondWidth N = 2 + ∑_{r=1}^{N−1} (r−1)! (4^r − 3^r)`. Axioms: `propext`, `Classical.choice`,
`Quot.sound`. Receipts: `Receipt.lean` (coordinator), `Audit_Final.lean`, `Check.lean`. The widths
are exact, not upper bounds, and `N = 1` is included; the paper states them as upper bounds for
`n ≥ 2`. The paper's integrality claims are proved separately and independently checked:
`tr_net_integral` and `tr_net_integral_bounded` (N_Integral.lean, N_Integral2.lean) add to the
same existential statement that the first-layer weights lie in {−1, 0, 1}, the second-layer weights
are integers of absolute value at most N, and every output weight is ±1/r! with r ≤ N − 1 (so the
common denominator divides (N−1)!).

| N | first width | TR second width | caterpillar second width (`secondWidth`) |
|---|---|---|---|
| 2 | 4 | 3 | 2 |
| 3 | 7 | 10 | 5 |
| 4 | 11 | 84 | 314 |
| 5 | 16 | 1134 | 9702 |
| 6 | 22 | 19878 | 315872 |

Both second widths are exp(O(N log N)); the TR width is smaller from N = 4 on by a factor that
grows with N. Neither is close to the minimal widths: (6,3) for max₄ and h₁ = 9 for max₅.

## Mechanism (the paper's proof, as formalized)

Write d = m + 1. The incremental maximum `Fd m x = relu(−max x) = max(0,x) − max x` vanishes
unless every coordinate is negative, so its bilateral Laplace transform converges for positive ξ and
equals `1/((∑ξ)(∏ξ))` (`laplace_Fd`, T_LaplaceFd.lean). For a permutation π of the d labels and a
mask M of tail positions, the chain map `Lmap π M` (root `w = ξ_{π 0}`, masked prefix sums, unmasked
single coordinates) and the selected set `Jset π M = M ∪ {j : π_j > π_0}` define a signed source
`source m J u = ∑_{S ⊆ J} (−1)^|S| relu(−u₀ − ∑_{j∈S} u_j − ∑_{j∉S} relu u_j)`, which vanishes when a
selected coordinate is nonnegative (`source_eq_zero_of_nonneg`); under the polarization (3.2) its
transform is `w^{d−3}/∏ z_j (w − z_j)` (`laplace_source`). Pulled back by the coframe
`coframe π M = L^{-T}`, every chain source is absolutely integrable on the chamber
`0 < ξ₀ < ⋯ < ξ_{d−1}` with that transform (`laplace_chainSource`, T_LaplaceChain.lean). The rational
chain identity `1/((∑ξ)(∏ξ)) = (1/d!) ∑_π ∑_M (−1)^|M| w^{d−3}/∏ z_j(w−z_j)` (`chain_identity`,
C_ChainIdentity.lean) is proved by factorizing the mask sum, telescoping, the permutation sum
`∑_σ ∏_j (1 + a_{σj}/(a_{σ1}+⋯+a_{σj})) = (m+1)!` (`perm_prefix_sum`) and Lagrange interpolation.
Laplace uniqueness (`laplace_uniqueness`, U_Uniqueness.lean) then gives the shallow identity
`Fd m x = shallowSum m x` for all x (`shallow_identity`). Telescoping over the arity
(`maximum_eq_root_add_sum`) and the shared compact first layer give the network (`trNet`,
`trNet_eval`, `card_trIndex`, `tr_net_of_shallow`).

The uniqueness theorem had to be proved from scratch, since the project's Mathlib (December 2023)
has neither Fourier inversion nor characteristic-function uniqueness: one-sided uniqueness by the
substitution y = eˣ and Weierstrass approximation (`ae_zero_Iio_of_moments`), two-sided uniqueness
in one variable by holomorphy of the one-sided transforms, the identity theorem on a strip and
Liouville (`ae_zero_of_laplace_eq_zero_Ioo`), and the d-dimensional statement by Fubini slicing
(`laplace_uniqueness`). This is reusable analysis infrastructure.

## Sparse sources (14–16 November 2026): fewer units at d ≤ 3, growth open

The follow-up question was whether the construction becomes smaller when the averaging over all
`d!·2^{d−1}` chains `(π, M)` is replaced by a sparse signed combination of sources. At `d ≤ 3` it
does; for larger `d` the question is open. (A version of this section written on 15 November
claimed the opposite after misreading the level index `r` as `d − 1`; corrected 16 November.)

- Cost measure. The paper's level count `(d−1)!(4^d − 3^d)` for the incremental maximum of `d`
  coordinates is one second-layer unit per triple `(π, M, S)`, with no identification of coinciding
  units (Lean: `trIndex`, `card_trIndex`, `trN2_level_count` in N_Width.lean): 1, 7, 74, 1050,
  18744 units at `d = 1, …, 5` (`2 + 1 + 7 + 74 = 84` at `N = 4`). Some of these coincide as
  functions (all fully masked chains with the same root contain the unit `ρ(−x_root)`), so the
  number of distinct units per level is somewhat smaller; it has not been computed. A sparse family
  must be costed by its distinct units, with sharing across sources taken into account.
- The sparse identity at `d = 3` (Lean, X_Sparse3.lean, `sparse_three`, `sparse_three_chainFactor`,
  rational identity only): with hub `b`,
  `1/((a+b+c)abc) = X_b − V(a,b;c) − V(c,b;a)`, where `X_b` is the fully masked path `a→b→c→r`,
  `V(a,b;c)` the chain `a→b→r, c→r` (mask {1}) and `V(c,b;a)` its mirror. Three sources instead of
  24, with `4 + 4 + 2 = 10` distinct units (9 if `ρ(−x_a)` is shared with the level below), against
  74. At `d = 2` a single chain gives `F₂ = ρ(−x) − ρ(y − x − ρ(y))`: 2 units against 7. The
  function identities follow from `laplace_chainSource` and `laplace_uniqueness` as in
  F_Shallow.lean but have not been formalized, and no network with these widths has been built.
- General sources (hand analysis, not formalized): any rooted tree on the labels plus the root with
  a distinguished vertex `a` is a source; its transform is `w^{d−3}/∏_{c≠a} z_c (w − z_c)` with `w`
  the subtree sum at `a` and `z_c` the subtree sums; it is admissible on the chamber when the
  polarization is uniform (subtree dominance), and its inner hinges `ρ(x_c − x_{par(c)})` lie in the
  compact first layer. Residues: at `σ = 0` the source with its top deleted (target residue
  `−T_{d−1}`); at `ξ_i = 0` for a leaf `i` the source without `i` (target `T_{d−1}`); at `z_c = 0`
  the source with `c` deleted and its children re-parented to the root (must cancel); at `w = z_c`
  the source with `a` removed and the subtree of `c` re-attached at `par(a)`, now distinguished and
  possibly a non-leaf (must cancel; mirror pairs cancel it when `c` is a leaf); contracting a
  single-child parent of `a` gives minus the contracted source. The naive recursion
  `T_d = ∑ c_τ [τ̂_A + τ̂^{sw}_A − τ̂_top]` fails at `d = 4` (a hand computation, not Lean-checked,
  found a nonzero residual).
- Open: whether sparse families grow exponentially or factorially with `d`, that is, whether the
  saving persists at `d ≥ 4` (paper: 1050 at `d = 4`, 18744 at `d = 5`) and changes the growth
  rate exp(O(N log N)) of the second width. The deciding exact-arithmetic search at `d = 4, 5` was
  not run (the permission system refused it twice and the user then asked to continue without such
  runs); the exploration programs were deleted. Reopening condition: an exact search that counts
  distinct units including sharing across sources, followed by a Lean proof through
  `laplace_chainSource` and `laplace_uniqueness` as in F_Shallow.lean.

## What it does not give

Nothing for the open width windows or the fiber-component counts: the method is built for
unrestricted width (the paper says it gives no lower bound on the second width), and in transform
space an exact network identity is the same identity, with residue cancellation on rays playing the
role of our kink balances. One usable filter for candidate constructions comes with the paper's
Corollary 19 (from Averkov, Hojny and Merkert): every rational two-hidden-layer network for max_n
needs each prime p with p² < n in a denominator; for max₅ that is p = 2.
