# Connected components of exact MAX fibers: what is proved, how, and at what evidence level

Status note, 12 November 2026. Replaces the component paragraphs of `count65_complete.md` and
`../max5_exact/README.md` where they differ. Evidence levels used below:

- **Lean (clean):** exact statement restated by `example`, axioms `propext`, `Classical.choice`,
  `Quot.sound`, whole import closure rebuilt from source.
- **Lean (package):** as above, but only the package's own files were rebuilt from source; its
  dependencies came from the shared build (timestamps consistent). Independent checker plus a
  coordinator receipt (`research/sN/wip_counts/coord/*.lean`).
- **Hand:** mathematical argument with no Lean counterpart. Not a result.

## 1. Objects

A network of widths (h₁, h₂) on N inputs computes
f(x) = b₃ + Σ_k w₃ₖ σ(b₂ₖ + Σ_j W₂ₖⱼ σ(b₁ⱼ + Σ_i W₁ⱼᵢ xᵢ)), σ(t) = max(0, t),
with arbitrary real weights and biases and no skip connections (`MaxCaterpillar.Network`).
The target is Max_N(x) = max_i xᵢ on all of ℝ^N.

The *exact fiber* F(N; h₁, h₂) is the set of parameter vectors with f = Max_N everywhere, with the
subspace topology of Euclidean parameter space (`ExactFiber`). Three symmetries act on it:
positive rescaling of a hidden neuron (incoming weights and bias by s > 0, outgoing weights by
1/s), permutations of the hidden neurons of a layer, and permutations of the inputs. The
*symmetry quotient* Q(N; h₁, h₂) is F modulo the equivalence relation they generate, with the
quotient topology (`SymmetryQuotient`). "Q has n components" means a bijection between the
connected components of Q and {0, …, n−1} (`HasComponentCount N h₁ h₂ n`).

A hidden neuron is *removable* if all its outgoing weights vanish, or all its incoming weights and
its bias vanish (`HasRemovableNeuron`). A component is *reducible* if it contains an exact network
with a removable neuron (`IsReducibleComponent`); this is equivalent to meeting the zero-padded
image of the exact fiber of a strictly smaller architecture (`isReducibleComponent_iff_padded`).
The *strong* notion also forbids expansions: duplicated neurons whose outgoing weights split the
original, together with zero padding (`Strong.IsExpandedSolution`). Duplicate, proportional,
dead and constant neurons can be deformed inside the fiber to a zero neuron, so they add nothing
to reducibility (`fiber_padding/strong`); an opposite pair of neurons cannot (`Counter2.lean`).

## 2. MAX4

The least widths are (6,3) (`max4_widths_iff`), and 6 is the least first width at every second
width (`first_width_ge_six_max4`). The minimal network is
Max₄ = max(x₂,x₃) + σ(max(x₀,x₁) − max(x₂,x₃)), with first rows x₀−x₁, x₂−x₃, ±x₁, ±x₃
(`maxFourNet`). Its second layer must carry M = max(x₂,x₃) through a ReLU layer.

**(6,3) has exactly 2 components** (`max4_6_3_has_two_components`, Lean (package), audited).
Mechanism: M can be carried as a *signed head*, σ(M) − σ(−M) by two neurons with opposite output
weights, or as a *split head*, σ(σ(x₂−x₃)+σ(x₃)) − σ(σ(−x₃)), and every exact (6,3) network is
joined to one of these two representatives (`conn_cases`). They are separated by an invariant
Φ(n) = Σ_π absEval(n)(π·x₀), the sum over the 24 input permutations of the test point
x₀ = (0,0,1,−1) of the bias-free evaluation with every output weight replaced by its absolute
value, absEval(n)(x) = Σ_k |w₃ₖ| σ(Σ_j W₂ₖⱼ σ(Σ_i W₁ⱼᵢ xᵢ)). Φ is continuous and
symmetry-invariant on the fiber, equals c_S on the signed representative, and is at least
c_S + 2 on the split one (`Phi_dichotomy`). No component is reducible, since the
architecture is minimal (`max4_6_3_no_reducible_component`).

**(6,4) has exactly 1 component** (`C64.max4_6_4_component_count`, Lean (package), audited).
Mechanism: a spare second neuron lets the two heads be deformed into each other (the
"negative blank exchange" of `c64/Flip.lean`), and the zero-bias quotient is path connected; the
bias retraction transports this to all biases.

**(6,5) has exactly 65 components, exactly 1 of them reducible** (`Count65` for the count,
pushed; `max4_6_5_reducible_component_count`, strong version
`max4_6_5_exactly_64_components_without_expandedSolution`, Lean (package), audited, pushed to
`proof/max4-padding-20261111`). Up to symmetries every exact (6,5) first layer is of one of three
types (`max4_first_matrix_trichotomy`):
- *paired*: x₀−x₁, x₂−x₃, ±(a x₁ + b x₃), ±(c x₁ + d x₃) with ad − bc ≠ 0 (1 component);
- *mixed*: x₀−x₁, x₁−x₂, x₃−x₂, t(x₀−x₁) − (x₁−x₂), ±x₂ with t > 0 (32 components);
- *star*: x₀−x₁, x₁−x₂, x₃−x₂, (x₀−x₁) + r(x₁−x₂), ±x₂ with 0 < r ≤ 1 (32 components).
Mechanism of the reducibility count: a removable first neuron would give an exact network of
first width 5, which does not exist; a removable second neuron gives an exact (6,4) network with
the same first layer, every exact (6,4) network is paired, and all paired (6,5) networks lie in
one component. So the paired component is the only reducible one, and the 64 mixed and star
components contain no padded smaller solution, even in the strong sense. This answers the
padding question negatively at (6,5).

**(6,6) has at least 5 components, and one of them is irreducible**
(`max4_6_6_components_ge_five`, `max4_6_6_exists_irreducible_component` with strong version,
Lean (package), audited). Three mechanisms:
1. *Clopen sectors* (`sep66`, every h₂ ≥ 5): the paired, mixed and star-type first layers form
   closed, symmetry-invariant sets, and no exact path leaves a sector. Degenerate limits (two
   proportional first rows, a zero row) are excluded because the exact set is closed and such a
   limit would be joined to a zero first neuron, giving first width 5. The one wall that is not
   degenerate, mixed → paired as t → 0, is excluded by the bound 1 ≤ t · (coefficient size) for
   any number of second-layer gates (`any_gate_coefficient_bound`): a path with bounded
   parameters cannot reach t = 0. Hence at least 3 components at every (6, h₂ ≥ 5)
   (`max4_6_components_ge_three`).
2. *Branch label inside the mixed sector* (`branch66`): each second neuron gets a "level point"
   from its weights on the four invariant first rows; the tails at ±∞ along the diagonal force
   zero class sums; a finite classification of at most four weighted level points leaves exactly
   two patterns (chart A, chart B), which are closed, symmetry-invariant and complementary. So
   padded mixed A and padded mixed B are different components. The argument needs h₂ = 6: at
   h₂ = 7 an explicit path joins A and B (hand).
3. *A new network* (`star66/ForkNet.lean`): with u = x₀−x₂, v = x₁−x₂, w = x₃−x₂, first rows
   u, v, 2w−u−v, 3w−2u−2v, ±x₂, and U = σ(u), V = σ(v), Y₁ = σ(2w−u−v), Y₂ = σ(3w−2u−2v),
   2·max(u,v,w,0) = −U − V + 3Y₁ − 2Y₂ + σ(Y₁−U+V) + σ(Y₁+U−V) + 2σ(Y₂−2Y₁+U+V) − σ(Y₁−U−V),
   and Max₄ = x₂ + max(u,v,w,0). The first layer is an inward "fork" with parameter κ = 3/4 < 1;
   the κ < 1 fork first layers form a clopen symmetry-invariant set at every second width
   (`isClopen_setLF`), disjoint from the star layers. *Irreducibility*: every network in the
   component keeps a fork first layer; a removable first neuron is impossible (first width 6 is
   minimal); a removable second neuron would give an exact (6,5) network with a fork first layer,
   contradicting the trichotomy (`not_lowFork_of_exact_six_five`). So this mechanism is born at
   (6,6) and is not inherited from any smaller architecture: the padding answer is NO at (6,6)
   as well.
Open: whether padded star I and padded star II are separate (then ≥ 6) or joined; the upper
bound (every other component reducible). Running: `starsep66`.

**(6,7) has at least 3 components** (`max4_6_components_ge_three 2`). The padded fork network
should give a fourth (running: `fork67`); if so, the earlier conjecture "(6,7) = 3" is false.

**(7,3): conjecture 1 component; three of four cases proved** (Lean (package), audited).
Write z for the number of first rows with coordinate sum 0; every exact (7,3) network has
2 ≤ z ≤ 5. Proved: z = 2 (`z2_component`), z = 5 (`z5_component`), and every network in
*comparator form* (zero biases, frame rows x₀−x₁ and x₂−x₃, one second neuron computing exactly
μ(max(x₀,x₁) − max(x₂,x₃)) with w₃·μ = 1) lies in the single reducible component (`pp73`). The
proofs normalise the network by explicit exact paths (deviation scaling, q-scaling, comparator
rotation) to a planar base problem on two coordinates, which is classified by a two-ReLU
interval lemma. Open: z ∈ {3,4} must reach comparator form. Three attempts stalled on one
configuration, the *hand-over*: the comparator neuron makes the tie crease above a breakpoint
and a base neuron below it, mediated by a coincident weight class; a local model shows local
analysis cannot exclude it (`handover_local`, archived). Running: `handover73` decides it by
construction or exclusion. (8,3) and (7,4) wait on (7,3) through archived reductions.

## 3. MAX5

**Least first width 9, with a (9,11) witness** (`FirstNine.max5_min_first_width`, Lean (clean),
253-module closure rebuilt; not pushed). Mechanism: in the bias-free form the first rows split
by coordinate sum into positive, zero and negative; the maximum along ±(1,…,1) forces at least one
positive-sum and one negative-sum row; the zero-sum rows must satisfy two covering conditions
(every 3-set and every 4-set of coordinates is covered by a row supported inside it) and a
factorisation condition; with at most six zero-sum rows a kernel-checked classification forces
the "bowtie" configuration, which admits no second-layer completion (rectangle obstruction).
Hence at least 7 zero-sum rows and h₁ ≥ 9. The nine-row first layers split as (1,1,7) or
(2,2,5) (archived `nine_rows_split_iff`), but the split is not a component invariant: the
(2,2,5) network C5 is joined inside the fiber to a (1,1,7) network (archived tilt).

**Second width:** 4 ≤ h₂ ≤ 11 at h₁ = 9 and 4 ≤ h₂ ≤ 6 at h₁ ≥ 10 (Lean). No decisive
improvement; failed routes with reopening conditions are in
`../max5_exact/lean_20261111_dead_ends.md`.

**Fibers:** (9,11) has a reducible component iff an exact (9,10) network exists, and (10,6) iff
an exact (9,6) or (10,5) network exists (archived receipt `Frontier.lean`, Lean (package)).
Only "at least one component" is known at either architecture. A depth-first search over
constructions, lower bounds and fiber invariants is running (`research/sN/wip_max5`).

## 4. Reproducibility

Receipts: `research/sN/Check20261111.lean` (first width 9; (6,3); (6,4); (6,5) reducibility),
`research/sN/fiber_padding/Check.lean` (pushed), `research/sN/wip_counts/coord/{P7,R2,R3,R4,R5}.lean`
(the (7,3) pieces, the (6,6) bounds, fork irreducibility). All compile on a compute node with
`lake env lean` and print only the three standard axioms. Before publication a count needs a
clean closure rebuild, as done for the first-width proof.
