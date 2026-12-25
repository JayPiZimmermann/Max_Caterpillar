# Exact MAX with two hidden ReLU layers

For every positive integer $N$, an explicit ReLU network with two hidden layers
computes $\operatorname{MAX}_N(x) = \max_{1\le i\le N} x_i$ everywhere on
$\mathbb R^N$, improving the second-hidden-layer width upper bound from
$2^{O(N\log N)}$ to $2^{O(N)}$. All weights are rational, all biases are zero,
the output layer is linear, and the network uses no skip connections.

The [main theorem](MaxCaterpillar/Exponential/Main.lean),
`MaxCaterpillar.exponential_max`, proves the following widths for the first
hidden layer ($h_1$) and second hidden layer ($h_2$):

$$
\begin{aligned}
h_1 &= \binom{N}{2}+N+1, \\
h_2 &\le 2 + \frac{\sqrt{17}-1}{8}
\left[\left(\frac{71+17\sqrt{17}}{16}\right)^N -
      \left(\frac{109+27\sqrt{17}}{32}\right)^N\right].
\end{aligned}
$$

The first hidden layer has quadratic width, and the exponential base in the
second hidden layer bound is $\frac{71+17\sqrt{17}}{16} \approx \mathbf{8.81830}$
(square roots appear only in the upper bound, never in the rational network
weights).

## Interactive proof exposition website

- **Live deployment:** <https://exponential-max.fly.dev/exponential-max-tutorial.html>
- **Static source directory:** [`exponential-max-website/`](exponential-max-website/)

A standalone, zero-dependency interactive website presenting the construction
and proof lives in [`exponential-max-website/`](exponential-max-website/):

- **Chapter I (`exponential-max-tutorial.html`):** Inclusion–exclusion into
  subset-average maxima $W_L$, zero cross-$L$ second-hidden-layer neuron reuse,
  the binomial reduction to a single subset $L$, and an animated staged
  unrolling view showing mid-stage and bottom-row trajectory merging.
- **Chapter II (`exponential-max-unrolling.html`):** Implicit fixed-point
  characterization of $W_L$, the equation-unrolling rules (`Drop-r`, `Drop-S`,
  `Sub-w`, `Sub-σ`, `Add-Sub`), and a two-mode exact-rational interactive
  formula unroller comparing Smart (ordered) vs. Random unrolling on live
  formulas.
- **Chapter III (`exponential-max-counting.html`):** Anatomy of the functions
  wrapped by the second-hidden-layer ReLUs at $r = 0$, a self-contained
  elementary $2^{O(N)}$ proof via contiguous-slice parenthesizations, how
  ordered unrolling escapes the $|[N] \setminus L|!$ blow-up, and the
  additional structural properties behind base $8.81830$.
- **Chapter IV (`exponential-max-lean.html`):** Module-by-module map with
  line-anchored links to [`MaxCaterpillar/Exponential/`](MaxCaterpillar/Exponential/)
  and AI disclosure.

To preview locally (requires no package installation—only any static HTTP
server):

```sh
cd exponential-max-website && python3 -m http.server 8000
```

Then open <http://localhost:8000/>. See
[`exponential-max-website/README.md`](exponential-max-website/README.md) for
zero-build static deployment instructions.

## How the proof works

**Recover MAX from subset averages.** For each nonempty subset
$L \subseteq [N]$, let $W_L(x)$ be the largest average over subsets containing
$L$. Adjoining a maximizing coordinate $a$ preserves $W_L$, so pairing $L$ with
$L \cup \{a\}$ cancels all terms except $L = \varnothing$:

$$
\max_{1 \le i \le N} x_i = \sum_{\varnothing \ne L \subseteq [N]} (-1)^{|L|+1} W_L(x).
$$

By the binomial theorem ([`Sum.lean`](MaxCaterpillar/Exponential/Sum.lean)),
bounding the second-hidden-layer dictionary size of one fixed $W_L$ by
$C\,\alpha^{N-|L|}\,\beta^{|L|}$ immediately bounds total width by
$2 + C\bigl((\alpha+\beta)^N - \alpha^N\bigr)$ without sharing
second-hidden-layer dictionary neurons across distinct subsets $L \ne L'$.

**Implicit fixed-point equation for $W_L$.** Write $\sigma(u) = \max(0, u)$.
For $L \ne \varnothing$, $W_L(x)$ is the unique real solution $w$ of

$$
\sum_{i \notin L} \sigma(x_i - w) - |L|\,w = -\sum_{a \in L} x_a.
$$

[`Water.lean`](MaxCaterpillar/Exponential/Water.lean) and
[`Assembly.lean`](MaxCaterpillar/Exponential/Assembly.lean) formalize existence,
uniqueness, and the inclusion–exclusion assembly, including ties.

**Ordered equation unrolling into two hidden layers.** Embedding the equation
above into a parametrized family $G_{S,r}(x, w)$ and alternating linear
substitutions ([`Average.lean`](MaxCaterpillar/Exponential/Average.lean)) with
size-reducing drops ([`Difference.lean`](MaxCaterpillar/Exponential/Difference.lean))
eliminates $w$ down to ReLUs of $\mathbb Q$-linear combinations of $x_i$ and
$\sigma(x_i - x_j)$, all spanned by the shared first hidden layer
([`Compiler.lean`](MaxCaterpillar/Exponential/Compiler.lean)). Adding and
subtracting intermediate terms so coordinate drops act only on adjacent sorted
elements of $S$ and multiplicity drops act only at $\max S$
([`Pack.lean`](MaxCaterpillar/Exponential/Pack.lean),
[`Recurrence.lean`](MaxCaterpillar/Exponential/Recurrence.lean)) confines the
resulting dictionary to contiguous-slice structures
([`Grammar.lean`](MaxCaterpillar/Exponential/Grammar.lean),
[`Decode.lean`](MaxCaterpillar/Exponential/Decode.lean),
[`Family.lean`](MaxCaterpillar/Exponential/Family.lean)).

**Finitary counting and base optimization.** Weighting contiguous-slice
structures and $\max S$ coordinate shifts by $z = u(1-u)^2$ for $u \in (0, 1)$
([`Poly.lean`](MaxCaterpillar/Exponential/Poly.lean),
[`Coefficients.lean`](MaxCaterpillar/Exponential/Coefficients.lean),
[`Count.lean`](MaxCaterpillar/Exponential/Count.lean)) and minimizing
$\frac{1+u}{u(1-u)^2}$ at $u = \frac{\sqrt{17}-3}{4}$
([`Parameters.lean`](MaxCaterpillar/Exponential/Parameters.lean)) yields the
displayed width bound in [`Main.lean`](MaxCaterpillar/Exponential/Main.lean).

## Can the exponential base be lowered?

Lean verifies that $u = \frac{\sqrt{17}-3}{4}$ minimizes the exponential base
in this counting argument
([`Parameters.lean`](MaxCaterpillar/Exponential/Parameters.lean)). A separate
unformalized check shows that deduplicating identical functions within the same
contiguous-slice family preserves the asymptotic base $\approx 8.81830$.
Lowering the base further—or determining whether $\operatorname{MAX}_N$ admits
polynomial width in two hidden ReLU layers—would require either a different
unrolling scheme or cross-subset cancellations/linear dependencies in the
output layer.

## Check the Lean proof

The repository pins Lean and Mathlib to version 4.4.0. With Elan installed, run
from the repository root:

```sh
lake exe cache get
lake build MaxCaterpillar.Exponential.Main
```

To inspect the theorem statement and verify that it uses only standard axioms:

```lean
import MaxCaterpillar.Exponential.Main

#check MaxCaterpillar.exponential_max
#print axioms MaxCaterpillar.exponential_max
```

A self-contained Lean `v4.37.1` (`module`-enabled, `lake comparator` /
`nanoda_bin` / `con-ron` verified) bundle for the
[Palomar Registry of Lean-Verified Mathematics](https://palomar-registry.org/)
is published on the standalone branch
[`palomar/exponential-max`](https://github.com/JayPiZimmermann/Max_Caterpillar/tree/palomar/exponential-max).

## Provenance and related formalizations in this repository

The exponential construction was found by Anthropic models, and the proof,
width optimization, and Lean 4 formalization were developed with OpenAI
GPT-6.3. The interactive website in
[`exponential-max-website/`](exponential-max-website/) was created with Google
DeepMind's Gemini 4 Carbon and curated and adapted by the author.

The [`MaxCaterpillar/Exponential/`](MaxCaterpillar/Exponential/) formalization
uses the repository's shared network definitions
([`MaxCaterpillar/Definitions.lean`](MaxCaterpillar/Definitions.lean)) and
compilation lemmas
([`MaxCaterpillar/Compilation.lean`](MaxCaterpillar/Compilation.lean)). This
repository also contains the concurrent superexponential caterpillar
construction ([`paper/main.tex`](paper/main.tex),
[`MaxCaterpillar/Theorems.lean`](MaxCaterpillar/Theorems.lean)) and
formalizations for continuous piecewise affine functions
([`MaxCaterpillar/CPWL.lean`](MaxCaterpillar/CPWL.lean)).
