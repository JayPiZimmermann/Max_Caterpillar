# Exponential Width for the N-Input Maximum in Two Hidden ReLU Layers (Palomar Bundle)

Self-contained Lean 4 (`v4.37.1`) verification bundle formatted for the
[Palomar Registry of Lean-Verified Mathematics](https://palomar-registry.org/).

- **Interactive proof exposition & formula unroller:**
  <https://exponential-max.fly.dev/exponential-max-tutorial.html>
- **Main research repository:**
  <https://github.com/JayPiZimmermann/Max_Caterpillar>

## Principal result

For every positive integer $N$, there exists an explicit feedforward ReLU
network with two hidden layers, rational weights, zero biases in every layer, a
linear scalar output layer, and no skip connections that computes
$\operatorname{MAX}_N(x) = \max_{1 \le i \le N} x_i$ everywhere on
$\mathbb R^N$, with widths

$$
h_1 = \binom{N}{2} + N + 1, \qquad
h_2 \le 2 + \frac{\sqrt{17}-1}{8}\left[\left(\frac{71+17\sqrt{17}}{16}\right)^N - \left(\frac{109+27\sqrt{17}}{32}\right)^N\right] = O(8.81830^N).
$$

`Challenge.lean` advertises this theorem both in structured `Network` form
(`ExponentialMax.exponential_max`) and in a pure-Mathlib rational matrix form
using zero project-specific definitions
(`ExponentialMax.exponential_max_rat_matrices`).

## Repository structure

- `Challenge.lean` — small, Mathlib-only human-auditable statement surface (< 115 lines).
- `Solution.lean` — proved counterparts verified against `Challenge.lean` by `lake comparator`.
- `ExponentialMax/` — self-contained sorry-free proof development (20 modules).
- `comparator.json` — `lake comparator` configuration checking both advertised theorems and restricting axioms to `propext`, `Quot.sound`, and `Classical.choice`.
- `formalization.yaml` — Palomar `v0.4` metadata, provenance, and AI disclosure.
- `LICENSE` — Apache License 2.0 covering this repository snapshot.

## Reproduce mechanical verification

```sh
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
./scripts/verify-comparator.sh
```
