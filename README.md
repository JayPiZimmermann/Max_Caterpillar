# A second hidden layer width lower bound for exact MAX

Let a fully connected ReLU network with two hidden layers of widths
$h_1$ and $h_2$ and an affine output compute $\max(x_1,\ldots,x_n)$
on all of $\mathbb R^n$. All weights and biases may be arbitrary reals.

**If $h_1=o(n^3)$, then $n^D=o(h_2)$ for every fixed natural number $D$.**

For every $n\ge 4$, the proof gives

$$
\log h_2 > \frac{\log n}{6000}
\sqrt{\frac{n^3}{\max\{h_1,n^2\}}}.
$$

In particular, $h_1=O(n^2)$ forces $h_2\ge n^{\Omega(\sqrt n)}$.
For each fixed $D\in\mathbb N$, the proof also gives a sharper bound for
all sufficiently large $n$,

$$
h_2\le n^D \quad\Longrightarrow\quad
n^3\le (12D^2+42D+37)h_1.
$$

## What the proof counts

For any set $U$ of $m\ge 4$ input coordinates, consider the rows of
the first weight matrix whose entries sum to zero. Let $S(U)$ count
their distinct nonempty supports contained in $U$. A support counts
once, even if many different rows have that support. The local bound is

$$
S(U)\left(\frac{\log h_2}{\log m}\right)^2 > \frac{m^3}{10^8}.
$$

For example, the superpolynomial conclusion still holds if there is
a set $U$ with $n\le m^p$ for fixed $p$ containing only $o(m^3)$ such
supports of size three and $O(m^3)$ of size at least four. There is
no constraint on rows whose support is not contained in $U$.

The proof does not settle whether polynomial $h_1$ alone forces
superpolynomial $h_2$.

## Lean

[Definitions.lean](Definitions.lean) defines the network and MAX.
[Theorems.lean](Theorems.lean) contains the 25 public results in
`MaxWidth.Bounds`. Start with `subcubic`, `every_power`, `uniform`,
`polynomial_eventually` and `supports_on_subset`.

With Lean 4.4.0 selected by the toolchain file, run

```sh
lake exe cache get
lake build
lake env lean Proof/PublicAudit.lean
```

The last command prints the types and axioms of the public theorems.
The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

To replay the declarations in the kernel starting from just the imported
dependencies, run the following after building.

```sh
lake env lean --run Proof/FullReplay.lean \
  $(find .lake/build/lib -name '*.olean' ! -name PublicAudit.olean ! -name FullReplay.olean | sort)
```

## Acknowledgment

The proof was found with the help of an Anthropic model and GPT-6.3 Astra.
