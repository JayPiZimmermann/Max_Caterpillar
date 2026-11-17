# starsep66: padded star branch I versus II at (6,6)

Status: neither (S) `max4_6_6_components_ge_six` nor (J) is proved. Hand decision (not evidence): (S).

## Lean-checked, then deleted under rule 5 (axioms propext, Classical.choice, Quot.sound)
- `residual_card_add_two_le` (any `Fintype ι`). From `Σ d σ(aσz + bσ(−z) + C x) = z + H x`, there is
  S with |S|+2 ≤ |ι| and `H = lin(C) + Σ_S dσ(C)`.
  Proof: `Mixed65.finite_signed_carrier_extraction`; take S = {a=0} if ≥2 neurons have a≠0, else
  S = {b=0} if ≥2 have b≠0. Otherwise a≠0 only at p and b≠0 only at q; then p≠q, and the balance
  `d_p σ(−C_p) = d_q σ(−C_q)` (as in `Mixed65/MinimalExtraction`) gives C_p, C_q ≥ 0, so S is the rest.
- `physical_residual` (`PhysicalExtraction/Coordinates`, h₂ general, any biases); `sn_residual_four`, `fork_residual_four`: at (6,6) with SN rows (abc≠0) or fork rows (κ≠1),
  exactly 4 original gates carry the residual (lower bound: library `card_ge_four`).
- `Star65.firstRows r = carrierRows ![(1,−1,0),(0,1,0),(0,0,1),(1,r−1,0)]`, so the star frame has
  ≤ 4 original gates; with r1_irr66 `star_residual_four_degenerate`, 3 are essential.
- So the (6,7) five-core I↔II family (c66_67 `Ident`) has no (6,6) analogue. This closes r1_c67's
  "one σ(x₂) reader" gap and the 5-gate-tail gap in star66's V argument.

## Why (S) (hand)
1. Star frame: the 3-gate core is branch I or II (`Count65/Star/ResidualClassification`). The two
   are closed families with no common gate, so a path inside the star frame keeps its type.
2. SN(++−), a, b > 0 > c:
   - The 4 gates are i = U(σx−σy)+Wσz, j = U(σx−σz)+Tσl, k = W(σz−σy)+Tσl, and a negative n
     (`StarNonroot/Obstruction.three_positive_one_negative`, `exists_negative_gate`).
   - The 12-carrier on the positive cell (`interior_carrier12_active`) is one of:
     - i with W = 0 (limit A−W, level point C);
     - j = T(σl + c(σx−σz)) (limit Z);
     - k = T(σl + c(σy−σz)).
   - j and k are star66's V. On x, y ≥ 0 > z, j's crease b(y−x) = −cz cannot be cancelled by k
     (that forces T_k = 0), so n must cancel it. The rest of the exclusion is not in Lean.
3. SN(+−−), a > 0 > b, c (shared external carrier σx−σy−σz):
   - The 12/13 carriers T(σl + c(σy−σz)) and T(σl + b(σz−σy)) tend to Z as b → 0 or c → 0.
   - The case with external carriers i ≠ j and pure carrier σx−σy has limit gates {X−Y, X−Y−Z, n}.
     These fit neither branch, so no convergent limit reaches the star frame.
4. κ > 1 forks: the `ForkExclusion.exists_innerU` carrier at α = 0 is (−1,1,1,0), which is Z after
   the relabelling (x0,x1,x3) ↦ (x3,x1,x0). As κ → ∞ the frame becomes SN(+−−).

## Exact residual for (S)
(a) Closed labels StarI and StarII on exact networks with `W₁ ~ Star65.firstRows r`, with a
    dichotomy. Also: type II has no non-head neuron at C = (r,1,r−1), and type I has none at
    Z = (r,1,r). Route: branch66 `Finite`/`Reduce`/`Net`/`Label` with targets (r,1), (1,1), (r−1,r),
    or `physical_residual` + RST4 + 3-gate classification.
(b) Closed shadows:
    - ShC on SN(++−): ∃ neuron λ(σ(x_a−x_c) − σ(x_b−x_c)) with out·λ = ±1, a and b the positive
      leaves. Needs j and k excluded and a unique facet carrier.
    - ShZ on SN(+−−) and κ > 1 forks: the item 3 or InnerU carrier with |out·λ·l_c| ≥ 1/2.
(c) C_I = StarI ∪ ShC and C_II = StarII ∪ ShZ must be closed and partition exact `InX ∖ setLF`
    (sep66, star66).
Obstacle: (a) is about the size of branch66. (b) is a new spurious-crease analysis per frame. No
invariant avoiding (b) was found; first-matrix invariants cannot separate I from II.

## Alternative sixth component (not attempted)
- κ<1 forks are rigid: 4 gates plus 2 τ-readers. For α, β < κ, S = {InnerLowU, InnerLowV,
  Outer, negative} (`BelowOne`).
- Candidate invariant: the product of out·r of the two inner carriers, in {±1}. It is swap-invariant
  and would separate `forkNet` from forkNet with g1 flipped (σg = g + σ(−g)).
- Open: τ-readers with carrier-shaped parts; boundaries α = κ, β = κ; the corner α = β = κ = 1/2.

Reopening: a Lean proof of (a)+(b). Alternatively, an exact SN(+−−) or κ>1-fork (6,6) network with branch-I star
limit, or an SN(++−) network with carrier j or k; either gives (J).
