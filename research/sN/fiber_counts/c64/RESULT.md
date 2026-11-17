# Max4 fiber at widths (6,4): exactly one connected component modulo symmetries

## Result (Lean-verified)

**Count: 1.** `HasComponentCount 4 6 4 1`, i.e.
`Nonempty (ConnectedComponents (SymmetryQuotient 4 6 4) ≃ Fin 1)`.
The quotient is inhabited, so this is one genuine component (not a vacuous statement).

All files are in `research/sN/fiber_counts/c64/`, namespace `MaxCaterpillar.Fiber.C64`,
compiled on compute nodes through the `cn` wrapper, no `sorry`/`admit`/`native_decide`,
no new axioms. `#print axioms` for every headline: `[propext, Classical.choice, Quot.sound]`.

### Headline statements (`Main.lean`)

```lean
theorem max4_6_4_component_count : HasComponentCount 4 6 4 1
theorem max4_6_4_component_count_unfolded :
    Nonempty (ConnectedComponents (SymmetryQuotient 4 6 4) ≃ Fin 1)
theorem zeroBiasQuotient_pathConnected :
    PathConnectedSpace (ZeroBiasSymmetryQuotient 4 6 4)
theorem zeroBias_component_count :
    Nonempty (ConnectedComponents (ZeroBiasSymmetryQuotient 4 6 4) ≃ Fin 1)
theorem max4_6_4_quotient_nonempty : Nonempty (SymmetryQuotient 4 6 4)
```

`Main.lean` also contains independent `example : <full type> := name` checks.

### The component

* Representative: first hidden layer `pairedRows identityCode` (rows
  `x₁-x₂, x₃-x₄, ±x₂, ±x₄`), zero biases, second hidden layer rows
  `[comparisonRow, baselineRow, -baselineRow, 0]`, output weights `[1, 1, -1, 0]`
  (`Epos identityCode`; class `EposQ identityCode identityCode_ne`). It computes
  `relu (a - b) + relu b - relu (-b)` with one unused second-hidden-layer neuron.
* Invariant: none is needed; the zero-bias symmetry quotient is path connected
  (`quotient_joined_base` in `Bridge.lean`: every point is `Joined` to the representative).

### Supporting statements

* `KMain.lean`
  ```lean
  theorem conn_Epos (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) (W : Fin 4 → Feat)
      (w : Fin 4 → ℝ) (hex : ExactK U W w) : Conn U (W, w) (Epos U)
  ```
  Fixed-code connectivity: every exact second layer over the first layer `pairedRows U`
  is connected to the signed endpoint by exact segments, permutations of the second hidden
  layer and positive rescalings (`Conn`, `Conn.lean`).
* `Cone.lean`: `exact_iff` (exactness of `cfgNet U W w` is the identity
  `∑ k, w k * relu (W k · φ) = max (A·φ) (B·φ)` on the feature cone `InK`).
* `Collapse2.lean`: `collapse` (neurons summing to a linear form `L` on the cone can be
  moved into `span (L⁺, L⁻)`), `quadrant_point`.
* `TwoDCan.lean`: `sol2_conn_can3` (classification of 3-neuron solutions of
  `∑ w relu (xρ + yν) = ρ - ν` on the quadrant, up to `Conn2`).
* `UnitAtom.lean`, `Flip.lean`: `unit_atom_any`, `conn_Eneg_Epos`.
* `TwoAtoms.lean`: `two_atoms`. `AtomsA.lean`: `conn_merge`, `conn_switch`.
* `AtomsB.lean`: `atoms_cases` (uses the library lemmas `network_three_atom_cases`,
  `offsets_zero_of_card_le_two`, `exists_positive_common_slope`).
* `Bridge.lean`: `conn_joined`, `normalized_rep4`, `EposQ_reverse`, `epos_joined_id`,
  `quotient_joined_base`.

### External inputs (Lean, kernel-checked through their `.olean`s)

* Library `MaxCaterpillar.Fiber.*` (bias retraction `hasComponentCount_iff_zeroBias`,
  scalar atom lemmas, code path `positiveCode_pathConnected`, `reverseCode`).
* Sibling research file `research/sN/fiber_padding/Max4General.lean`:
  `MaxCaterpillar.Fiber.Padding.max4_6_4_paired` (every exact `Network 4 6 4` has a paired
  first matrix). It is not part of the main library; its axioms are included in the
  `#print axioms` output above (standard only).

## Not proved here

* The number of components of the raw fiber `ExactFiber 4 6 4` (without the symmetry
  quotient) and of the raw zero-bias fiber. Not attempted.
* No statement for other widths.
* `Conn` records exact segments/permutations/positive scalings at fixed first layer; the
  converse (that quotient paths can be realized by `Conn`) is neither needed nor proved.
