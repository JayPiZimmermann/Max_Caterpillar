# The minimal first hidden width for the maximum of five inputs is nine

Status (2026-11-11): **proved in Lean**, both directions. `Main.lean` compiles with exit
status 0, with no `sorry`, `admit`, `native_decide` or new axiom anywhere in its import closure
below Mathlib (grep of all 96 project sources in the closure), and `#print axioms` prints
`[propext, Classical.choice, Quot.sound]` for each of the three final theorems.

## Final statements (`Main.lean`, namespace `MaxCaterpillar.Frontier.FirstNine`)

```lean
theorem ZNet.first_width_ge_nine_max5 {h₁ h₂ : ℕ} (net : ZNet 5 h₁ h₂)
    (h : ∀ x, net.eval x = Maximum 5 x) : 9 ≤ h₁

theorem first_width_ge_nine_max5 {h₁ h₂ : ℕ} (net : Network 5 h₁ h₂)
    (h : ∀ x, net.eval x = Maximum 5 x) : 9 ≤ h₁

theorem max5_min_first_width :
    (∃ h₂ : ℕ, ∃ net : Network 5 9 h₂, ∀ x, net.eval x = Maximum 5 x) ∧
    (∀ (h₁ h₂ : ℕ) (net : Network 5 h₁ h₂), (∀ x, net.eval x = Maximum 5 x) → 9 ≤ h₁)
```

`Network 5 h₁ h₂` (`MaxCaterpillar/Definitions.lean`) is an ordinary two-hidden-layer ReLU
network with arbitrary real weights and biases and no skip connections; `ZNet` is its bias-free
form. The full name of the first theorem is
`MaxCaterpillar.Frontier.FirstNine.ZNet.first_width_ge_nine_max5` (call it by name; dot notation
on a `ZNet` does not resolve to it). The witness in `max5_min_first_width` has second hidden
width 11.

Axioms of all three: `propext`, `Classical.choice`, `Quot.sound`.

What is not claimed: nothing here bounds the second hidden width; the statement concerns the
first hidden width only.

## Structure of the proof

| step | file | statement |
|------|------|-----------|
| interface | `Defs.lean` | `Factors`, `supp`, `CoverThree`, `CoverFour`, `bowtieShape`, `IsBowtie`, `bowtieFeat`; propositions `SixRowsClassification`, `CoverCardGeFive`, `BowtieRectangle` |
| assembly | `Assembly.lean` | `first_width_ge_nine_of`, `ZNet.first_width_ge_nine_of`: the three propositions imply `9 ≤ h₁` |
| rectangle | `Rectangle.lean` | `bowtieRectangle : BowtieRectangle` |
| classification | `ct/Final.lean` | `CT.sixRowsClassification : SixRowsClassification`, `CT.coverCardGeFive : CoverCardGeFive` |
| construction | `../max5_optimal_20261103/construction/nine_eleven/Physical.lean` | `Max5Optimal.NineEleven.network : Network 5 9 11`, `network_correct` |
| combination | `Main.lean` | the three final theorems above |

## Every file of the proof

Project library modules used (already compiled, not part of this directory):
`MaxCaterpillar/Definitions.lean`, `MaxCaterpillar/Frontier/{Basic,Asymptotics,FirstWidth,Claw,CoverCount,FirstWidthN}.lean`,
`MaxCaterpillar/Fiber/{PositiveKink,JumpBalance}.lean`,
`MaxCaterpillar/Frontier/StarCertificate/{CreaseLine,CreaseGeneric,CreasePositive}.lean`,
`MaxCaterpillar/Internal/Network.lean`,
`MaxCaterpillar/{Construction,Lemmas,Rationality,Compilation,RationalWidth,SmallArity}.lean`,
`MaxCaterpillar/SmallN/Common.lean`.

This directory (`research/sN/first_nine/`):

- `Defs.lean`, `Assembly.lean`, `Rectangle.lean`, `Main.lean`
- `ct/Core.lean` (includes the `kernel_rfl` elaborator: closes `a = b` by `Eq.refl b` with a type
  hint, so only the kernel evaluates; it adds no axiom), `ct/Bits.lean`, `ct/Util.lean`,
  `ct/SuppSearch.lean`, `ct/SuppData.lean`, `ct/Supports.lean`, `ct/Flag.lean`, `ct/Sound.lean`,
  `ct/ProfilesLemmas.lean`, `ct/data/F00.lean` … `ct/data/F45.lean` (46 generated certificate
  files), `ct/Profiles.lean` (generated), `ct/Reduce.lean`, `ct/Bowtie.lean`, `ct/Final.lean`

Construction (`research/sN/max5_optimal_20261103/construction/nine_eleven/`):
`Defs.lean`, `Weights.lean`, `Cells0.lean` … `Cells7.lean`, `Identity.lean`, `Evaluation.lean`,
`Physical.lean`.

Not part of the proof: `ct/gen/` (the generator scripts of the certificate data; never
evidence).

## Recompiling everything, in order

Run nothing on the head node. Every command goes through the wrapper
`/data/cluster/users/jzimmermann/maxcat_cpu/cn` from the repository root; at most three
concurrent jobs. `C` below abbreviates: compile `<path>.lean` to its importable `.olean`,

```sh
cd /home/fe/jzimmermann/code/MaxCaterpillar
CN=/data/cluster/users/jzimmermann/maxcat_cpu/cn
C() { mkdir -p ".lake/build/lib/$(dirname "$1")" && \
      $CN ${2:+-m $2} "lake env lean -o .lake/build/lib/$1.olean $1.lean"; }
```

Files on one line are independent of each other and may run in parallel (three at a time).
The project library modules listed above must already be compiled.

```sh
D=research/sN/first_nine
C $D/Defs
C $D/Assembly;  C $D/Rectangle;  C $D/ct/Core
C $D/ct/Bits;   C $D/ct/SuppSearch;  C $D/ct/ProfilesLemmas
C $D/ct/Util;   C $D/ct/SuppData 12G
for f in $(seq -w 0 45); do C $D/ct/data/F$f 12G; done      # independent; three at a time
C $D/ct/Flag;   C $D/ct/Sound;   C $D/ct/Supports
C $D/ct/Reduce; C $D/ct/Bowtie;  C $D/ct/Profiles
C $D/ct/Final

N=research/sN/max5_optimal_20261103/construction/nine_eleven
C $N/Defs;  C $N/Weights
for i in 0 1 2 3 4 5 6 7; do C $N/Cells$i; done              # independent; three at a time
C $N/Identity;  C $N/Evaluation
C $N/Physical

C $D/Main        # prints the three statements and their axioms
```

The certificate files `ct/data/F*.lean` and `ct/Profiles.lean` are produced by the scripts in
`ct/gen/`; regenerating them is not needed to check the proof.

Expected output of the last command:

```
'MaxCaterpillar.Frontier.FirstNine.ZNet.first_width_ge_nine_max5' depends on axioms: [propext, Classical.choice, Quot.sound]
'MaxCaterpillar.Frontier.FirstNine.first_width_ge_nine_max5' depends on axioms: [propext, Classical.choice, Quot.sound]
'MaxCaterpillar.Frontier.FirstNine.max5_min_first_width' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## What was checked in the final combination, and what was not

- `Main.lean` was compiled on a reserved compute node to `Main.olean` (exit 0, no warnings).
- For all 96 project modules in the import closure of `Main.lean`: the `.olean` exists, is newer
  than its source, and is not older than the `.olean` of any project module it imports.
- Grep of all those sources for `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`,
  `implemented_by`, `extern`, `reduceBool`: one hit, a comment in `ct/Util.lean` line 10.
- An independent audit on 2026-11-11 recompiled the whole 253-module closure from source in one
  pass (all exit 0) and restated the three statements; its working files were removed from the
  repository afterwards. The current sources still match the audited hashes.
- Receipt: `research/sN/Check20261111.lean` (exit 0, standard axioms).
  Nothing is committed to git yet.
