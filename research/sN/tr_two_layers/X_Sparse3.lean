import research.sN.tr_two_layers.Defs

/-! # Record: the chain identity at `d = 3` holds with three sources (10 units against 74)

Tallavarjula–Rastegar average over all `3! · 2² = 24` pairs `(π, M)` with weight `(−1)^|M|/3!`.
The transform of the incremental maximum of three inputs is already the signed sum of THREE chain
sources: with hub `b`, the fully masked path `a → b → c → r` and the two mirror chains
`a → b → r, c → r` and `c → b → r, a → r` (mask `{1}`).  The difference poles of the two mirror
terms cancel, the remaining pair-sum poles cancel against the path.  Here only the rational
identity is checked; the function identity follows from `laplace_chainSource` and
`laplace_uniqueness` exactly as in `F_Shallow.lean`.

Cost (corrected 2026-11-16; the docstring of 2026-11-15 misread the level index): the paper's
level count `(d−1)!(4^d−3^d)` is one second-layer unit per triple `(π, M, S)`, with no
identification of coinciding units (`trIndex`, `card_trIndex`), so 74 units at `d = 3`.  The three
sources below have `4 + 4 + 2 = 10` distinct units (9 if `ρ(−x_a)` is shared with the level
below): a genuine saving at `d = 3`.  Whether sparse families keep winning for `d ≥ 4` is open;
see notes/berzins_max/tr_two_layers_20261114.md. -/

namespace MaxCaterpillar.TR

/-- `1/((a+b+c) a b c) = X_b − V(a,b;c) − V(c,b;a)` as rational functions on the chamber. -/
theorem sparse_three (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hac : a ≠ c) :
    1 / ((a + b + c) * (a * b * c)) =
      1 / ((a + b) * b * (a + b + c) * (b + c))
        - (-1 / ((a + b) * b * c * (a - c)))
        - (-1 / ((c + b) * b * a * (c - a))) := by
  have h1 : a + b ≠ 0 := by positivity
  have h2 : b + c ≠ 0 := by positivity
  have h3 : a + b + c ≠ 0 := by positivity
  have h4 : a - c ≠ 0 := sub_ne_zero.2 hac
  have h5 : c - a ≠ 0 := sub_ne_zero.2 hac.symm
  field_simp
  ring

/-- The same three terms written as TR chain factors: `chainFactor 2 w z` with `(w, z) = Lmap π M ξ`
for `π = (a,b,c), M = {1,2}`; `π = (a,b,c), M = {1}`; `π = (c,b,a), M = {1}`, up to the sign
`(−1)^|M|` of the paper. -/
theorem sparse_three_chainFactor (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hac : a ≠ c) :
    1 / ((a + b + c) * (a * b * c)) =
      chainFactor 2 a ![a + b, a + b + c] - chainFactor 2 a ![a + b, c]
        - chainFactor 2 c ![c + b, a] := by
  unfold chainFactor
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have h1 : a + b ≠ 0 := by positivity
  have h2 : c + b ≠ 0 := by positivity
  have h3 : a + b + c ≠ 0 := by positivity
  have h4 : a - c ≠ 0 := sub_ne_zero.2 hac
  have h5 : c - a ≠ 0 := sub_ne_zero.2 hac.symm
  have h6 : a - (a + b) ≠ 0 := by linarith
  have h7 : a - (a + b + c) ≠ 0 := by linarith
  have h8 : c - (c + b) ≠ 0 := by linarith
  have hb' : b ≠ 0 := hb.ne'
  have hc' : c ≠ 0 := hc.ne'
  have ha' : a ≠ 0 := ha.ne'
  simp only [zpow_zero, show ((2 : ℕ) : ℤ) - 2 = 0 by norm_num]
  field_simp
  ring

end MaxCaterpillar.TR
