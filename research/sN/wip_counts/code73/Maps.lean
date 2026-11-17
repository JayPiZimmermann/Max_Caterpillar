import research.sN.wip_counts.code73.Path

/-! # Base-only input maps

For `l ≥ 0`, `ν > 0` the input map
`x ↦ (l x0 + (l' - l) x1 + μ x3, l' x1 + μ x3, ν x2, ν x3)` multiplies the base target
`max(x2,x3)` by `ν`, sends `x0 - x1` to `l (x0 - x1)`, `x2 - x3` to `ν (x2 - x3)`, the code
rows to the code `U [[l', μ], [0, ν]]` and the seventh row to `mR r ...`. Hence it preserves
the base identity (`baseId_map`) and gives paths of exact `p7` networks (`qc_map`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipCode73

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber BigOperators

lemma bf_expand (U : Code) (r : Point 4) (g : Fin 7 → ℝ) (x : Point 4) :
    bf U r g x = g 0 * relu (x 0 - x 1) + g 1 * relu (x 2 - x 3) + g 2 * relu (cl U 0 x) +
      g 3 * relu (-cl U 0 x) + g 4 * relu (cl U 1 x) + g 5 * relu (-cl U 1 x) +
      g 6 * relu (lin r x) := by
  unfold bf
  rw [sum7]
  rfl

lemma lin4 (r x : Point 4) : lin r x = r 0 * x 0 + r 1 * x 1 + r 2 * x 2 + r 3 * x 3 := by
  unfold lin
  rw [Fin.sum_univ_four]

lemma relu_mul_nonneg {c : ℝ} (hc : 0 ≤ c) (u : ℝ) : relu (c * u) = c * relu u := by
  rcases eq_or_lt_of_le hc with h | h
  · subst h
    simp [relu]
  · exact relu_mul_pos h u

/-! ## Clamping -/

noncomputable def clamp (t : ℝ) : ℝ := max 0 (min t 1)

lemma continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_id.min continuous_const)

lemma clamp_nonneg (t : ℝ) : 0 ≤ clamp t := le_max_left _ _

lemma clamp_le_one (t : ℝ) : clamp t ≤ 1 := max_le zero_le_one (min_le_right _ _)

lemma clamp_zero : clamp 0 = 0 := by simp [clamp]

lemma clamp_one : clamp 1 = 1 := by simp [clamp]

/-- Path lemma with endpoint identifications. -/
theorem qc_path' (Uf : ℝ → Code) (rf : ℝ → Point 4) (gf hf : ℝ → Fin 7 → ℝ)
    (hU : Continuous Uf) (hr : Continuous rf) (hg : Continuous gf) (hh : Continuous hf)
    (hdet : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → cdet (Uf t) ≠ 0)
    (hb : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → BaseId (Uf t) (rf t) (gf t) (hf t))
    {U0 U1 : Code} {r0 r1 : Point 4} {g0 g1 h0 h1 : Fin 7 → ℝ}
    (eU0 : Uf 0 = U0) (er0 : rf 0 = r0) (eg0 : gf 0 = g0) (eh0 : hf 0 = h0)
    (eU1 : Uf 1 = U1) (er1 : rf 1 = r1) (eg1 : gf 1 = g1) (eh1 : hf 1 = h1)
    {α0 β0 α1 β1 : ℝ} (hd0 : Dual U0 α0 β0) (hd1 : Dual U1 α1 β1)
    (hb0 : BaseId U0 r0 g0 h0) (hb1 : BaseId U1 r1 g1 h1) :
    qc (P U0 α0 β0 r0 g0 h0 hd0 hb0) = qc (P U1 α1 β1 r1 g1 h1 hd1 hb1) := by
  subst eU0 er0 eg0 eh0 eU1 er1 eg1 eh1
  exact qc_path Uf rf gf hf hU hr hg hh hdet hb hd0 hd1 hb0 hb1

/-! ## The maps -/

def mX (l l' μ ν : ℝ) (x : Point 4) : Point 4 :=
  ![l * x 0 + (l' - l) * x 1 + μ * x 3, l' * x 1 + μ * x 3, ν * x 2, ν * x 3]

def mU (U : Code) (l' μ ν : ℝ) : Code :=
  ![![l' * U 0 0, μ * U 0 0 + ν * U 0 1], ![l' * U 1 0, μ * U 1 0 + ν * U 1 1]]

def mR (r : Point 4) (l l' μ ν : ℝ) : Point 4 :=
  ![l * r 0, (l' - l) * r 0 + l' * r 1, ν * r 2, μ * r 0 + μ * r 1 + ν * r 3]

noncomputable def mG (g : Fin 7 → ℝ) (l ν : ℝ) : Fin 7 → ℝ :=
  ![l * g 0 / ν, g 1, g 2 / ν, g 3 / ν, g 4 / ν, g 5 / ν, g 6 / ν]

lemma cdet_mU (U : Code) (l' μ ν : ℝ) : cdet (mU U l' μ ν) = l' * ν * cdet U := by
  show l' * U 0 0 * (μ * U 1 0 + ν * U 1 1) - (μ * U 0 0 + ν * U 0 1) * (l' * U 1 0) =
    l' * ν * (U 0 0 * U 1 1 - U 0 1 * U 1 0)
  ring

lemma bf_mX (U : Code) (r : Point 4) (g : Fin 7 → ℝ) {l ν : ℝ} (hl : 0 ≤ l) (hν : 0 < ν)
    (l' μ : ℝ) (x : Point 4) :
    bf U r g (mX l l' μ ν x) = ν * bf (mU U l' μ ν) (mR r l l' μ ν) (mG g l ν) x := by
  rw [bf_expand, bf_expand]
  have e0 : (mX l l' μ ν x) 0 - (mX l l' μ ν x) 1 = l * (x 0 - x 1) := by
    show l * x 0 + (l' - l) * x 1 + μ * x 3 - (l' * x 1 + μ * x 3) = l * (x 0 - x 1)
    ring
  have e1 : (mX l l' μ ν x) 2 - (mX l l' μ ν x) 3 = ν * (x 2 - x 3) := by
    show ν * x 2 - ν * x 3 = ν * (x 2 - x 3)
    ring
  have c0 : cl U 0 (mX l l' μ ν x) = cl (mU U l' μ ν) 0 x := by
    show U 0 0 * (l' * x 1 + μ * x 3) + U 0 1 * (ν * x 3) =
      l' * U 0 0 * x 1 + (μ * U 0 0 + ν * U 0 1) * x 3
    ring
  have c1 : cl U 1 (mX l l' μ ν x) = cl (mU U l' μ ν) 1 x := by
    show U 1 0 * (l' * x 1 + μ * x 3) + U 1 1 * (ν * x 3) =
      l' * U 1 0 * x 1 + (μ * U 1 0 + ν * U 1 1) * x 3
    ring
  have c6 : lin r (mX l l' μ ν x) = lin (mR r l l' μ ν) x := by
    rw [lin4, lin4]
    show r 0 * (l * x 0 + (l' - l) * x 1 + μ * x 3) + r 1 * (l' * x 1 + μ * x 3) +
        r 2 * (ν * x 2) + r 3 * (ν * x 3) =
      l * r 0 * x 0 + ((l' - l) * r 0 + l' * r 1) * x 1 + ν * r 2 * x 2 +
        (μ * r 0 + μ * r 1 + ν * r 3) * x 3
    ring
  rw [e0, e1, c0, c1, c6, relu_mul_nonneg hl, relu_mul_nonneg hν.le]
  show _ = ν * (l * g 0 / ν * relu (x 0 - x 1) + g 1 * relu (x 2 - x 3) +
    g 2 / ν * relu (cl (mU U l' μ ν) 0 x) + g 3 / ν * relu (-cl (mU U l' μ ν) 0 x) +
    g 4 / ν * relu (cl (mU U l' μ ν) 1 x) + g 5 / ν * relu (-cl (mU U l' μ ν) 1 x) +
    g 6 / ν * relu (lin (mR r l l' μ ν) x))
  field_simp
  ring

theorem baseId_map {U : Code} {r : Point 4} {g h : Fin 7 → ℝ} (hb : BaseId U r g h)
    {l ν : ℝ} (hl : 0 ≤ l) (hν : 0 < ν) (l' μ : ℝ) :
    BaseId (mU U l' μ ν) (mR r l l' μ ν) (mG g l ν) (mG h l ν) := by
  intro x
  have e := hb (mX l l' μ ν x)
  rw [bf_mX U r g hl hν, bf_mX U r h hl hν, relu_mul_pos hν, relu_mul_pos hν] at e
  have hm : max ((mX l l' μ ν x) 2) ((mX l l' μ ν x) 3) = ν * max (x 2) (x 3) := by
    show max (ν * x 2) (ν * x 3) = ν * max (x 2) (x 3)
    rw [mul_max_of_nonneg _ _ hν.le]
  rw [hm] at e
  have e' : ν * (relu (bf (mU U l' μ ν) (mR r l l' μ ν) (mG g l ν) x) -
      relu (bf (mU U l' μ ν) (mR r l l' μ ν) (mG h l ν) x)) = ν * max (x 2) (x 3) := by
    rw [mul_sub]
    exact e
  exact mul_left_cancel₀ hν.ne' e'

lemma mU_one (U : Code) : mU U 1 0 1 = U := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mU]

lemma mR_one (r : Point 4) : mR r 1 1 0 1 = r := by
  funext i
  fin_cases i <;> simp [mR] <;> rfl

lemma mG_one (g : Fin 7 → ℝ) : mG g 1 1 = g := by
  funext i
  fin_cases i <;> simp [mG] <;> rfl

/-- **Base-only maps give paths.** -/
theorem qc_map {U : Code} {α β : ℝ} {r : Point 4} {g h : Fin 7 → ℝ} (hd : Dual U α β)
    (hb : BaseId U r g h) (hdet : cdet U ≠ 0) {l l' μ ν : ℝ} (hl : 0 ≤ l) (hl' : 0 < l')
    (hν : 0 < ν) {α' β' : ℝ} (hd' : Dual (mU U l' μ ν) α' β')
    (hb' : BaseId (mU U l' μ ν) (mR r l l' μ ν) (mG g l ν) (mG h l ν)) :
    qc (P U α β r g h hd hb) =
      qc (P (mU U l' μ ν) α' β' (mR r l l' μ ν) (mG g l ν) (mG h l ν) hd' hb') := by
  let L : ℝ → ℝ := fun t => 1 - clamp t + clamp t * l
  let L' : ℝ → ℝ := fun t => 1 - clamp t + clamp t * l'
  let M : ℝ → ℝ := fun t => clamp t * μ
  let Nn : ℝ → ℝ := fun t => 1 - clamp t + clamp t * ν
  have hLc : Continuous L :=
    (continuous_const.sub continuous_clamp).add (continuous_clamp.mul continuous_const)
  have hL'c : Continuous L' :=
    (continuous_const.sub continuous_clamp).add (continuous_clamp.mul continuous_const)
  have hMc : Continuous M := continuous_clamp.mul continuous_const
  have hNc : Continuous Nn :=
    (continuous_const.sub continuous_clamp).add (continuous_clamp.mul continuous_const)
  have hLn : ∀ t, 0 ≤ L t := by
    intro t
    have := clamp_nonneg t
    have := clamp_le_one t
    show 0 ≤ 1 - clamp t + clamp t * l
    nlinarith
  have hL'p : ∀ t, 0 < L' t := by
    intro t
    have h0 := clamp_nonneg t
    have h1 := clamp_le_one t
    show 0 < 1 - clamp t + clamp t * l'
    rcases eq_or_lt_of_le h1 with e | e
    · rw [e]; linarith
    · nlinarith
  have hNp : ∀ t, 0 < Nn t := by
    intro t
    have h0 := clamp_nonneg t
    have h1 := clamp_le_one t
    show 0 < 1 - clamp t + clamp t * ν
    rcases eq_or_lt_of_le h1 with e | e
    · rw [e]; linarith
    · nlinarith
  have hNne : ∀ t, Nn t ≠ 0 := fun t => (hNp t).ne'
  have hUc : Continuous (fun t => mU U (L' t) (M t) (Nn t)) := by
    show Continuous (fun t => (![![L' t * U 0 0, M t * U 0 0 + Nn t * U 0 1],
      ![L' t * U 1 0, M t * U 1 0 + Nn t * U 1 1]] : Code))
    exact cont_v2 (cont_v2 (hL'c.mul continuous_const)
      ((hMc.mul continuous_const).add (hNc.mul continuous_const)))
      (cont_v2 (hL'c.mul continuous_const)
      ((hMc.mul continuous_const).add (hNc.mul continuous_const)))
  have hrc : Continuous (fun t => mR r (L t) (L' t) (M t) (Nn t)) := by
    show Continuous (fun t => (![L t * r 0, (L' t - L t) * r 0 + L' t * r 1, Nn t * r 2,
      M t * r 0 + M t * r 1 + Nn t * r 3] : Point 4))
    exact cont_v4 (hLc.mul continuous_const)
      (((hL'c.sub hLc).mul continuous_const).add (hL'c.mul continuous_const))
      (hNc.mul continuous_const)
      (((hMc.mul continuous_const).add (hMc.mul continuous_const)).add
        (hNc.mul continuous_const))
  have hgc : ∀ v : Fin 7 → ℝ, Continuous (fun t => mG v (L t) (Nn t)) := by
    intro v
    show Continuous (fun t => (![L t * v 0 / Nn t, v 1, v 2 / Nn t, v 3 / Nn t, v 4 / Nn t,
      v 5 / Nn t, v 6 / Nn t] : Fin 7 → ℝ))
    exact cont_v7 ((hLc.mul continuous_const).div hNc hNne) continuous_const
      (continuous_const.div hNc hNne) (continuous_const.div hNc hNne)
      (continuous_const.div hNc hNne) (continuous_const.div hNc hNne)
      (continuous_const.div hNc hNne)
  have e0 : clamp 0 = 0 := clamp_zero
  have e1 : clamp 1 = 1 := clamp_one
  have hL0 : L 0 = 1 := by show 1 - clamp 0 + clamp 0 * l = 1; rw [e0]; ring
  have hL'0 : L' 0 = 1 := by show 1 - clamp 0 + clamp 0 * l' = 1; rw [e0]; ring
  have hM0 : M 0 = 0 := by show clamp 0 * μ = 0; rw [e0]; ring
  have hN0 : Nn 0 = 1 := by show 1 - clamp 0 + clamp 0 * ν = 1; rw [e0]; ring
  have hL1 : L 1 = l := by show 1 - clamp 1 + clamp 1 * l = l; rw [e1]; ring
  have hL'1 : L' 1 = l' := by show 1 - clamp 1 + clamp 1 * l' = l'; rw [e1]; ring
  have hM1 : M 1 = μ := by show clamp 1 * μ = μ; rw [e1]; ring
  have hN1 : Nn 1 = ν := by show 1 - clamp 1 + clamp 1 * ν = ν; rw [e1]; ring
  refine qc_path' (fun t => mU U (L' t) (M t) (Nn t)) (fun t => mR r (L t) (L' t) (M t) (Nn t))
    (fun t => mG g (L t) (Nn t)) (fun t => mG h (L t) (Nn t)) hUc hrc (hgc g) (hgc h)
    (fun t _ _ => by rw [cdet_mU]; exact mul_ne_zero (mul_ne_zero (hL'p t).ne' (hNne t)) hdet)
    (fun t _ _ => baseId_map hb (hLn t) (hNp t) (L' t) (M t)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd hd' hb hb'
  · show mU U (L' 0) (M 0) (Nn 0) = U
    rw [hL'0, hM0, hN0, mU_one]
  · show mR r (L 0) (L' 0) (M 0) (Nn 0) = r
    rw [hL0, hL'0, hM0, hN0, mR_one]
  · show mG g (L 0) (Nn 0) = g
    rw [hL0, hN0, mG_one]
  · show mG h (L 0) (Nn 0) = h
    rw [hL0, hN0, mG_one]
  · show mU U (L' 1) (M 1) (Nn 1) = mU U l' μ ν
    rw [hL'1, hM1, hN1]
  · show mR r (L 1) (L' 1) (M 1) (Nn 1) = mR r l l' μ ν
    rw [hL1, hL'1, hM1, hN1]
  · show mG g (L 1) (Nn 1) = mG g l ν
    rw [hL1, hN1]
  · show mG h (L 1) (Nn 1) = mG h l ν
    rw [hL1, hN1]

end MaxCaterpillar.Fiber.WipCode73
