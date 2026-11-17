import research.sN.wip_counts.z5.CompK

/-! # z5 / Rot: rotating the comparison neuron

`rot_component` : let the rows in `Z` be multiples `κⱼ ν` of one vector, read only by `c`, with
`Σ_Z W_c σ(κ) = K ≠ 0` and `Σ_Z W_c σ(-κ) = -K`; let `jp`, `jm` be rows `lp d`, `lm d` with
`lp > 0 > lm`. Rotating `ν` towards `d` and moving the `c`-weight of `jm` onto `jp` keeps the
network function; at the end `c` no longer reads `jm`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators Classical MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 MaxCaterpillar.Fiber.WipNormal73z2

/-- The rotation. -/
noncomputable def rotN (N : ZNet 4 7 3) (c : Fin 3) (d : Point 4) (Z : Finset (Fin 7))
    (κ : Fin 7 → ℝ) (jp jm : Fin 7) (lp lm K t : ℝ) : ZNet 4 7 3 :=
  ⟨fun j => if j ∈ Z then N.A j - (t * (N.W c jm * (-lm) / K) * κ j) • d else N.A j,
   fun k j => if k = c then
     (if j = jm then (1 - t) * N.W c jm else
       if j = jp then N.W c jp + t * (N.W c jm * (-lm) / lp) else N.W c j) else N.W k j,
   N.d⟩

/-- The hypotheses of the rotation. -/
structure RotData (N : ZNet 4 7 3) (c : Fin 3) (d ν : Point 4) (Z : Finset (Fin 7))
    (κ : Fin 7 → ℝ) (jp jm : Fin 7) (lp lm K : ℝ) : Prop where
  hZ : ∀ j ∈ Z, N.A j = κ j • ν
  hZb : ∀ k, k ≠ c → ∀ j ∈ Z, N.W k j = 0
  hK : ∑ j in Z, N.W c j * relu (κ j) = K
  hK' : ∑ j in Z, N.W c j * relu (-κ j) = -K
  hK0 : K ≠ 0
  hpZ : jp ∉ Z
  hmZ : jm ∉ Z
  hpm : jp ≠ jm
  hAp : N.A jp = lp • d
  hAm : N.A jm = lm • d
  hlp : 0 < lp
  hlm : lm < 0

section Rot

variable {N : ZNet 4 7 3} {c : Fin 3} {d ν : Point 4} {Z : Finset (Fin 7)} {κ : Fin 7 → ℝ}
  {jp jm : Fin 7} {lp lm K : ℝ}

lemma rot_preact_other (R : RotData N c d ν Z κ jp jm lp lm K) (t : ℝ) (k : Fin 3) (hk : k ≠ c)
    (x : Point 4) :
    preact (rotN N c d Z κ jp jm lp lm K t) k x = preact N k x := by
  unfold preact
  refine Finset.sum_congr rfl fun j _ => ?_
  show (if k = c then _ else N.W k j) *
    relu (lin (if j ∈ Z then N.A j - (t * (N.W c jm * (-lm) / K) * κ j) • d else N.A j) x) = _
  rw [if_neg hk]
  by_cases hj : j ∈ Z
  · rw [R.hZb k hk j hj, zero_mul, zero_mul]
  · rw [if_neg hj]

lemma rot_preact_c (R : RotData N c d ν Z κ jp jm lp lm K) (t : ℝ) (x : Point 4) :
    preact (rotN N c d Z κ jp jm lp lm K t) c x = preact N c x := by
  unfold preact
  obtain ⟨z, hz⟩ : ∃ z, z = lin ν x := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = lin d x := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = N.W c jm * (-lm) / K := ⟨_, rfl⟩
  have key : ∀ j, (rotN N c d Z κ jp jm lp lm K t).W c j *
      relu (lin ((rotN N c d Z κ jp jm lp lm K t).A j) x) =
      N.W c j * relu (lin (N.A j) x) +
      ((if j ∈ Z then N.W c j * (relu (κ j * (z - t * τ * δ)) - relu (κ j * z)) else 0) +
       ((if j = jp then t * (N.W c jm * (-lm) / lp) * relu (lp * δ) else 0) +
        (if j = jm then -(t * N.W c jm * relu (lm * δ)) else 0))) := by
    intro j
    show (if c = c then (if j = jm then (1 - t) * N.W c jm else
        if j = jp then N.W c jp + t * (N.W c jm * (-lm) / lp) else N.W c j) else N.W c j) *
      relu (lin (if j ∈ Z then N.A j - (t * (N.W c jm * (-lm) / K) * κ j) • d else N.A j) x) = _
    rw [if_pos rfl]
    by_cases hj : j ∈ Z
    · have hjp : j ≠ jp := fun e => R.hpZ (e ▸ hj)
      have hjm : j ≠ jm := fun e => R.hmZ (e ▸ hj)
      rw [if_neg hjm, if_neg hjp, if_pos hj, if_pos hj, if_neg hjp, if_neg hjm, R.hZ j hj,
        lin_sub_left', lin_smul_left, lin_smul_left, ← hz, ← hδ, ← hτ]
      have e : κ j * z - t * τ * κ j * δ = κ j * (z - t * τ * δ) := by ring
      rw [e]
      ring
    · rw [if_neg hj, if_neg hj, zero_add]
      by_cases hjm : j = jm
      · subst hjm
        rw [if_pos rfl, if_neg (Ne.symm R.hpm), if_pos rfl, R.hAm, lin_smul_left, ← hδ]
        ring
      · by_cases hjp : j = jp
        · subst hjp
          rw [if_neg hjm, if_pos rfl, if_pos rfl, if_neg hjm, R.hAp, lin_smul_left, ← hδ]
          ring
        · rw [if_neg hjm, if_neg hjp, if_neg hjp, if_neg hjm]
          ring
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ jp, Finset.sum_ite_eq' Finset.univ jm,
    if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
  have hsum : ∑ j, (if j ∈ Z then N.W c j * (relu (κ j * (z - t * τ * δ)) - relu (κ j * z))
      else 0) = K * ((z - t * τ * δ) - z) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have e : ∀ j ∈ Z, N.W c j * (relu (κ j * (z - t * τ * δ)) - relu (κ j * z)) =
        N.W c j * relu (κ j) * (relu (z - t * τ * δ) - relu z) +
        N.W c j * relu (-κ j) * (relu (-(z - t * τ * δ)) - relu (-z)) := by
      intro j _
      rw [relu_mul_decomp', relu_mul_decomp' (κ j) z]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, R.hK,
      R.hK']
    have r1 := relu_sub_relu_neg (z - t * τ * δ)
    have r2 := relu_sub_relu_neg z
    linear_combination K * r1 - K * r2
  rw [hsum]
  have hp : relu (lp * δ) = lp * relu δ := relu_mul_pos R.hlp δ
  have hm : relu (lm * δ) = -lm * relu (-δ) := by
    rw [show lm * δ = -lm * -δ by ring, relu_mul_pos (by linarith [R.hlm])]
  have hK0 := R.hK0
  have hlp0 := R.hlp.ne'
  rw [hp, hm, hτ]
  have r3 := relu_sub_relu_neg δ
  field_simp
  linear_combination (-(t * N.W c jm * lm * lp * K)) * r3

lemma rot_eval (R : RotData N c d ν Z κ jp jm lp lm K) (t : ℝ) (x : Point 4) :
    (rotN N c d Z κ jp jm lp lm K t).eval x = N.eval x := by
  rw [eval_eq_preact, eval_eq_preact]
  refine Finset.sum_congr rfl fun k _ => ?_
  show N.d k * relu (preact (rotN N c d Z κ jp jm lp lm K t) k x) = N.d k * relu (preact N k x)
  by_cases hk : k = c
  · subst hk
    rw [rot_preact_c R t x]
  · rw [rot_preact_other R t k hk x]

lemma rot_zero : rotN N c d Z κ jp jm lp lm K 0 = N := by
  rcases N with ⟨A, W, dd⟩
  unfold rotN
  congr 1
  · funext j
    split_ifs <;> simp
  · funext k j
    split_ifs with h1 h2 h3
    · subst h1 h2; ring
    · subst h1 h3; ring
    · subst h1; rfl
    · rfl

/-- **The rotation path.** -/
theorem rot_component (R : RotData N c d ν Z κ jp jm lp lm K) (hex : ∀ x, N.eval x = Maximum 4 x) :
    (ConnectedComponents.mk (quotientMk (zfib N hex)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (zfib (rotN N c d Z κ jp jm lp lm K 1)
        (fun x => (rot_eval R 1 x).trans (hex x)))) := by
  have hex' : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x, (rotN N c d Z κ jp jm lp lm K t).eval x =
      Maximum 4 x := fun t _ _ x =>
    (rot_eval R t x).trans (hex x)
  have hp := zpath (fun t => rotN N c d Z κ jp jm lp lm K t) ?_ ?_ continuous_const hex'
  · rw [zfib_congr (rot_zero (N := N) (c := c) (d := d) (Z := Z) (κ := κ) (jp := jp) (jm := jm)
      (lp := lp) (lm := lm) (K := K)).symm hex (hex' 0 le_rfl zero_le_one)]
    exact hp
  · refine continuous_pi fun j => ?_
    show Continuous fun t : ℝ =>
      (if j ∈ Z then N.A j - (t * (N.W c jm * (-lm) / K) * κ j) • d else N.A j)
    split_ifs
    · exact continuous_const.sub
        (((continuous_id.mul continuous_const).mul continuous_const).smul continuous_const)
    · exact continuous_const
  · refine continuous_pi fun k => continuous_pi fun j => ?_
    show Continuous fun t : ℝ => (if k = c then
     (if j = jm then (1 - t) * N.W c jm else
       if j = jp then N.W c jp + t * (N.W c jm * (-lm) / lp) else N.W c j) else N.W k j)
    split_ifs
    · exact (continuous_const.sub continuous_id).mul continuous_const
    · exact continuous_const.add (continuous_id.mul continuous_const)
    · exact continuous_const
    · exact continuous_const

lemma rot_one_W : (rotN N c d Z κ jp jm lp lm K 1).W c jm = 0 := by
  show (if c = c then (if jm = jm then (1 - 1) * N.W c jm else _) else _) = 0
  rw [if_pos rfl, if_pos rfl]
  ring

lemma rot_W_other (t : ℝ) (k : Fin 3) (hk : k ≠ c) (j : Fin 7) :
    (rotN N c d Z κ jp jm lp lm K t).W k j = N.W k j := by
  show (if k = c then _ else N.W k j) = N.W k j
  rw [if_neg hk]

lemma rot_W_c (t : ℝ) (j : Fin 7) (hjp : j ≠ jp) (hjm : j ≠ jm) :
    (rotN N c d Z κ jp jm lp lm K t).W c j = N.W c j := by
  show (if c = c then (if j = jm then _ else if j = jp then _ else N.W c j) else _) = N.W c j
  rw [if_pos rfl, if_neg hjm, if_neg hjp]

lemma rot_A (t : ℝ) (j : Fin 7) (hj : j ∉ Z) : (rotN N c d Z κ jp jm lp lm K t).A j = N.A j := by
  show (if j ∈ Z then _ else N.A j) = N.A j
  rw [if_neg hj]

lemma rot_d (t : ℝ) : (rotN N c d Z κ jp jm lp lm K t).d = N.d := rfl

end Rot

end MaxCaterpillar.Fiber.WipZ5
