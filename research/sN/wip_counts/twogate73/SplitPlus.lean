import research.sN.wip_counts.twogate73.MainB

/-! # twogate73 / SplitPlus: the split comparator at `+∞` has pure forms

Step `b2c_split_plus`. Main case `|κ| > 1` of `MainCase` (`C2Main.lean`):
`d_c Gp_c = Expn κ γ`, `|d_m| Gp_m = Expn κ' γ'`, `|κ'| = |κ| - 1`, both `γ` and `γ'` vanishing
at the vertices of a free cross wall `(c', d', a', b')`. Then `γ = γ' = 0`:
`d_c Gp_c = κ (A - B)` and `|d_m| Gp_m = κ' (A - B)`.

Hand proof (differs from the route sketched in `HANDOFF.md`, which misses the case
`d_c Gp_c = κ (x_a' - x_b')`, linear, where the zero set of `Gp_c` is symmetric under `x ↦ -x`).
Write `C = d_c Gp_c`, `M = -d_m Gp_m` and coordinates `(α, β, γ, ε)` at `(c', a', d', b')`. By
`expn_ct`, with `W = max(α, β) - max(γ, ε)`,
`C = κ W + h₁ σ(α - β) + h₂ σ(γ - ε)`, `M = κ' W + g₁ σ(α - β) + g₂ σ(γ - ε)`, and the `+∞`
identity reads `max = d_n Gp_n - σ(M) + σ(C)`. Take the top tie `y = (-1, 0, 0, -1)`
(`x_a' = x_d' = 0` on top) and `w = δ e_d'`. Near `y`: `max(y ± w) = 0, δ`,
`C(y + t e_d') = h₂ + (h₂ - κ) t`, `M(y + t e_d') = g₂ + (g₂ - κ') t`. Near `-y = (1, 0, 0, 1)`
nothing depends on `x_d'` (`C = h₁`, `M = g₁`, `max = 1`). By `Gp_even` the second differences
of `d_n Gp_n` at `y` and `-y` agree, so
`δ + |κ'| δ [g₂ = 0] - |κ| δ [h₂ = 0] = 0`, which with `|κ| > 1` forces `h₂ = g₂ = 0`
(`core_split`; the relation `|κ'| = |κ| - 1` is not needed, it is the consistency of the
remaining case `h₂ = g₂ = 0`). The relabelling `(c', a', d', b') ↦ (d', b', c', a')`,
`κ ↦ -κ`, `κ' ↦ -κ'` gives `h₁ = g₁ = 0`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)

variable {h₁ : ℕ}

/-! ## Second differences of `σ` along a line -/

/-- The second difference of `t ↦ σ(P + k t)` at `t = 0`: `|k| δ` if `P = 0`, and `0` for small
`δ` if `P ≠ 0`. -/
lemma sd_relu (P k : ℝ) : ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ : ℝ, 0 < δ → δ < δ0 →
    relu (P + k * δ) + relu (P + k * -δ) - 2 * relu (P + k * 0) =
      if P = 0 then |k| * δ else 0 := by
  by_cases hP : P = 0
  · refine ⟨1, one_pos, fun δ hδ _ => ?_⟩
    rw [if_pos hP, hP, mul_zero, zero_add, zero_add, zero_add, relu_of_nonneg (le_refl (0 : ℝ)),
      mul_neg, relu_add_relu_neg', abs_mul, abs_of_pos hδ]
    ring
  · have hPp : 0 < |P| := abs_pos.2 hP
    have hk1 : 0 < |k| + 1 := by have := abs_nonneg k; linarith
    refine ⟨|P| / (|k| + 1), div_pos hPp hk1, fun δ hδ hδ0 => ?_⟩
    rw [if_neg hP, mul_zero, add_zero, mul_neg, ← sub_eq_add_neg]
    apply relu2_zero
    have h1 : (|k| + 1) * δ < |P| := by
      rw [lt_div_iff hk1] at hδ0
      rw [mul_comm]
      exact hδ0
    rw [abs_mul, abs_of_pos hδ]
    linarith only [h1, hδ]

/-! ## Evaluations at the test points -/

lemma ev_y (k g1 g2 t : ℝ) (ht : -1 ≤ t) :
    k * (max (-1 : ℝ) 0 - max t (-1)) + g1 * relu (-1 - 0) + g2 * relu (t - -1) =
      g2 + (g2 - k) * t := by
  rw [max_eq_right (by norm_num : (-1 : ℝ) ≤ 0), max_eq_left ht,
    relu_of_nonpos (by norm_num : (-1 : ℝ) - 0 ≤ 0), relu_of_nonneg (by linarith only [ht])]
  ring

lemma ev_my (k g1 g2 t : ℝ) (ht : t ≤ 1) :
    k * (max (1 : ℝ) 0 - max t 1) + g1 * relu (1 - 0) + g2 * relu (t - 1) = g1 := by
  rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1), max_eq_right ht,
    relu_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 0), relu_of_nonpos (by linarith only [ht])]
  ring

lemma mx_y (t : ℝ) (ht : -1 ≤ t) : max (max (-1 : ℝ) 0) (max t (-1)) = max 0 t := by
  rw [max_eq_right (by norm_num : (-1 : ℝ) ≤ 0), max_eq_left ht]

lemma mx_my (t : ℝ) (ht : t ≤ 1) : max (max (1 : ℝ) 0) (max t 1) = 1 := by
  rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1), max_eq_right ht, max_self]

/-! ## The core computation -/

/-- **Core of the split comparator.** Abstract form: in an identity
`max = d_n G_n + d_m σ(G_m) + d_c σ(G_c)` with `G_n` of even second differences,
`d_c G_c = κ W + h₁ σ(x_c' - x_a') + h₂ σ(x_d' - x_b')` and
`-d_m G_m = κ' W + g₁ σ(x_c' - x_a') + g₂ σ(x_d' - x_b')`, `W = max(x_c',x_a') - max(x_d',x_b')`,
`1 < |κ|` (no condition on `κ'`), the coefficients `h₂` and `g₂` vanish. Test: the top tie
`x_a' = x_d' = 0 > x_c' = x_b' = -1` and the direction `e_d'`. -/
theorem core_split {c' a' d' b' : Fin 4} (hca : c' ≠ a') (hcd : c' ≠ d') (hcb : c' ≠ b')
    (had : a' ≠ d') (hab : a' ≠ b') (hdb : d' ≠ b')
    (Gn Gm Gc : Point 4 → ℝ) (dn dm dc κ κ' g1 g2 h1 h2 : ℝ)
    (hdm : dm < 0) (hdc : 0 < dc) (hκ : 1 < |κ|)
    (hid : ∀ x : Point 4, max (max (x c') (x a')) (max (x d') (x b')) =
      dn * Gn x + dm * relu (Gm x) + dc * relu (Gc x))
    (hev : ∀ y w : Point 4,
      Gn (y + w) + Gn (y - w) - 2 * Gn y = Gn (-y + w) + Gn (-y - w) - 2 * Gn (-y))
    (hm : ∀ x : Point 4, -dm * Gm x = κ' * (max (x c') (x a') - max (x d') (x b')) +
      g1 * relu (x c' - x a') + g2 * relu (x d' - x b'))
    (hc : ∀ x : Point 4, dc * Gc x = κ * (max (x c') (x a') - max (x d') (x b')) +
      h1 * relu (x c' - x a') + h2 * relu (x d' - x b')) : h2 = 0 ∧ g2 = 0 := by
  -- the identity with explicit gates, at the points `pt4 c' a' d' α β γ ε`
  have hE : ∀ α β γ ε : ℝ, max (max α β) (max γ ε) =
      dn * Gn (pt4 c' a' d' α β γ ε) -
        relu (κ' * (max α β - max γ ε) + g1 * relu (α - β) + g2 * relu (γ - ε)) +
        relu (κ * (max α β - max γ ε) + h1 * relu (α - β) + h2 * relu (γ - ε)) := by
    intro α β γ ε
    have ptc : pt4 c' a' d' α β γ ε c' = α := by simp [pt4]
    have pta : pt4 c' a' d' α β γ ε a' = β := by simp [pt4, hca.symm]
    have ptd : pt4 c' a' d' α β γ ε d' = γ := by simp [pt4, hcd.symm, had.symm]
    have ptb : pt4 c' a' d' α β γ ε b' = ε := by simp [pt4, hcb.symm, hab.symm, hdb.symm]
    have e := hid (pt4 c' a' d' α β γ ε)
    have em := hm (pt4 c' a' d' α β γ ε)
    have ec := hc (pt4 c' a' d' α β γ ε)
    rw [ptc, pta, ptd, ptb] at e em ec
    rw [e, ← em, ← ec, relu_mul_pos (neg_pos.2 hdm), relu_mul_pos hdc]
    ring
  -- small parameter
  obtain ⟨δh, hδh, Hh⟩ := sd_relu h2 (h2 - κ)
  obtain ⟨δg, hδg, Hg⟩ := sd_relu g2 (g2 - κ')
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min (min δh δg) 1 / 2 := ⟨_, rfl⟩
  have hmin : 0 < min (min δh δg) 1 := lt_min (lt_min hδh hδg) one_pos
  have hδ : 0 < δ := by rw [hδdef]; exact half_pos hmin
  have hδlt : δ < min (min δh δg) 1 := by rw [hδdef]; exact half_lt_self hmin
  have hδ1 : δ < 1 := lt_of_lt_of_le hδlt (min_le_right _ _)
  have hδh' : δ < δh := lt_of_lt_of_le hδlt ((min_le_left _ _).trans (min_le_left _ _))
  have hδg' : δ < δg := lt_of_lt_of_le hδlt ((min_le_left _ _).trans (min_le_right _ _))
  have SH := Hh δ hδ hδh'
  have SG := Hg δ hδ hδg'
  -- the test points
  have e1 : pt4 c' a' d' (-1) 0 0 (-1) + pt4 c' a' d' 0 0 δ 0 = pt4 c' a' d' (-1) 0 δ (-1) := by
    funext i; simp only [pt4, Pi.add_apply]; split_ifs <;> ring
  have e2 : pt4 c' a' d' (-1) 0 0 (-1) - pt4 c' a' d' 0 0 δ 0 =
      pt4 c' a' d' (-1) 0 (-δ) (-1) := by
    funext i; simp only [pt4, Pi.sub_apply]; split_ifs <;> ring
  have e4 : -pt4 c' a' d' (-1) 0 0 (-1) + pt4 c' a' d' 0 0 δ 0 = pt4 c' a' d' 1 0 δ 1 := by
    funext i; simp only [pt4, Pi.add_apply, Pi.neg_apply]; split_ifs <;> ring
  have e5 : -pt4 c' a' d' (-1) 0 0 (-1) - pt4 c' a' d' 0 0 δ 0 = pt4 c' a' d' 1 0 (-δ) 1 := by
    funext i; simp only [pt4, Pi.sub_apply, Pi.neg_apply]; split_ifs <;> ring
  have e6 : -pt4 c' a' d' (-1) 0 0 (-1) = pt4 c' a' d' 1 0 0 1 := by
    funext i; simp only [pt4, Pi.neg_apply]; split_ifs <;> ring
  have E := hev (pt4 c' a' d' (-1) 0 0 (-1)) (pt4 c' a' d' 0 0 δ 0)
  rw [e1, e2, e4, e5, e6] at E
  -- evaluations near `y = (-1, 0, 0, -1)`
  have I1 := hE (-1) 0 δ (-1)
  have I2 := hE (-1) 0 (-δ) (-1)
  have I3 := hE (-1) 0 0 (-1)
  rw [mx_y δ (by linarith only [hδ]), ev_y κ' g1 g2 δ (by linarith only [hδ]),
    ev_y κ h1 h2 δ (by linarith only [hδ])] at I1
  rw [mx_y (-δ) (by linarith only [hδ1]), ev_y κ' g1 g2 (-δ) (by linarith only [hδ1]),
    ev_y κ h1 h2 (-δ) (by linarith only [hδ1])] at I2
  rw [mx_y 0 (by norm_num), ev_y κ' g1 g2 0 (by norm_num), ev_y κ h1 h2 0 (by norm_num)] at I3
  rw [max_eq_right hδ.le] at I1
  rw [max_eq_left (by linarith only [hδ] : -δ ≤ 0)] at I2
  rw [max_self] at I3
  -- evaluations near `-y = (1, 0, 0, 1)`
  have J1 := hE 1 0 δ 1
  have J2 := hE 1 0 (-δ) 1
  have J3 := hE 1 0 0 1
  rw [mx_my δ hδ1.le, ev_my κ' g1 g2 δ hδ1.le, ev_my κ h1 h2 δ hδ1.le] at J1
  rw [mx_my (-δ) (by linarith only [hδ]), ev_my κ' g1 g2 (-δ) (by linarith only [hδ]),
    ev_my κ h1 h2 (-δ) (by linarith only [hδ])] at J2
  rw [mx_my 0 (by norm_num), ev_my κ' g1 g2 0 (by norm_num), ev_my κ h1 h2 0 (by norm_num)] at J3
  -- the second differences at `y` and `-y`
  have key : δ + (relu (g2 + (g2 - κ') * δ) + relu (g2 + (g2 - κ') * -δ) -
      2 * relu (g2 + (g2 - κ') * 0)) - (relu (h2 + (h2 - κ) * δ) + relu (h2 + (h2 - κ) * -δ) -
      2 * relu (h2 + (h2 - κ) * 0)) = 0 := by
    linear_combination I1 + I2 - 2 * I3 - J1 - J2 + 2 * J3 + dn * E
  rw [SH, SG] at key
  have hk0 : 0 < (|κ| - 1) * δ := mul_pos (by linarith only [hκ]) hδ
  have hk1 : 0 ≤ |κ'| * δ := mul_nonneg (abs_nonneg κ') hδ.le
  by_cases hh : h2 = 0 <;> by_cases hg : g2 = 0
  · exact ⟨hh, hg⟩
  · rw [if_pos hh, if_neg hg] at key
    have : |h2 - κ| = |κ| := by rw [hh, zero_sub, abs_neg]
    rw [this] at key
    exfalso
    linarith only [key, hk0]
  · rw [if_neg hh, if_pos hg] at key
    exfalso
    have : |g2 - κ'| = |κ'| := by rw [hg, zero_sub, abs_neg]
    rw [this] at key
    linarith only [key, hk1, hδ]
  · rw [if_neg hh, if_neg hg] at key
    exfalso
    linarith only [key, hδ]

/-! ## The step theorem -/

/-- **Split comparator at `+∞`: pure forms.** In the main case `|κ| > 1`
(`d_c Gp_c = Expn κ γ`, `|d_m| Gp_m = Expn κ' γ'`, `|κ'| = |κ| - 1`, `γ` and `γ'` vanishing at
the vertices of every free cross wall, some cross wall free), the `+∞` identity forces
`d_c Gp_c = κ (A - B)` and `|d_m| Gp_m = κ' (A - B)`. The hypothesis `hκ'` (the step's
interface) is not used. -/
theorem split_plus (nt : ZNet 4 h₁ 3) {n m c : Fin 3} {p q r s : Fin 4} (hpq : p ≠ q)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hdm : nt.d m < 0) (hdc : 0 < nt.d c)
    (hid : ∀ x : Point 4, Maximum 4 x =
      nt.d n * nt.Gp n x + nt.d m * relu (nt.Gp m x) + nt.d c * relu (nt.Gp c x))
    {κ κ' : ℝ} (hκ : 1 < |κ|) (hκ' : |κ'| = |κ| - 1)
    (hfree : ∃ c' d' a' b', CrossTuple p q r s c' d' a' b' ∧ FreePair nt a' b' c' d')
    (hcf : ∀ x : Point 4, nt.d c * nt.Gp c x =
      Expn p q r s κ (fun y => nt.d c * nt.Gp c (-unitVec y)) x)
    (hcv : ∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' → FreePair nt a' b' c' d' →
      nt.Gp c (-unitVec c') = 0 ∧ nt.Gp c (-unitVec d') = 0)
    (hmf : ∀ x : Point 4, -nt.d m * nt.Gp m x =
      Expn p q r s κ' (fun y => -nt.d m * nt.Gp m (-unitVec y)) x)
    (hmv : ∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' → FreePair nt a' b' c' d' →
      nt.Gp m (-unitVec c') = 0 ∧ nt.Gp m (-unitVec d') = 0) :
    (∀ x : Point 4, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s))) ∧
      (∀ x : Point 4, -nt.d m * nt.Gp m x = κ' * (max (x p) (x q) - max (x r) (x s))) := by
  obtain ⟨c', d', a', b', hct, hfp⟩ := hfree
  obtain ⟨hca, hcd, hcb, had, hab, hdb⟩ := crossTuple_ne hpq hpr hps hqr hqs hrs hct
  obtain ⟨hc1, hc2⟩ := hcv c' d' a' b' hct hfp
  obtain ⟨hm1, hm2⟩ := hmv c' d' a' b' hct hfp
  set γc : Fin 4 → ℝ := fun y => nt.d c * nt.Gp c (-unitVec y)
  set γm : Fin 4 → ℝ := fun y => -nt.d m * nt.Gp m (-unitVec y)
  have hγc1 : γc c' = 0 := by
    show nt.d c * nt.Gp c (-unitVec c') = 0
    rw [hc1, mul_zero]
  have hγc2 : γc d' = 0 := by
    show nt.d c * nt.Gp c (-unitVec d') = 0
    rw [hc2, mul_zero]
  have hγm1 : γm c' = 0 := by
    show -nt.d m * nt.Gp m (-unitVec c') = 0
    rw [hm1, mul_zero]
  have hγm2 : γm d' = 0 := by
    show -nt.d m * nt.Gp m (-unitVec d') = 0
    rw [hm2, mul_zero]
  have hcx : ∀ x : Point 4, nt.d c * nt.Gp c x =
      κ * (max (x c') (x a') - max (x d') (x b')) +
        γc a' * relu (x c' - x a') + γc b' * relu (x d' - x b') := fun x => by
    rw [hcf x, expn_ct hct κ γc hγc1 hγc2 x]
  have hmx : ∀ x : Point 4, -nt.d m * nt.Gp m x =
      κ' * (max (x c') (x a') - max (x d') (x b')) +
        γm a' * relu (x c' - x a') + γm b' * relu (x d' - x b') := fun x => by
    rw [hmf x, expn_ct hct κ' γm hγm1 hγm2 x]
  have hev : ∀ y w : Point 4, nt.Gp n (y + w) + nt.Gp n (y - w) - 2 * nt.Gp n y =
      nt.Gp n (-y + w) + nt.Gp n (-y - w) - 2 * nt.Gp n (-y) := fun y w => Gp_even nt n y w
  -- the coefficients at `b'`
  obtain ⟨hb1, hb2⟩ := core_split hca hcd hcb had hab hdb (nt.Gp n) (nt.Gp m) (nt.Gp c)
    (nt.d n) (nt.d m) (nt.d c) κ κ' (γm a') (γm b') (γc a') (γc b') hdm hdc hκ
    (fun x => by rw [← WipZ5.max4_pqrs c' a' d' b' hca hcd hcb had hab hdb x]; exact hid x)
    hev hmx hcx
  -- the coefficients at `a'` (relabel `(c', a', d', b') ↦ (d', b', c', a')`)
  obtain ⟨ha1, ha2⟩ := core_split hdb hcd.symm had.symm hcb.symm hab.symm hca
    (nt.Gp n) (nt.Gp m) (nt.Gp c) (nt.d n) (nt.d m) (nt.d c) (-κ) (-κ') (γm b') (γm a')
    (γc b') (γc a') hdm hdc (by rwa [abs_neg])
    (fun x => by
      rw [← WipZ5.max4_pqrs d' b' c' a' hdb hcd.symm had.symm hcb.symm hab.symm hca x]
      exact hid x)
    hev (fun x => by rw [hmx x]; ring) (fun x => by rw [hcx x]; ring)
  -- `W = A - B`
  have hW : ∀ x : Point 4, max (x c') (x a') - max (x d') (x b') =
      max (x p) (x q) - max (x r) (x s) := by
    intro x
    obtain ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := hct <;> rw [h1, h2, h3, h4]
    · rw [max_comm (x s) (x r)]
    · rw [max_comm (x q) (x p)]
    · rw [max_comm (x q) (x p), max_comm (x s) (x r)]
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [hcx x, ha1, hb1, hW x]
    ring
  · rw [hmx x, ha2, hb2, hW x]
    ring

end MaxCaterpillar.Fiber.WipTwoGate73

#print axioms MaxCaterpillar.Fiber.WipTwoGate73.split_plus
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.core_split
