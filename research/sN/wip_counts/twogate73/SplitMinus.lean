import research.sN.wip_counts.twogate73.SplitPlus
import research.sN.wip_counts.normal73z2.arch.Ends

/-! # twogate73 / SplitMinus: the split comparator is impossible at `-∞`

Step `b2d_split_minus`. After `split_plus` the main case `|κ| > 1` of `MainCase` has the pure forms
`d_c Gp_c = κ W`, `-d_m Gp_m = κ' W` (`W = A - B`, `A = max(x_p,x_q)`, `B = max(x_r,x_s)`,
`|κ'| = |κ| - 1`). With `m` active at `-∞` (`0 < β_m = negIn.Tp m`) this is impossible
(`split_minus`); `split_false` chains `split_plus` and `split_minus`.

Hand proof. By the `+∞` identity `d_n Gp_n = max + σ(κ'W) - σ(κW)`. Write `Gm_k = Gp_k - ℓ_k`
(`Gp_sub_Gm`, `ℓ_k` linear). The `-∞` identity (`max_eq_minus`) becomes, in the coordinates
`(α, β, γ, ε) = (x_p, x_q, x_r, x_s)` (`MinusId`),
`max = -κ' W + L_m + G(β_n, gN) + G(β_c, gC)`, `G(s, v) = pick s v (σ v)` (`mgate`),
`gN = d_n Gp_n + L_n`, `gC = κ W + L_c`, all `L` linear with unknown coefficients.
Swapping the pairs (`κ ↦ -κ`, `κ' ↦ -κ'`) gives `κ > 1`; then `κ' = κ - 1` (`gN = B + L_n`) or
`κ' = 1 - κ` (`gN = κ B - (κ - 1) A + L_n`) (`kn_I`, `kn_II`).

Tool (`sd_gate`): along a line on which the argument of a gate is `v + a t` (`t > 0`) and
`v + b t` (`t < 0`), the second difference of the gate with step `δ` (small) is `(a - b) δ`
(gate active: `β > 0` or `β = 0 < v`), `0` (inactive), or `(σ(a) + σ(-b)) δ` (critical:
`β = 0 = v`); the critical value depends only on the slopes, not on the point.

Case `κ' = κ - 1` (`minusI_t1`, `minusI_t2`, `minusI_t4`). At `y₂ = (0,0,1,0)` along `e_p`:
`D_n + D_c = (κ - 1) δ` with `D_n ∈ {0, |ℓ| δ (critical)}`, `D_c ∈ {0, κ δ, ≥ κ δ}`; so `n` is
critical at `y₂` with `|L_n(e_p)| = κ - 1`. Along `e_p + e_q` at `y₂` (no kink of `max`, `W`):
`|L_n(e_p + e_q)| δ + D_c = 0`, `D_c ≥ 0`, so `gN` vanishes along `e_p + e_q` too. Hence `n` is
critical at `y₁ = (2,2,1,0) = 2(e_p + e_q) + y₂` with the same value `(κ - 1) δ`, and along `e_p`
at `y₁` (where `max` has the kink `δ`) `D_c = δ`, impossible for `κ > 1`.

Case `κ' = 1 - κ` (`minusII_t1`, `minusII_t3`, `minusII_t4`). At `y₁ = (1,0,0,0)` along `e_r`:
`D_n + D_c = (κ - 1) δ` with `D_n ∈ {0, κ δ, ≥ κ δ}`, `D_c ∈ {0, -κ δ, ≥ 0}`, so either `c` is
critical with value `κ - 1` or `n` is critical with value `2κ - 1`. Along `e_r + e_s` at `y₁` the
critical gate argument has zero slope. So the same gate is critical at
`y₂ = (1,0,2,2) = y₁ + 2(e_r + e_s)` with the same value, and along `e_r` at `y₂`
(`D_n + D_c = κ δ`) this is impossible.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (Gm ellD Gp_sub_Gm)

variable {h₁ : ℕ}

/-! ## Gates and their second differences -/

/-- A second-hidden-layer neuron at `-∞`: linear (`s > 0`), dead (`s < 0`) or gated (`s = 0`). -/
noncomputable def mgate (s v : ℝ) : ℝ := pick s v (relu v)

/-- Second difference of a gate whose argument is `v + a t` for `t > 0` and `v + b t` for
`t < 0`, with step `δ`. -/
noncomputable def mgsd (s v a b δ : ℝ) : ℝ :=
  mgate s (v + a * δ) + mgate s (v - b * δ) - 2 * mgate s v

/-- The three possible values of `mgsd`: active, inactive, critical. -/
def MSD (s v a b δ : ℝ) : Prop :=
  ((0 < s ∨ (s = 0 ∧ 0 < v)) ∧ mgsd s v a b δ = (a - b) * δ) ∨
    ((s < 0 ∨ (s = 0 ∧ v < 0)) ∧ mgsd s v a b δ = 0) ∨
    (s = 0 ∧ v = 0 ∧ mgsd s v a b δ = (relu a + relu (-b)) * δ)

lemma sd_gate (s v a b : ℝ) : ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ : ℝ, 0 < δ → δ < δ0 → MSD s v a b δ := by
  rcases lt_trichotomy s 0 with hs | hs | hs
  · refine ⟨1, one_pos, fun δ _ _ => Or.inr (Or.inl ⟨Or.inl hs, ?_⟩)⟩
    simp only [mgsd, mgate, WipNormal73z2.R1S73.pick_neg hs]
    ring
  · have hk : 0 < |a| + |b| + 1 := by positivity
    rcases lt_trichotomy v 0 with hv | hv | hv
    · refine ⟨-v / (|a| + |b| + 1), div_pos (neg_pos.2 hv) hk, fun δ hδ hδ0 => ?_⟩
      refine Or.inr (Or.inl ⟨Or.inr ⟨hs, hv⟩, ?_⟩)
      have h1 : δ * (|a| + |b| + 1) < -v := (lt_div_iff hk).1 hδ0
      have ha : a * δ ≤ |a| * δ := mul_le_mul_of_nonneg_right (le_abs_self a) hδ.le
      have hb : -b * δ ≤ |b| * δ := mul_le_mul_of_nonneg_right (neg_le_abs_self b) hδ.le
      have ha' : 0 ≤ |a| * δ := mul_nonneg (abs_nonneg a) hδ.le
      have hb' : 0 ≤ |b| * δ := mul_nonneg (abs_nonneg b) hδ.le
      simp only [mgsd, mgate, WipNormal73z2.R1S73.pick_zero hs]
      rw [relu_of_nonpos (show v + a * δ ≤ 0 by linarith only [h1, ha, hb', hδ]),
        relu_of_nonpos (show v - b * δ ≤ 0 by linarith only [h1, hb, ha', hδ]),
        relu_of_nonpos hv.le]
      ring
    · refine ⟨1, one_pos, fun δ hδ _ => Or.inr (Or.inr ⟨hs, hv, ?_⟩)⟩
      subst hv
      simp only [mgsd, mgate, WipNormal73z2.R1S73.pick_zero hs, zero_add, zero_sub]
      rw [relu_of_nonneg (le_refl (0 : ℝ)), show a * δ = δ * a by ring,
        show -(b * δ) = δ * -b by ring, relu_mul_pos hδ, relu_mul_pos hδ]
      ring
    · refine ⟨v / (|a| + |b| + 1), div_pos hv hk, fun δ hδ hδ0 => ?_⟩
      refine Or.inl ⟨Or.inr ⟨hs, hv⟩, ?_⟩
      have h1 : δ * (|a| + |b| + 1) < v := (lt_div_iff hk).1 hδ0
      have ha : -a * δ ≤ |a| * δ := mul_le_mul_of_nonneg_right (neg_le_abs_self a) hδ.le
      have hb : b * δ ≤ |b| * δ := mul_le_mul_of_nonneg_right (le_abs_self b) hδ.le
      have ha' : 0 ≤ |a| * δ := mul_nonneg (abs_nonneg a) hδ.le
      have hb' : 0 ≤ |b| * δ := mul_nonneg (abs_nonneg b) hδ.le
      simp only [mgsd, mgate, WipNormal73z2.R1S73.pick_zero hs]
      rw [relu_of_nonneg (show 0 ≤ v + a * δ by linarith only [h1, ha, hb', hδ]),
        relu_of_nonneg (show 0 ≤ v - b * δ by linarith only [h1, hb, ha', hδ]),
        relu_of_nonneg hv.le]
      ring
  · refine ⟨1, one_pos, fun δ _ _ => Or.inl ⟨Or.inl hs, ?_⟩⟩
    simp only [mgsd, mgate, WipNormal73z2.R1S73.pick_pos hs]
    ring

lemma MSD.crit {s v a b δ : ℝ} (H : MSD s v a b δ) (hs : s = 0) (hv : v = 0) :
    mgsd s v a b δ = (relu a + relu (-b)) * δ := by
  rcases H with ⟨h1 | ⟨_, h1⟩, _⟩ | ⟨h1 | ⟨_, h1⟩, _⟩ | ⟨_, _, h⟩
  · rw [hs] at h1; exact absurd h1 (lt_irrefl 0)
  · rw [hv] at h1; exact absurd h1 (lt_irrefl 0)
  · rw [hs] at h1; exact absurd h1 (lt_irrefl 0)
  · rw [hv] at h1; exact absurd h1 (lt_irrefl 0)
  · exact h

lemma MSD.sym_nonneg {s v a δ : ℝ} (H : MSD s v a a δ) (hδ : 0 < δ) : 0 ≤ mgsd s v a a δ := by
  rcases H with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩
  · rw [h]; exact le_of_eq (by ring)
  · exact le_of_eq h.symm
  · rw [h, relu_add_relu_neg']
    exact mul_nonneg (abs_nonneg a) hδ.le

lemma sm_le_relu (x : ℝ) : x ≤ relu x := le_max_right 0 x

lemma sm_relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_left 0 x

lemma small_delta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ < a ∧ δ < b ∧ δ < 1 := by
  have h0 : 0 < min (min a b) 1 := lt_min (lt_min ha hb) one_pos
  have h1 : min (min a b) 1 ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : min (min a b) 1 ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : min (min a b) 1 ≤ 1 := min_le_right _ _
  exact ⟨min (min a b) 1 / 2, by linarith, by linarith, by linarith, by linarith⟩

lemma abs_mul_nonpos_zero {x δ : ℝ} (hδ : 0 < δ) (h : |x| * δ ≤ 0) : x = 0 := by
  have h0 : |x| ≤ 0 := by
    by_contra hc
    push_neg at hc
    linarith [mul_pos hc hδ]
  exact abs_nonpos_iff.1 h0

lemma mpick_scale {d : ℝ} (hd : 0 < d) (s g : ℝ) : d * pick s g (relu g) = mgate s (d * g) := by
  unfold mgate pick
  split_ifs <;> simp only [mul_zero, relu_mul_pos hd]

lemma sm_max_eq (a b : ℝ) : max a b = b + relu (a - b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, relu_of_nonpos (show a - b ≤ 0 by linarith)]; ring
  · rw [max_eq_left h, relu_of_nonneg (show 0 ≤ a - b by linarith)]; ring

lemma kn_I (κ a b : ℝ) (hκ : 1 < κ) :
    max a b + relu ((κ - 1) * (a - b)) - relu (κ * (a - b)) = b := by
  rw [relu_mul_pos (by linarith : (0 : ℝ) < κ - 1), relu_mul_pos (by linarith : (0 : ℝ) < κ),
    sm_max_eq]
  ring

lemma kn_II (κ a b : ℝ) (hκ : 1 < κ) :
    max a b + relu ((1 - κ) * (a - b)) - relu (κ * (a - b)) = κ * b - (κ - 1) * a := by
  have e : (1 - κ) * (a - b) = (κ - 1) * -(a - b) := by ring
  rw [e, relu_mul_pos (by linarith : (0 : ℝ) < κ - 1), relu_mul_pos (by linarith : (0 : ℝ) < κ),
    sm_max_eq]
  have h := relu_sub_relu_neg (a - b)
  linear_combination (1 - κ) * h

/-! ## The `-∞` identity in coordinates -/

/-- The `-∞` identity in the coordinates `(α, β, γ, ε) = (x_p, x_q, x_r, x_s)`: comparator part
`-k W`, linear part `m`, gate arguments `gN`, `gC` with signs `bn`, `bc`. -/
def MinusId (k bn bc m1 m2 m3 m4 : ℝ) (gN gC : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ α β γ ε : ℝ, max (max α β) (max γ ε) = -k * (max α β - max γ ε) +
    (m1 * α + m2 * β + m3 * γ + m4 * ε) + mgate bn (gN α β γ ε) + mgate bc (gC α β γ ε)

/-! ## Case `κ' = κ - 1` -/

/-- Test at `(0,0,1,0)` along `e_p`: `n` is critical there with slope `|n₁| = κ - 1`. -/
theorem minusI_t1 {κ bn bc m1 m2 m3 m4 n1 n2 n3 n4 c1 c2 c3 c4 : ℝ}
    {gN gC : ℝ → ℝ → ℝ → ℝ → ℝ} (hκ : 1 < κ)
    (hgN : ∀ α β γ ε : ℝ, gN α β γ ε = max γ ε + (n1 * α + n2 * β + n3 * γ + n4 * ε))
    (hgC : ∀ α β γ ε : ℝ, gC α β γ ε =
      κ * (max α β - max γ ε) + (c1 * α + c2 * β + c3 * γ + c4 * ε))
    (hI : MinusId (κ - 1) bn bc m1 m2 m3 m4 gN gC) :
    bn = 0 ∧ 1 + n3 = 0 ∧ |n1| = κ - 1 := by
  obtain ⟨δn, hδn, Hn⟩ := sd_gate bn (1 + n3) n1 n1
  obtain ⟨δc, hδc, Hc⟩ := sd_gate bc (c3 - κ) (κ + c1) c1
  obtain ⟨δ, hδ, h1, h2, h3⟩ := small_delta hδn hδc
  have e1 : max δ (0 : ℝ) = δ := max_eq_left hδ.le
  have e2 : max (-δ) (0 : ℝ) = 0 := max_eq_right (by linarith)
  have e3 : max (1 : ℝ) 0 = 1 := max_eq_left zero_le_one
  have e4 : max δ (1 : ℝ) = 1 := max_eq_right h3.le
  have e5 : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
  have e6 : max (0 : ℝ) 0 = 0 := max_self 0
  have N1 : gN δ 0 1 0 = 1 + n3 + n1 * δ := by rw [hgN, e3]; ring
  have N2 : gN (-δ) 0 1 0 = 1 + n3 - n1 * δ := by rw [hgN, e3]; ring
  have N3 : gN 0 0 1 0 = 1 + n3 := by rw [hgN, e3]; ring
  have C1 : gC δ 0 1 0 = c3 - κ + (κ + c1) * δ := by rw [hgC, e1, e3]; ring
  have C2 : gC (-δ) 0 1 0 = c3 - κ - c1 * δ := by rw [hgC, e2, e3]; ring
  have C3 : gC 0 0 1 0 = c3 - κ := by rw [hgC, e6, e3]; ring
  have I1 := hI δ 0 1 0
  have I2 := hI (-δ) 0 1 0
  have I3 := hI 0 0 1 0
  rw [N1, C1, e1, e3, e4] at I1
  rw [N2, C2, e2, e3, e5] at I2
  rw [N3, C3, e6, e3, e5] at I3
  have key : mgsd bn (1 + n3) n1 n1 δ + mgsd bc (c3 - κ) (κ + c1) c1 δ = (κ - 1) * δ := by
    unfold mgsd
    linear_combination 2 * I3 - I1 - I2
  clear I1 I2 I3 N1 N2 N3 C1 C2 C3
  have hk1 : 0 < (κ - 1) * δ := mul_pos (by linarith) hδ
  have hcr : κ * δ ≤ (relu (κ + c1) + relu (-c1)) * δ := by
    apply mul_le_mul_of_nonneg_right _ hδ.le
    linarith [sm_le_relu (κ + c1), sm_le_relu (-c1)]
  have hn0 : 0 ≤ (relu n1 + relu (-n1)) * δ :=
    mul_nonneg (add_nonneg (sm_relu_nonneg _) (sm_relu_nonneg _)) hδ.le
  rcases Hn δ hδ h1 with ⟨_, hn⟩ | ⟨_, hn⟩ | ⟨hns, hnv, hn⟩
  · exfalso
    rw [hn] at key
    rcases Hc δ hδ h2 with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩ <;> rw [hc] at key <;>
      linarith
  · exfalso
    rw [hn] at key
    rcases Hc δ hδ h2 with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩ <;> rw [hc] at key <;>
      linarith
  · refine ⟨hns, hnv, ?_⟩
    rw [hn] at key
    rcases Hc δ hδ h2 with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩ <;> rw [hc] at key
    · exfalso; linarith
    · rw [← relu_add_relu_neg']
      exact mul_right_cancel₀ hδ.ne' (by linarith)
    · exfalso; linarith

/-- Test at `(0,0,1,0)` along `e_p + e_q`: the critical argument of `n` has zero slope. -/
theorem minusI_t2 {κ bn bc m1 m2 m3 m4 n1 n2 n3 n4 c1 c2 c3 c4 : ℝ}
    {gN gC : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hgN : ∀ α β γ ε : ℝ, gN α β γ ε = max γ ε + (n1 * α + n2 * β + n3 * γ + n4 * ε))
    (hgC : ∀ α β γ ε : ℝ, gC α β γ ε =
      κ * (max α β - max γ ε) + (c1 * α + c2 * β + c3 * γ + c4 * ε))
    (hI : MinusId (κ - 1) bn bc m1 m2 m3 m4 gN gC) (hb : bn = 0) (hv : 1 + n3 = 0) :
    n1 + n2 = 0 := by
  obtain ⟨δn, hδn, Hn⟩ := sd_gate bn (1 + n3) (n1 + n2) (n1 + n2)
  obtain ⟨δc, hδc, Hc⟩ := sd_gate bc (c3 - κ) (κ + c1 + c2) (κ + c1 + c2)
  obtain ⟨δ, hδ, h1, h2, h3⟩ := small_delta hδn hδc
  have e1 : max δ δ = δ := max_self δ
  have e2 : max (-δ) (-δ) = -δ := max_self (-δ)
  have e3 : max (1 : ℝ) 0 = 1 := max_eq_left zero_le_one
  have e4 : max δ (1 : ℝ) = 1 := max_eq_right h3.le
  have e5 : max (-δ) (1 : ℝ) = 1 := max_eq_right (by linarith)
  have e6 : max (0 : ℝ) 0 = 0 := max_self 0
  have e7 : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
  have N1 : gN δ δ 1 0 = 1 + n3 + (n1 + n2) * δ := by rw [hgN, e3]; ring
  have N2 : gN (-δ) (-δ) 1 0 = 1 + n3 - (n1 + n2) * δ := by rw [hgN, e3]; ring
  have N3 : gN 0 0 1 0 = 1 + n3 := by rw [hgN, e3]; ring
  have C1 : gC δ δ 1 0 = c3 - κ + (κ + c1 + c2) * δ := by rw [hgC, e1, e3]; ring
  have C2 : gC (-δ) (-δ) 1 0 = c3 - κ - (κ + c1 + c2) * δ := by rw [hgC, e2, e3]; ring
  have C3 : gC 0 0 1 0 = c3 - κ := by rw [hgC, e6, e3]; ring
  have I1 := hI δ δ 1 0
  have I2 := hI (-δ) (-δ) 1 0
  have I3 := hI 0 0 1 0
  rw [N1, C1, e1, e3, e4] at I1
  rw [N2, C2, e2, e3, e5] at I2
  rw [N3, C3, e6, e3, e7] at I3
  have key : mgsd bn (1 + n3) (n1 + n2) (n1 + n2) δ +
      mgsd bc (c3 - κ) (κ + c1 + c2) (κ + c1 + c2) δ = 0 := by
    unfold mgsd
    linear_combination 2 * I3 - I1 - I2
  clear I1 I2 I3 N1 N2 N3 C1 C2 C3
  have hc := (Hc δ hδ h2).sym_nonneg hδ
  rw [(Hn δ hδ h1).crit hb hv, relu_add_relu_neg'] at key
  exact abs_mul_nonpos_zero hδ (by linarith)

/-- Test at `(2,2,1,0)` along `e_p`: impossible once `n` is critical with slope `κ - 1`. -/
theorem minusI_t4 {κ bn bc m1 m2 m3 m4 n1 n2 n3 n4 c1 c2 c3 c4 : ℝ}
    {gN gC : ℝ → ℝ → ℝ → ℝ → ℝ} (hκ : 1 < κ)
    (hgN : ∀ α β γ ε : ℝ, gN α β γ ε = max γ ε + (n1 * α + n2 * β + n3 * γ + n4 * ε))
    (hgC : ∀ α β γ ε : ℝ, gC α β γ ε =
      κ * (max α β - max γ ε) + (c1 * α + c2 * β + c3 * γ + c4 * ε))
    (hI : MinusId (κ - 1) bn bc m1 m2 m3 m4 gN gC) (hb : bn = 0) (hv : 1 + n3 = 0)
    (h12 : n1 + n2 = 0) (habs : |n1| = κ - 1) : False := by
  obtain ⟨δn, hδn, Hn⟩ := sd_gate bn (1 + 2 * n1 + 2 * n2 + n3) n1 n1
  obtain ⟨δc, hδc, Hc⟩ := sd_gate bc (κ + 2 * c1 + 2 * c2 + c3) (κ + c1) c1
  obtain ⟨δ, hδ, h1, h2, _⟩ := small_delta hδn hδc
  have e1 : max (2 + δ) (2 : ℝ) = 2 + δ := max_eq_left (by linarith)
  have e2 : max (2 - δ) (2 : ℝ) = 2 := max_eq_right (by linarith)
  have e3 : max (2 : ℝ) 2 = 2 := max_self 2
  have e4 : max (1 : ℝ) 0 = 1 := max_eq_left zero_le_one
  have e5 : max (2 + δ) (1 : ℝ) = 2 + δ := max_eq_left (by linarith)
  have e6 : max (2 : ℝ) 1 = 2 := max_eq_left (by norm_num)
  have N1 : gN (2 + δ) 2 1 0 = 1 + 2 * n1 + 2 * n2 + n3 + n1 * δ := by rw [hgN, e4]; ring
  have N2 : gN (2 - δ) 2 1 0 = 1 + 2 * n1 + 2 * n2 + n3 - n1 * δ := by rw [hgN, e4]; ring
  have N3 : gN 2 2 1 0 = 1 + 2 * n1 + 2 * n2 + n3 := by rw [hgN, e4]; ring
  have C1 : gC (2 + δ) 2 1 0 = κ + 2 * c1 + 2 * c2 + c3 + (κ + c1) * δ := by
    rw [hgC, e1, e4]; ring
  have C2 : gC (2 - δ) 2 1 0 = κ + 2 * c1 + 2 * c2 + c3 - c1 * δ := by rw [hgC, e2, e4]; ring
  have C3 : gC 2 2 1 0 = κ + 2 * c1 + 2 * c2 + c3 := by rw [hgC, e3, e4]; ring
  have I1 := hI (2 + δ) 2 1 0
  have I2 := hI (2 - δ) 2 1 0
  have I3 := hI 2 2 1 0
  rw [N1, C1, e1, e4, e5] at I1
  rw [N2, C2, e2, e4, e6] at I2
  rw [N3, C3, e3, e4, e6] at I3
  have key : mgsd bn (1 + 2 * n1 + 2 * n2 + n3) n1 n1 δ +
      mgsd bc (κ + 2 * c1 + 2 * c2 + c3) (κ + c1) c1 δ = κ * δ := by
    unfold mgsd
    linear_combination 2 * I3 - I1 - I2
  clear I1 I2 I3 N1 N2 N3 C1 C2 C3
  have hk1 : 0 < (κ - 1) * δ := mul_pos (by linarith) hδ
  have hcr : κ * δ ≤ (relu (κ + c1) + relu (-c1)) * δ := by
    apply mul_le_mul_of_nonneg_right _ hδ.le
    linarith [sm_le_relu (κ + c1), sm_le_relu (-c1)]
  rw [(Hn δ hδ h1).crit hb (by linarith), relu_add_relu_neg', habs] at key
  rcases Hc δ hδ h2 with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩ <;> rw [hc] at key <;> linarith

/-! ## Case `κ' = 1 - κ` -/

/-- Test at `(1,0,0,0)` along `e_r`: `c` is critical with value `κ - 1`, or `n` is critical with
value `2κ - 1`. -/
theorem minusII_t1 {κ bn bc m1 m2 m3 m4 n1 n2 n3 n4 c1 c2 c3 c4 : ℝ}
    {gN gC : ℝ → ℝ → ℝ → ℝ → ℝ} (hκ : 1 < κ)
    (hgN : ∀ α β γ ε : ℝ, gN α β γ ε =
      κ * max γ ε - (κ - 1) * max α β + (n1 * α + n2 * β + n3 * γ + n4 * ε))
    (hgC : ∀ α β γ ε : ℝ, gC α β γ ε =
      κ * (max α β - max γ ε) + (c1 * α + c2 * β + c3 * γ + c4 * ε))
    (hI : MinusId (1 - κ) bn bc m1 m2 m3 m4 gN gC) :
    (bc = 0 ∧ κ + c1 = 0 ∧ relu (c3 - κ) + relu (-c3) = κ - 1) ∨
      (bn = 0 ∧ n1 + 1 - κ = 0 ∧ relu (κ + n3) + relu (-n3) = 2 * κ - 1) := by
  obtain ⟨δn, hδn, Hn⟩ := sd_gate bn (n1 + 1 - κ) (κ + n3) n3
  obtain ⟨δc, hδc, Hc⟩ := sd_gate bc (κ + c1) (c3 - κ) c3
  obtain ⟨δ, hδ, h1, h2, h3⟩ := small_delta hδn hδc
  have e1 : max (1 : ℝ) 0 = 1 := max_eq_left zero_le_one
  have e2 : max δ (0 : ℝ) = δ := max_eq_left hδ.le
  have e3 : max (-δ) (0 : ℝ) = 0 := max_eq_right (by linarith)
  have e4 : max (0 : ℝ) 0 = 0 := max_self 0
  have e5 : max (1 : ℝ) δ = 1 := max_eq_left h3.le
  have N1 : gN 1 0 δ 0 = n1 + 1 - κ + (κ + n3) * δ := by rw [hgN, e1, e2]; ring
  have N2 : gN 1 0 (-δ) 0 = n1 + 1 - κ - n3 * δ := by rw [hgN, e1, e3]; ring
  have N3 : gN 1 0 0 0 = n1 + 1 - κ := by rw [hgN, e1, e4]; ring
  have C1 : gC 1 0 δ 0 = κ + c1 + (c3 - κ) * δ := by rw [hgC, e1, e2]; ring
  have C2 : gC 1 0 (-δ) 0 = κ + c1 - c3 * δ := by rw [hgC, e1, e3]; ring
  have C3 : gC 1 0 0 0 = κ + c1 := by rw [hgC, e1, e4]; ring
  have I1 := hI 1 0 δ 0
  have I2 := hI 1 0 (-δ) 0
  have I3 := hI 1 0 0 0
  rw [N1, C1, e1, e2, e5] at I1
  rw [N2, C2, e1, e3, e1] at I2
  rw [N3, C3, e1, e4, e1] at I3
  have key : mgsd bn (n1 + 1 - κ) (κ + n3) n3 δ + mgsd bc (κ + c1) (c3 - κ) c3 δ =
      (κ - 1) * δ := by
    unfold mgsd
    linear_combination 2 * I3 - I1 - I2
  clear I1 I2 I3 N1 N2 N3 C1 C2 C3
  have hk1 : 0 < (κ - 1) * δ := mul_pos (by linarith) hδ
  have hrn : κ * δ ≤ (relu (κ + n3) + relu (-n3)) * δ := by
    apply mul_le_mul_of_nonneg_right _ hδ.le
    linarith [sm_le_relu (κ + n3), sm_le_relu (-n3)]
  have hrc : 0 ≤ (relu (c3 - κ) + relu (-c3)) * δ :=
    mul_nonneg (add_nonneg (sm_relu_nonneg _) (sm_relu_nonneg _)) hδ.le
  rcases Hn δ hδ h1 with ⟨_, hn⟩ | ⟨_, hn⟩ | ⟨hns, hnv, hn⟩
  · exfalso
    rw [hn] at key
    rcases Hc δ hδ h2 with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩ <;> rw [hc] at key <;>
      linarith
  · rw [hn] at key
    rcases Hc δ hδ h2 with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨hcs, hcv, hc⟩ <;> rw [hc] at key
    · exfalso; linarith
    · exfalso; linarith
    · exact Or.inl ⟨hcs, hcv, mul_right_cancel₀ hδ.ne' (by linarith)⟩
  · rw [hn] at key
    rcases Hc δ hδ h2 with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩ <;> rw [hc] at key
    · exact Or.inr ⟨hns, hnv, mul_right_cancel₀ hδ.ne' (by linarith)⟩
    · exfalso; linarith
    · exfalso; linarith

/-- Test at `(1,0,0,0)` along `e_r + e_s`: a critical gate argument has zero slope there. -/
theorem minusII_t3 {κ bn bc m1 m2 m3 m4 n1 n2 n3 n4 c1 c2 c3 c4 : ℝ}
    {gN gC : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hgN : ∀ α β γ ε : ℝ, gN α β γ ε =
      κ * max γ ε - (κ - 1) * max α β + (n1 * α + n2 * β + n3 * γ + n4 * ε))
    (hgC : ∀ α β γ ε : ℝ, gC α β γ ε =
      κ * (max α β - max γ ε) + (c1 * α + c2 * β + c3 * γ + c4 * ε))
    (hI : MinusId (1 - κ) bn bc m1 m2 m3 m4 gN gC) :
    (bc = 0 → κ + c1 = 0 → c3 + c4 - κ = 0) ∧ (bn = 0 → n1 + 1 - κ = 0 → κ + n3 + n4 = 0) := by
  obtain ⟨δn, hδn, Hn⟩ := sd_gate bn (n1 + 1 - κ) (κ + n3 + n4) (κ + n3 + n4)
  obtain ⟨δc, hδc, Hc⟩ := sd_gate bc (κ + c1) (c3 + c4 - κ) (c3 + c4 - κ)
  obtain ⟨δ, hδ, h1, h2, h3⟩ := small_delta hδn hδc
  have e1 : max (1 : ℝ) 0 = 1 := max_eq_left zero_le_one
  have e2 : max δ δ = δ := max_self δ
  have e3 : max (-δ) (-δ) = -δ := max_self (-δ)
  have e4 : max (1 : ℝ) δ = 1 := max_eq_left h3.le
  have e5 : max (1 : ℝ) (-δ) = 1 := max_eq_left (by linarith)
  have e6 : max (0 : ℝ) 0 = 0 := max_self 0
  have N1 : gN 1 0 δ δ = n1 + 1 - κ + (κ + n3 + n4) * δ := by rw [hgN, e1, e2]; ring
  have N2 : gN 1 0 (-δ) (-δ) = n1 + 1 - κ - (κ + n3 + n4) * δ := by rw [hgN, e1, e3]; ring
  have N3 : gN 1 0 0 0 = n1 + 1 - κ := by rw [hgN, e1, e6]; ring
  have C1 : gC 1 0 δ δ = κ + c1 + (c3 + c4 - κ) * δ := by rw [hgC, e1, e2]; ring
  have C2 : gC 1 0 (-δ) (-δ) = κ + c1 - (c3 + c4 - κ) * δ := by rw [hgC, e1, e3]; ring
  have C3 : gC 1 0 0 0 = κ + c1 := by rw [hgC, e1, e6]; ring
  have I1 := hI 1 0 δ δ
  have I2 := hI 1 0 (-δ) (-δ)
  have I3 := hI 1 0 0 0
  rw [N1, C1, e1, e2, e4] at I1
  rw [N2, C2, e1, e3, e5] at I2
  rw [N3, C3, e1, e6, e1] at I3
  have key : mgsd bn (n1 + 1 - κ) (κ + n3 + n4) (κ + n3 + n4) δ +
      mgsd bc (κ + c1) (c3 + c4 - κ) (c3 + c4 - κ) δ = 0 := by
    unfold mgsd
    linear_combination 2 * I3 - I1 - I2
  clear I1 I2 I3 N1 N2 N3 C1 C2 C3
  have hn := (Hn δ hδ h1).sym_nonneg hδ
  have hc := (Hc δ hδ h2).sym_nonneg hδ
  constructor
  · intro hb hv
    rw [(Hc δ hδ h2).crit hb hv, relu_add_relu_neg'] at key
    exact abs_mul_nonpos_zero hδ (by linarith)
  · intro hb hv
    rw [(Hn δ hδ h1).crit hb hv, relu_add_relu_neg'] at key
    exact abs_mul_nonpos_zero hδ (by linarith)

/-- Test at `(1,0,2,2)` along `e_r`: the critical gate of `minusII_t1` is critical here with the
same value, which is impossible. -/
theorem minusII_t4 {κ bn bc m1 m2 m3 m4 n1 n2 n3 n4 c1 c2 c3 c4 : ℝ}
    {gN gC : ℝ → ℝ → ℝ → ℝ → ℝ} (hκ : 1 < κ)
    (hgN : ∀ α β γ ε : ℝ, gN α β γ ε =
      κ * max γ ε - (κ - 1) * max α β + (n1 * α + n2 * β + n3 * γ + n4 * ε))
    (hgC : ∀ α β γ ε : ℝ, gC α β γ ε =
      κ * (max α β - max γ ε) + (c1 * α + c2 * β + c3 * γ + c4 * ε))
    (hI : MinusId (1 - κ) bn bc m1 m2 m3 m4 gN gC)
    (hopt : (bc = 0 ∧ κ + c1 = 0 ∧ relu (c3 - κ) + relu (-c3) = κ - 1 ∧ c3 + c4 - κ = 0) ∨
      (bn = 0 ∧ n1 + 1 - κ = 0 ∧ relu (κ + n3) + relu (-n3) = 2 * κ - 1 ∧
        κ + n3 + n4 = 0)) : False := by
  obtain ⟨δn, hδn, Hn⟩ := sd_gate bn (κ + 1 + n1 + 2 * n3 + 2 * n4) (κ + n3) n3
  obtain ⟨δc, hδc, Hc⟩ := sd_gate bc (c1 + 2 * c3 + 2 * c4 - κ) (c3 - κ) c3
  obtain ⟨δ, hδ, h1, h2, _⟩ := small_delta hδn hδc
  have e1 : max (1 : ℝ) 0 = 1 := max_eq_left zero_le_one
  have e2 : max (2 + δ) (2 : ℝ) = 2 + δ := max_eq_left (by linarith)
  have e3 : max (2 - δ) (2 : ℝ) = 2 := max_eq_right (by linarith)
  have e4 : max (2 : ℝ) 2 = 2 := max_self 2
  have e5 : max (1 : ℝ) (2 + δ) = 2 + δ := max_eq_right (by linarith)
  have e6 : max (1 : ℝ) 2 = 2 := max_eq_right (by norm_num)
  have N1 : gN 1 0 (2 + δ) 2 = κ + 1 + n1 + 2 * n3 + 2 * n4 + (κ + n3) * δ := by
    rw [hgN, e1, e2]; ring
  have N2 : gN 1 0 (2 - δ) 2 = κ + 1 + n1 + 2 * n3 + 2 * n4 - n3 * δ := by
    rw [hgN, e1, e3]; ring
  have N3 : gN 1 0 2 2 = κ + 1 + n1 + 2 * n3 + 2 * n4 := by rw [hgN, e1, e4]; ring
  have C1 : gC 1 0 (2 + δ) 2 = c1 + 2 * c3 + 2 * c4 - κ + (c3 - κ) * δ := by
    rw [hgC, e1, e2]; ring
  have C2 : gC 1 0 (2 - δ) 2 = c1 + 2 * c3 + 2 * c4 - κ - c3 * δ := by rw [hgC, e1, e3]; ring
  have C3 : gC 1 0 2 2 = c1 + 2 * c3 + 2 * c4 - κ := by rw [hgC, e1, e4]; ring
  have I1 := hI 1 0 (2 + δ) 2
  have I2 := hI 1 0 (2 - δ) 2
  have I3 := hI 1 0 2 2
  rw [N1, C1, e1, e2, e5] at I1
  rw [N2, C2, e1, e3, e6] at I2
  rw [N3, C3, e1, e4, e6] at I3
  have key : mgsd bn (κ + 1 + n1 + 2 * n3 + 2 * n4) (κ + n3) n3 δ +
      mgsd bc (c1 + 2 * c3 + 2 * c4 - κ) (c3 - κ) c3 δ = κ * δ := by
    unfold mgsd
    linear_combination 2 * I3 - I1 - I2
  clear I1 I2 I3 N1 N2 N3 C1 C2 C3
  have hk1 : 0 < (κ - 1) * δ := mul_pos (by linarith) hδ
  have hrn : κ * δ ≤ (relu (κ + n3) + relu (-n3)) * δ := by
    apply mul_le_mul_of_nonneg_right _ hδ.le
    linarith [sm_le_relu (κ + n3), sm_le_relu (-n3)]
  have hrc : 0 ≤ (relu (c3 - κ) + relu (-c3)) * δ :=
    mul_nonneg (add_nonneg (sm_relu_nonneg _) (sm_relu_nonneg _)) hδ.le
  rcases hopt with ⟨hb, hv, hr, h34⟩ | ⟨hb, hv, hr, h34⟩
  · rw [(Hc δ hδ h2).crit hb (by linarith), hr] at key
    rcases Hn δ hδ h1 with ⟨_, hn⟩ | ⟨_, hn⟩ | ⟨_, _, hn⟩ <;> rw [hn] at key <;> linarith
  · rw [(Hn δ hδ h1).crit hb (by linarith), hr] at key
    rcases Hc δ hδ h2 with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩ <;> rw [hc] at key <;> linarith

/-! ## The coordinate core -/

/-- **Core, `κ > 1`.** -/
theorem core_pos {κ κ' bn bc m1 m2 m3 m4 n1 n2 n3 n4 c1 c2 c3 c4 : ℝ}
    {gN gC : ℝ → ℝ → ℝ → ℝ → ℝ} (hκ : 1 < κ) (hκ' : |κ'| = κ - 1)
    (hgN : ∀ α β γ ε : ℝ, gN α β γ ε = max (max α β) (max γ ε) +
      relu (κ' * (max α β - max γ ε)) - relu (κ * (max α β - max γ ε)) +
      (n1 * α + n2 * β + n3 * γ + n4 * ε))
    (hgC : ∀ α β γ ε : ℝ, gC α β γ ε = κ * (max α β - max γ ε) +
      (c1 * α + c2 * β + c3 * γ + c4 * ε))
    (hI : MinusId κ' bn bc m1 m2 m3 m4 gN gC) : False := by
  rcases (abs_eq (by linarith : (0 : ℝ) ≤ κ - 1)).1 hκ' with rfl | hk
  · have hgN' : ∀ α β γ ε : ℝ, gN α β γ ε = max γ ε + (n1 * α + n2 * β + n3 * γ + n4 * ε) :=
      fun α β γ ε => by rw [hgN, kn_I κ _ _ hκ]
    obtain ⟨hb, hv, habs⟩ := minusI_t1 hκ hgN' hgC hI
    exact minusI_t4 hκ hgN' hgC hI hb hv (minusI_t2 hgN' hgC hI hb hv) habs
  · have hk' : κ' = 1 - κ := by rw [hk]; ring
    subst hk'
    have hgN' : ∀ α β γ ε : ℝ, gN α β γ ε =
        κ * max γ ε - (κ - 1) * max α β + (n1 * α + n2 * β + n3 * γ + n4 * ε) :=
      fun α β γ ε => by rw [hgN, kn_II κ _ _ hκ]
    have t3 := minusII_t3 hgN' hgC hI
    refine minusII_t4 hκ hgN' hgC hI ?_
    rcases minusII_t1 hκ hgN' hgC hI with ⟨hb, hv, hr⟩ | ⟨hb, hv, hr⟩
    · exact Or.inl ⟨hb, hv, hr, t3.1 hb hv⟩
    · exact Or.inr ⟨hb, hv, hr, t3.2 hb hv⟩

/-- **Core.** The `-∞` identity in coordinates with the `+∞` data of the split comparator
(`|κ| > 1`, `|κ'| = |κ| - 1`) is impossible. -/
theorem core_coord {κ κ' bn bc m1 m2 m3 m4 n1 n2 n3 n4 c1 c2 c3 c4 : ℝ}
    {gN gC : ℝ → ℝ → ℝ → ℝ → ℝ} (hκ : 1 < |κ|) (hκ' : |κ'| = |κ| - 1)
    (hgN : ∀ α β γ ε : ℝ, gN α β γ ε = max (max α β) (max γ ε) +
      relu (κ' * (max α β - max γ ε)) - relu (κ * (max α β - max γ ε)) +
      (n1 * α + n2 * β + n3 * γ + n4 * ε))
    (hgC : ∀ α β γ ε : ℝ, gC α β γ ε = κ * (max α β - max γ ε) +
      (c1 * α + c2 * β + c3 * γ + c4 * ε))
    (hI : MinusId κ' bn bc m1 m2 m3 m4 gN gC) : False := by
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    rw [abs_zero] at hκ
    linarith
  rcases lt_or_gt_of_ne hκ0 with hneg | hpos
  · -- swap the pairs `(p, q) ↔ (r, s)`: `κ ↦ -κ`, `κ' ↦ -κ'`
    have hκn : 1 < -κ := by rwa [abs_of_neg hneg] at hκ
    have hκ'n : |(-κ')| = -κ - 1 := by rw [abs_neg, hκ', abs_of_neg hneg]
    have hgN' : ∀ α β γ ε : ℝ, (fun α β γ ε => gN γ ε α β) α β γ ε =
        max (max α β) (max γ ε) + relu (-κ' * (max α β - max γ ε)) -
          relu (-κ * (max α β - max γ ε)) + (n3 * α + n4 * β + n1 * γ + n2 * ε) := by
      intro α β γ ε
      show gN γ ε α β = _
      rw [hgN, max_comm (max γ ε) (max α β),
        show κ' * (max γ ε - max α β) = -κ' * (max α β - max γ ε) by ring,
        show κ * (max γ ε - max α β) = -κ * (max α β - max γ ε) by ring]
      ring
    have hgC' : ∀ α β γ ε : ℝ, (fun α β γ ε => gC γ ε α β) α β γ ε =
        -κ * (max α β - max γ ε) + (c3 * α + c4 * β + c1 * γ + c2 * ε) := by
      intro α β γ ε
      show gC γ ε α β = _
      rw [hgC]
      ring
    have hI' : MinusId (-κ') bn bc m3 m4 m1 m2 (fun α β γ ε => gN γ ε α β)
        (fun α β γ ε => gC γ ε α β) := by
      intro α β γ ε
      show max (max α β) (max γ ε) = -(-κ') * (max α β - max γ ε) +
        (m3 * α + m4 * β + m1 * γ + m2 * ε) + mgate bn (gN γ ε α β) + mgate bc (gC γ ε α β)
      rw [max_comm (max α β) (max γ ε), hI γ ε α β]
      ring
    exact core_pos hκn hκ'n hgN' hgC' hI'
  · have hκp : 1 < κ := by rwa [abs_of_pos hpos] at hκ
    exact core_pos hκp (by rwa [abs_of_pos hpos] at hκ') hgN hgC hI

/-! ## The step theorems -/

/-- **Split comparator at `-∞`: impossible.** The pure forms `d_c Gp_c = κ (A - B)`,
`-d_m Gp_m = κ' (A - B)` with `1 < |κ|`, `|κ'| = |κ| - 1` (output of `split_plus`) contradict
the `-∞` identity with `m` active there (`0 < negIn.Tp m`). The hypothesis `hβ` is not used. -/
theorem split_minus (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hR : Roles nt n m c) (hdn : 0 < nt.d n) (hβm : 0 < nt.negIn.Tp m)
    (hβ : nt.negIn.Tp c = 0 ∨ nt.negIn.Tp n = 0) {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {κ κ' : ℝ} (hκ : 1 < |κ|)
    (hκ' : |κ'| = |κ| - 1)
    (hC : ∀ x : Point 4, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)))
    (hM : ∀ x : Point 4, -nt.d m * nt.Gp m x = κ' * (max (x p) (x q) - max (x r) (x s))) :
    False := by
  obtain ⟨hnm, hnc, hmc, hTn, hTm, hTc, hdm, hdc⟩ := hR
  have cp : ∀ α β γ ε : ℝ, pt4 p q r α β γ ε p = α := fun α β γ ε => by simp [pt4]
  have cq : ∀ α β γ ε : ℝ, pt4 p q r α β γ ε q = β := fun α β γ ε => by
    simp [pt4, hpq.symm]
  have cr : ∀ α β γ ε : ℝ, pt4 p q r α β γ ε r = γ := fun α β γ ε => by
    simp [pt4, hpr.symm, hqr.symm]
  have cs : ∀ α β γ ε : ℝ, pt4 p q r α β γ ε s = ε := fun α β γ ε => by
    simp [pt4, hps.symm, hqs.symm, hrs.symm]
  have hlin : ∀ (u : Point 4) (α β γ ε : ℝ),
      lin u (pt4 p q r α β γ ε) = u p * α + u q * β + u r * γ + u s * ε := by
    intro u α β γ ε
    unfold lin
    rw [WipZ5.sum4' p q r s hpq hpr hps hqr hqs hrs, cp, cq, cr, cs]
  have hmax : ∀ α β γ ε : ℝ, Maximum 4 (pt4 p q r α β γ ε) = max (max α β) (max γ ε) := by
    intro α β γ ε
    rw [WipZ5.max4_pqrs p q r s hpq hpr hps hqr hqs hrs, cp, cq, cr, cs]
  have hgN : ∀ α β γ ε : ℝ,
      (fun α β γ ε => nt.d n * Gm nt n (pt4 p q r α β γ ε)) α β γ ε =
        max (max α β) (max γ ε) + relu (κ' * (max α β - max γ ε)) -
          relu (κ * (max α β - max γ ε)) +
          (-nt.d n * ellD nt n p * α + -nt.d n * ellD nt n q * β + -nt.d n * ellD nt n r * γ +
            -nt.d n * ellD nt n s * ε) := by
    intro α β γ ε
    show nt.d n * Gm nt n (pt4 p q r α β γ ε) = _
    have e1 := Gp_sub_Gm nt n (pt4 p q r α β γ ε)
    rw [hlin] at e1
    have e2 := WipNormal73z2.R1S73.max_eq_plus nt h hnm hnc hmc hTn hTc (pt4 p q r α β γ ε)
    rw [WipNormal73z2.R1S73.pick_zero hTm, hmax] at e2
    have e3 := relu_mul_pos (neg_pos.2 hdm) (nt.Gp m (pt4 p q r α β γ ε))
    have e4 := relu_mul_pos hdc (nt.Gp c (pt4 p q r α β γ ε))
    have e5 := hM (pt4 p q r α β γ ε)
    have e6 := hC (pt4 p q r α β γ ε)
    rw [cp, cq, cr, cs] at e5 e6
    rw [e5] at e3
    rw [e6] at e4
    linear_combination -nt.d n * e1 - e2 - e3 + e4
  have hgC : ∀ α β γ ε : ℝ,
      (fun α β γ ε => nt.d c * Gm nt c (pt4 p q r α β γ ε)) α β γ ε =
        κ * (max α β - max γ ε) +
          (-nt.d c * ellD nt c p * α + -nt.d c * ellD nt c q * β + -nt.d c * ellD nt c r * γ +
            -nt.d c * ellD nt c s * ε) := by
    intro α β γ ε
    show nt.d c * Gm nt c (pt4 p q r α β γ ε) = _
    have e1 := Gp_sub_Gm nt c (pt4 p q r α β γ ε)
    rw [hlin] at e1
    have e6 := hC (pt4 p q r α β γ ε)
    rw [cp, cq, cr, cs] at e6
    linear_combination e6 - nt.d c * e1
  have hI : MinusId κ' (nt.negIn.Tp n) (nt.negIn.Tp c) (-nt.d m * ellD nt m p)
      (-nt.d m * ellD nt m q) (-nt.d m * ellD nt m r) (-nt.d m * ellD nt m s)
      (fun α β γ ε => nt.d n * Gm nt n (pt4 p q r α β γ ε))
      (fun α β γ ε => nt.d c * Gm nt c (pt4 p q r α β γ ε)) := by
    intro α β γ ε
    show max (max α β) (max γ ε) = -κ' * (max α β - max γ ε) +
      (-nt.d m * ellD nt m p * α + -nt.d m * ellD nt m q * β + -nt.d m * ellD nt m r * γ +
        -nt.d m * ellD nt m s * ε) +
      mgate (nt.negIn.Tp n) (nt.d n * Gm nt n (pt4 p q r α β γ ε)) +
      mgate (nt.negIn.Tp c) (nt.d c * Gm nt c (pt4 p q r α β γ ε))
    have e := WipNormal73z2.R1S73.max_eq_minus nt h hnm hnc hmc hβm (pt4 p q r α β γ ε)
    rw [hmax, mpick_scale hdn, mpick_scale hdc] at e
    have e1 := Gp_sub_Gm nt m (pt4 p q r α β γ ε)
    rw [hlin] at e1
    have e5 := hM (pt4 p q r α β γ ε)
    rw [cp, cq, cr, cs] at e5
    linear_combination e - e5 - nt.d m * e1
  exact core_coord hκ hκ' hgN hgC hI

/-- **The main case `|κ| > 1` is impossible.** `split_plus` (pure forms at `+∞`) followed by
`split_minus` (`-∞`). -/
theorem split_false (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hR : Roles nt n m c) (hdn : 0 < nt.d n) (hβm : 0 < nt.negIn.Tp m)
    (hβ : nt.negIn.Tp c = 0 ∨ nt.negIn.Tp n = 0) {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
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
      nt.Gp m (-unitVec c') = 0 ∧ nt.Gp m (-unitVec d') = 0) : False := by
  obtain ⟨hC, hM⟩ := split_plus nt hpq hpr hps hqr hqs hrs hR.2.2.2.2.2.2.1 hR.2.2.2.2.2.2.2 hid
    hκ hκ' hfree hcf hcv hmf hmv
  exact split_minus nt h hR hdn hβm hβ hpq hpr hps hqr hqs hrs hκ hκ' hC hM

end MaxCaterpillar.Fiber.WipTwoGate73

#print axioms MaxCaterpillar.Fiber.WipTwoGate73.split_minus
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.split_false
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.core_coord
