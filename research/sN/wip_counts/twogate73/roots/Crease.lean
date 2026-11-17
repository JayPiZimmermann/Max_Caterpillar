import research.sN.wip_counts.normal73z2.arch.Tail

/-! # Crease points: the intercept of the unique positive stationary neuron vanishes

Let `net : ZNet 4 h₁ h₂` be an exact bias-free network for `max₄` in which at most one
second-hidden-layer neuron `k0` has zero slope along `+1` (`Tp k0 = 0`) and positive output
weight.  Let `q` be a point whose coordinates `a ≠ b` tie for the maximum and such that every
first-hidden-layer row with zero coordinate sum either does not vanish at `q` or has equal
`a`- and `b`-entries.  Then `Tp k0 = 0`, `0 < d k0`, the intercept `Gp k0` vanishes at `q`
and does not vanish at `q + ε (e_a - e_b)` for all small `ε > 0` (`crease_point`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73.R1R

open BigOperators Filter Topology
open MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipNormal73z2.C73

variable {N h₁ h₂ : ℕ}

lemma relu_segment {α β ε t : ℝ} (hε : 0 < ε)
    (h : |ε * β| < |α| ∨ (α = 0 ∧ ε * β = 0)) (ht : |t| ≤ ε) :
    relu (α + t * β) = relu α + t * (if 0 < α then β else 0) := by
  rcases h with h | ⟨h1, h2⟩
  · have htb : |t * β| ≤ |ε * β| := by
      rw [abs_mul, abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_right ht (abs_nonneg β)
    have hlt : |t * β| < |α| := lt_of_le_of_lt htb h
    rcases lt_or_ge α 0 with ha | ha
    · rw [abs_of_neg ha] at hlt
      have hb := abs_lt.1 hlt
      rw [if_neg (not_lt.2 ha.le), relu_of_nonpos (by linarith), relu_of_nonpos ha.le]
      ring
    · have ha' : 0 < α := by
        rcases eq_or_lt_of_le ha with h0 | h0
        · rw [← h0, abs_zero] at hlt
          exact absurd hlt (not_lt.2 (abs_nonneg _))
        · exact h0
      rw [abs_of_pos ha'] at hlt
      have hb := abs_lt.1 hlt
      rw [if_pos ha', relu_of_nonneg (by linarith), relu_of_nonneg ha]
  · have hβ : β = 0 := by
      rcases mul_eq_zero.1 h2 with h0 | h0
      · exact absurd h0 hε.ne'
      · exact h0
    rw [h1, hβ]
    simp

/-- The slope of `Gp k` along `v` on a segment around `q` that crosses no hyperplane of a
translation-invariant row. -/
noncomputable def segSlope (nt : ZNet N h₁ h₂) (k : Fin h₂) (q v : Point N) : ℝ :=
  ∑ j, nt.W k j * pick (nt.s j) (lin (nt.A j) v)
    (if 0 < lin (nt.A j) q then lin (nt.A j) v else 0)

theorem Gp_segment (nt : ZNet N h₁ h₂) (k : Fin h₂) (q v : Point N) {ε : ℝ} (hε : 0 < ε)
    (hloc : ∀ j, nt.s j = 0 → |ε * lin (nt.A j) v| < |lin (nt.A j) q| ∨
      (lin (nt.A j) q = 0 ∧ ε * lin (nt.A j) v = 0))
    {t : ℝ} (ht : |t| ≤ ε) :
    nt.Gp k (q + t • v) = nt.Gp k q + t * segSlope nt k q v := by
  unfold ZNet.Gp segSlope
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lin_add_right, lin_smul_right]
  unfold pick
  split_ifs with h1 h2 h3
  · ring
  · ring
  · have h0 : nt.s j = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    have := relu_segment hε (hloc j h0) ht
    rw [if_pos h3] at this
    rw [this]
    ring
  · have h0 : nt.s j = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    have := relu_segment hε (hloc j h0) ht
    rw [if_neg h3] at this
    rw [this]
    ring

lemma hloc_mono (nt : ZNet N h₁ h₂) (q v : Point N) {ε ε' : ℝ} (hε' : 0 < ε') (hle : ε' ≤ ε)
    (hloc : ∀ j, nt.s j = 0 → |ε * lin (nt.A j) v| < |lin (nt.A j) q| ∨
      (lin (nt.A j) q = 0 ∧ ε * lin (nt.A j) v = 0)) :
    ∀ j, nt.s j = 0 → |ε' * lin (nt.A j) v| < |lin (nt.A j) q| ∨
      (lin (nt.A j) q = 0 ∧ ε' * lin (nt.A j) v = 0) := by
  intro j hj
  have hε : 0 < ε := lt_of_lt_of_le hε' hle
  rcases hloc j hj with h | ⟨h1, h2⟩
  · left
    refine lt_of_le_of_lt ?_ h
    rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_pos hε']
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  · right
    refine ⟨h1, ?_⟩
    rcases mul_eq_zero.1 h2 with h0 | h0
    · exact absurd h0 hε.ne'
    · rw [h0, mul_zero]

/-- Second difference of `rest`: all neurons except `k0` contribute nonpositively. -/
theorem rest_second_diff_le_single (nt : ZNet N h₁ h₂) (q v : Point N) {ε : ℝ} (hε : 0 < ε)
    (hloc : ∀ j, nt.s j = 0 → |ε * lin (nt.A j) v| < |lin (nt.A j) q| ∨
      (lin (nt.A j) q = 0 ∧ ε * lin (nt.A j) v = 0))
    (k0 : Fin h₂) (hT : nt.Tp k0 = 0)
    (hneg : ∀ k, nt.Tp k = 0 → k ≠ k0 → nt.d k ≤ 0) :
    nt.rest (q + ε • v) + nt.rest (q - ε • v) - 2 * nt.rest q ≤
      nt.d k0 * (relu (nt.Gp k0 q + ε * segSlope nt k0 q v) +
        relu (nt.Gp k0 q - ε * segSlope nt k0 q v) - 2 * relu (nt.Gp k0 q)) := by
  classical
  have hp : ∀ k, nt.Gp k (q + ε • v) = nt.Gp k q + ε * segSlope nt k q v := fun k =>
    Gp_segment nt k q v hε hloc (by rw [abs_of_pos hε])
  have hm : ∀ k, nt.Gp k (q - ε • v) = nt.Gp k q - ε * segSlope nt k q v := fun k => by
    have := Gp_segment nt k q v hε hloc (t := -ε) (by rw [abs_neg, abs_of_pos hε])
    rw [neg_smul, ← sub_eq_add_neg] at this
    rw [this]
    ring
  have hsum : nt.d k0 * (relu (nt.Gp k0 q + ε * segSlope nt k0 q v) +
        relu (nt.Gp k0 q - ε * segSlope nt k0 q v) - 2 * relu (nt.Gp k0 q)) =
      ∑ k, (if k = k0 then nt.d k0 * (relu (nt.Gp k0 q + ε * segSlope nt k0 q v) +
        relu (nt.Gp k0 q - ε * segSlope nt k0 q v) - 2 * relu (nt.Gp k0 q)) else 0) := by
    rw [Finset.sum_ite_eq' Finset.univ k0, if_pos (Finset.mem_univ k0)]
  rw [hsum]
  unfold ZNet.rest
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [hp k, hm k]
  by_cases hk : k = k0
  · subst hk
    rw [if_pos rfl]
    have hpk : ∀ u w : ℝ, pick (nt.Tp k) u w = w := fun u w => by
      unfold pick
      rw [hT, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0)]
    rw [hpk, hpk, hpk]
    apply le_of_eq
    ring
  · rw [if_neg hk]
    unfold pick
    split_ifs with h1 h2
    · apply le_of_eq
      ring
    · simp
    · have h0 : nt.Tp k = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
      have hd := hneg k h0 hk
      have hmid := relu_midpoint (nt.Gp k q + ε * segSlope nt k q v)
        (nt.Gp k q - ε * segSlope nt k q v) (nt.Gp k q) (by ring)
      have := mul_le_mul_of_nonpos_left hmid hd
      linarith

lemma Maximum_tie_add (a b : Fin 4) (hab : a ≠ b) (q : Point 4)
    (hmax : ∀ i, q i ≤ q a) {ε : ℝ} (hε : 0 ≤ ε) :
    Maximum 4 (q + ε • (unitVec a - unitVec b)) = q a + ε := by
  refine Maximum_eq_of _ _ a ?_ fun i => ?_
  · simp [unitVec_apply, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, unitVec_apply]
    have := hmax i
    split_ifs <;> nlinarith

lemma Maximum_tie_sub (a b : Fin 4) (hab : a ≠ b) (q : Point 4) (hq : q a = q b)
    (hmax : ∀ i, q i ≤ q a) {ε : ℝ} (hε : 0 ≤ ε) :
    Maximum 4 (q - ε • (unitVec a - unitVec b)) = q a + ε := by
  refine Maximum_eq_of _ _ b ?_ fun i => ?_
  · simp [unitVec_apply, hab.symm, hq]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply]
    have := hmax i
    split_ifs <;> nlinarith

/-- **Crease points.** -/
theorem crease_point (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (a b : Fin 4) (hab : a ≠ b) (q : Point 4) (hq : q a = q b) (hmax : ∀ i, q i ≤ q a)
    (hgen : ∀ j, net.s j = 0 → lin (net.A j) q ≠ 0 ∨ net.A j a = net.A j b) :
    net.Tp k0 = 0 ∧ 0 < net.d k0 ∧ net.Gp k0 q = 0 ∧
      ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε0 →
        net.Gp k0 (q + ε • (unitVec a - unitVec b)) ≠ 0 := by
  classical
  set v : Point 4 := unitVec a - unitVec b with hv
  have hlv : ∀ j, lin (net.A j) v = net.A j a - net.A j b := by
    intro j
    rw [hv, lin_sub_right, lin_unitVec, lin_unitVec]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, lin (net.A j) q ≠ 0 →
      |ε * lin (net.A j) v| < |lin (net.A j) q| := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hq0 : lin (net.A j) q = 0
    · exact Filter.eventually_of_forall fun ε hne => absurd hq0 hne
    · exact (eventually_small (lin (net.A j) v) (abs_pos.2 hq0)).mono fun ε hε _ => hε
  obtain ⟨ε0, hε0, hε0pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hε0pos' : (0 : ℝ) < ε0 := hε0pos
  have hloc0 : ∀ j, net.s j = 0 → |ε0 * lin (net.A j) v| < |lin (net.A j) q| ∨
      (lin (net.A j) q = 0 ∧ ε0 * lin (net.A j) v = 0) := by
    intro j hs
    by_cases hq0 : lin (net.A j) q = 0
    · right
      refine ⟨hq0, ?_⟩
      rcases hgen j hs with hne | he
      · exact absurd hq0 hne
      · rw [hlv, he]
        ring
    · exact Or.inl (hε0 j hq0)
  have hr := (net.max_plus h).2
  have hdiff : ∀ ε : ℝ, 0 < ε →
      net.rest (q + ε • v) + net.rest (q - ε • v) - 2 * net.rest q = 2 * ε := by
    intro ε hε
    rw [← hr, ← hr, ← hr, Maximum_tie_add a b hab q hmax hε.le,
      Maximum_tie_sub a b hab q hq hmax hε.le,
      Maximum_eq_of q (q a) a rfl hmax]
    ring
  -- the neuron `k0` is stationary with positive output weight
  have hA : net.Tp k0 = 0 ∧ 0 < net.d k0 := by
    by_contra hno
    have hneg : ∀ k, net.Tp k = 0 → net.d k ≤ 0 := by
      intro k hT
      by_contra hd
      push_neg at hd
      have := hk0 k hT hd
      subst this
      exact hno ⟨hT, hd⟩
    have key := rest_second_diff_le net q v ε0 hloc0 hneg
    have := hdiff ε0 hε0pos'
    linarith
  obtain ⟨hT, hd⟩ := hA
  set G := net.Gp k0 q with hG
  set g := segSlope net k0 q v with hg
  have hD : ∀ ε : ℝ, 0 < ε → ε ≤ ε0 →
      0 < relu (G + ε * g) + relu (G - ε * g) - 2 * relu G := by
    intro ε hε hle
    have hloc := hloc_mono net q v hε hle hloc0
    have key := rest_second_diff_le_single net q v hε hloc k0 hT (fun k hTk hne => by
      by_contra hdk
      push_neg at hdk
      exact hne (hk0 k hTk hdk))
    rw [hdiff ε hε] at key
    by_contra hnp
    push_neg at hnp
    have := mul_nonpos_of_nonneg_of_nonpos hd.le hnp
    linarith
  have hG0 : G = 0 := by
    by_contra hne
    have hGpos : 0 < |G| := abs_pos.2 hne
    have hden : 0 < 2 * (|g| + 1) := by positivity
    set ε := min ε0 (|G| / (2 * (|g| + 1))) with hεdef
    have hεpos : 0 < ε := lt_min hε0pos' (div_pos hGpos hden)
    have hεle : ε ≤ ε0 := min_le_left _ _
    have hε2 : ε ≤ |G| / (2 * (|g| + 1)) := min_le_right _ _
    have hsmall : |ε * g| < |G| := by
      rw [abs_mul, abs_of_pos hεpos]
      have h1 : ε * (2 * (|g| + 1)) ≤ |G| := (le_div_iff hden).1 hε2
      have h2 : 0 ≤ |g| := abs_nonneg g
      nlinarith
    have hz := relu_second_diff_zero (α := G) (β := ε * g) (Or.inl hsmall)
    have := hD ε hεpos hεle
    linarith
  refine ⟨hT, hd, hG0, ε0, hε0pos', fun ε hε hle hz => ?_⟩
  have hloc := hloc_mono net q v hε hle hloc0
  have hseg := Gp_segment net k0 q v hε hloc (t := ε) (by rw [abs_of_pos hε])
  rw [hz, ← hG, ← hg, hG0, zero_add] at hseg
  have hg0 : g = 0 := by
    rcases mul_eq_zero.1 hseg.symm with h0 | h0
    · exact absurd h0 hε.ne'
    · exact h0
  have := hD ε hε hle
  rw [hG0, hg0] at this
  simp [relu] at this

end MaxCaterpillar.Fiber.WipTwoGate73.R1R
