import research.sN.wip_counts.relay73.Vertex

/-! # relay73 / OneSided: the one-sided lock at vertex rays (sub-step `a3e` of F3, partial)

Setting as in `Vertex.lean`: `u` a class (`Σu = -1`), `y₀` a point of its open facet,
`Ω_c(u) ≠ 0`, the local comparator `Gp_c / Ω_c = F / K` with `K > 0`. On the band side
(`F < 0`) `band_lock` locks `Gp_m = -β F / K`, `β = τ_m - Ω_m(u) ≠ 0`.

1. **No isolated kink below a facet** (`kink_below`): a crossing of `m` at `t < 0` inside the
   zone, where neither `n` nor `c` crosses, contradicts the affinity of the output.
2. **The lock is one-sided** (`onesided_line`). If `Gp_n(y₀) ≠ 0`, then along every non-band
   line `y₀ + εv` (`F = k'ε > 0`) the far field `Gp_m` vanishes for small `ε > 0`. Proof: below
   the facet, `m` would cross at `t₁ = -Gp_m/β < 0` alone (`c` does not cross on the non-band
   side, `n` not near `t = 0`), so `Gp_m β ≤ 0`; above the facet, `m` would cross at
   `-Gp_m/τ_m > 0` alone, so `Gp_m τ_m ≥ 0`, and on a band line the same test gives
   `β τ_m > 0`; if `τ_m = 0`, `OneGateAt` gives one sign of `Gp_m`, which the band line fixes to
   the sign of `β`. In every case `Gp_m = 0`.
   (`gpm_zero_of_band`: `Gp_m(y₀) = 0` at every facet point with a band line.)
3. **Vertex of the wrong type** (`vertex_wrong_core`). At `y* = vtx u a` with
   `F = max(x_i,x_j) - max(x_a,x_b)` (the vertex ray `-e_a` in the second pair), the band cone
   `{max(h_i,h_j) < h_b}` is convex, so `vertex_core` does not apply. With `Gp_n(y*) ≠ 0` the
   one-sided lock gives `Gp_m = 0` on the lines `-w₁, -w₂, -(w₁+w₂)`
   (`w₁ = 2e_b + e_i`, `w₂ = 2e_b + e_j`, all lifted into `u·y = 0`), while `band_lock` gives
   `Gp_m = εβ/K, εβ/K, 3εβ/K` on `w₁, w₂, w₁ + w₂`. The odd part of the hinge sum `Gp_m` at `y*`
   is linear (`hs_locOddLin`): `β/K + β/K = 3β/K`, so `β = 0`: contradiction.
4. **Assembly** (`vertex_pair_core`, `onesided73_full`, `onesided73`). For an exact `(7,3)`
   network with `OneGateEnd`, with the roles and the comparator of `comparator73`: if a vertex
   point `y* = -eᵢ + (-uᵢ)·1` lies on the open facet of `u` and `Ω_c(u) ≠ 0`, then
   `Gp_m(y*) = Gp_n(y*) = 0` (right type: `vertex73`; wrong type: item 3), and the comparator
   identity `d_n Gp_n + d_m pick(τ_m, Gp_m, σ(Gp_m)) = max(x_r, x_s)` at `y*` gives `uᵢ = 0`.
   Headline (`onesided73`): **a vertex ray `-eᵢ` in the open facet of `u` with `uᵢ ≠ 0` forces
   `Ω_c(u) = 0`.**

What this leaves of R2 (see `HANDOFF.md`/`LOG.md`): extreme classes whose open facet contains
vertex rays only at coordinates with `uᵢ = 0` (there `Gp_n(y*) = Gp_m(y*) = Gp_c(y*) = 0` and
`y* = -eᵢ`), and `z = 3` wedge facets containing no vertex ray.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipRelay73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2 MaxCaterpillar.Fiber.WipNormal73z2.R1S73

variable {h₁ : ℕ}

/-! ## Below a facet: no isolated kink of `m` -/

/-- **No isolated kink below a facet.** If `m` crosses zero at `t < 0` on the diagonal below a
facet point, inside the zone (every other class below `t`), with nonzero slope, while `n` and
`c` do not cross at `t`, the output is not affine: contradiction. -/
theorem kink_below (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hdm : nt.d m ≠ 0)
    {u y : Point 4} (hf : OnFacet nt u y) {t : ℝ} (ht : t < 0)
    (hz : ∀ j, nt.s j ≠ 0 → fhat nt j ≠ u → lin (fhat nt j) y < t)
    (hβ : nt.Tp m - Omega nt m u ≠ 0)
    (hm : nt.Gp m y + t * (nt.Tp m - Omega nt m u) = 0)
    (hn : nt.Gp n y + t * (nt.Tp n - Omega nt n u) ≠ 0)
    (hc : nt.Gp c y + t * (nt.Tp c - Omega nt c u) ≠ 0) : False := by
  have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, nt.s j ≠ 0 → fhat nt j ≠ u →
      lin (fhat nt j) y < t - δ := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : nt.s j ≠ 0 ∧ fhat nt j ≠ u
    · have hpos : 0 < t - lin (fhat nt j) y := by linarith [hz j hj.1 hj.2]
      filter_upwards [eventually_small 1 hpos, self_mem_nhdsWithin] with δ hδ hδ0
      intro _ _
      have hδ0' : (0 : ℝ) < δ := hδ0
      rw [mul_one, abs_of_pos hδ0'] at hδ
      linarith
    · exact Filter.eventually_of_forall fun δ h1 h2 => absurd ⟨h1, h2⟩ hj
  have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ -t := by
    have hpos : 0 < -t := by linarith
    filter_upwards [eventually_small 1 hpos, self_mem_nhdsWithin] with δ hδ hδ0
    have hδ0' : (0 : ℝ) < δ := hδ0
    rw [mul_one, abs_of_pos hδ0'] at hδ
    exact hδ.le
  obtain ⟨δ, ⟨⟨⟨⟨hzδ, hδle⟩, hδn⟩, hδc⟩, hδ0⟩⟩ :=
    ((((e1.and e2).and (eventually_small (nt.Tp n - Omega nt n u) (abs_pos.2 hn))).and
      (eventually_small (nt.Tp c - Omega nt c u) (abs_pos.2 hc))).and
      self_mem_nhdsWithin).exists
  have hδ : (0 : ℝ) < δ := hδ0
  have hzone : ∀ s, t - δ ≤ s → s ≤ t + δ →
      ∀ k, preact nt k (y + diag s) = nt.Gp k y + s * (nt.Tp k - Omega nt k u) := by
    intro s h1 h2 k
    refine preact_below nt hf (by linarith) (fun j hj he => ?_) k
    linarith [hzδ j hj he]
  have hM : ∀ s, nt.eval (y + diag s) = Maximum 4 y + s := fun s => by
    rw [h, Maximum_add_diag]
  have hsd : ∀ k, nt.d k * (relu ((nt.Gp k y + t * (nt.Tp k - Omega nt k u)) +
      δ * (nt.Tp k - Omega nt k u)) + relu ((nt.Gp k y + t * (nt.Tp k - Omega nt k u)) -
      δ * (nt.Tp k - Omega nt k u)) - 2 * relu (nt.Gp k y + t * (nt.Tp k - Omega nt k u))) =
      nt.d k * relu (preact nt k (y + diag (t + δ))) +
        nt.d k * relu (preact nt k (y + diag (t - δ))) -
        2 * (nt.d k * relu (preact nt k (y + diag t))) := by
    intro k
    rw [hzone (t + δ) (by linarith) le_rfl k, hzone (t - δ) le_rfl (by linarith) k,
      hzone t (by linarith) (by linarith) k]
    ring_nf
  have htot : ∑ k, nt.d k * (relu ((nt.Gp k y + t * (nt.Tp k - Omega nt k u)) +
      δ * (nt.Tp k - Omega nt k u)) + relu ((nt.Gp k y + t * (nt.Tp k - Omega nt k u)) -
      δ * (nt.Tp k - Omega nt k u)) - 2 * relu (nt.Gp k y + t * (nt.Tp k - Omega nt k u))) =
      0 := by
    rw [Finset.sum_congr rfl fun k _ => hsd k, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have a1 := hM (t + δ)
    have a2 := hM (t - δ)
    have a3 := hM t
    rw [eval_eq_preact] at a1 a2 a3
    rw [a1, a2, a3]
    ring
  rw [sum3 _ hnm hnc hmc] at htot
  have hn' := relu_second_zero hn hδn
  have hc' := relu_second_zero hc hδc
  have hm' : relu ((nt.Gp m y + t * (nt.Tp m - Omega nt m u)) + δ * (nt.Tp m - Omega nt m u)) +
      relu ((nt.Gp m y + t * (nt.Tp m - Omega nt m u)) - δ * (nt.Tp m - Omega nt m u)) -
      2 * relu (nt.Gp m y + t * (nt.Tp m - Omega nt m u)) = δ * |nt.Tp m - Omega nt m u| := by
    rw [hm]
    exact relu_second_kink δ _ hδ
  rw [hn', hc', hm', mul_zero, mul_zero, zero_add, add_zero] at htot
  rcases mul_eq_zero.1 htot with h0 | h0
  · exact hdm h0
  · rcases mul_eq_zero.1 h0 with h1 | h1
    · exact hδ.ne' h1
    · exact hβ (abs_eq_zero.1 h1)

/-! ## Limits along a line -/

lemma tendsto_line (f : Point 4 → ℝ) (hc : Continuous f) (y0 v : Point 4) :
    Tendsto (fun ε : ℝ => f (y0 + ε • v)) (𝓝[>] 0) (𝓝 (f y0)) := by
  have hc' : Continuous (fun ε : ℝ => f (y0 + ε • v)) :=
    hc.comp (continuous_const.add (continuous_id.smul continuous_const))
  have h0 := hc'.tendsto 0
  simp only [zero_smul, add_zero] at h0
  exact h0.mono_left nhdsWithin_le_nhds

/-- **`Gp_m` vanishes at a facet point with a band line** (limit of the band lock). -/
theorem gpm_zero_of_band (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hdn : 0 ≤ nt.d n) (hdc : 0 < nt.d c)
    (hTc : nt.Tp c = 0) {u y0 : Point 4} (hf : OnFacet nt u y0) (hΩ : Omega nt c u ≠ 0)
    {K : ℝ} (hK : 0 < K) {F : Point 4 → ℝ} (hcomp : ∀ x, nt.Gp c x / Omega nt c u = F x / K)
    {w : Point 4} (hw : lin u w = 0) {k : ℝ} (hk : 0 < k)
    (hF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (y0 + ε • w) = -(k * ε)) :
    nt.Gp m y0 = 0 := by
  have hB := band_lock nt h hnm hnc hmc hdn hdc hTc hf hΩ hK hcomp hw hk hF
  have ht1 := tendsto_line (nt.Gp m) (continuous_Gp nt m) y0 w
  have hc2 : Continuous (fun ε : ℝ => k * ε * (nt.Tp m - Omega nt m u) / K) :=
    ((continuous_const.mul continuous_id).mul continuous_const).div_const _
  have ht2 : Tendsto (fun ε : ℝ => k * ε * (nt.Tp m - Omega nt m u) / K) (𝓝[>] 0) (𝓝 0) := by
    have h0 := hc2.tendsto 0
    simp only [mul_zero, zero_mul, zero_div] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have ht3 : Tendsto (fun ε : ℝ => nt.Gp m (y0 + ε • w)) (𝓝[>] 0) (𝓝 0) :=
    ht2.congr' (hB.mono fun ε hε => hε.2.symm)
  exact tendsto_nhds_unique ht1 ht3

/-! ## The one-sided lock -/

/-- **The lock is one-sided.** With `Gp_n(y₀) ≠ 0`, a band line `y₀ + εw` (`F = -kε`) and a
non-band line `y₀ + εv` (`F = k'ε`), both in `u·y = 0`: `Gp_m(y₀ + εv) = 0` for small
`ε > 0`. -/
theorem onesided_line (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hdn : 0 ≤ nt.d n) (hdc : 0 < nt.d c)
    (hTc : nt.Tp c = 0) (hdm : nt.d m ≠ 0) (hog : OneGateAt nt m)
    {u y0 : Point 4} (hf : OnFacet nt u y0) (hΩ : Omega nt c u ≠ 0)
    {K : ℝ} (hK : 0 < K) {F : Point 4 → ℝ} (hcomp : ∀ x, nt.Gp c x / Omega nt c u = F x / K)
    (hn0 : nt.Gp n y0 ≠ 0)
    {w : Point 4} (hw : lin u w = 0) {k : ℝ} (hk : 0 < k)
    (hFw : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (y0 + ε • w) = -(k * ε))
    {v : Point 4} (hv : lin u v = 0) {k' : ℝ} (hk' : 0 < k')
    (hFv : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (y0 + ε • v) = k' * ε) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), nt.Gp m (y0 + ε • v) = 0 := by
  have hB := band_lock nt h hnm hnc hmc hdn hdc hTc hf hΩ hK hcomp hw hk hFw
  have hG0 := gpm_zero_of_band nt h hnm hnc hmc hdn hdc hTc hf hΩ hK hcomp hw hk hFw
  set β := nt.Tp m - Omega nt m u
  obtain ⟨ε1, hb1, hε1⟩ := (hB.and self_mem_nhdsWithin).exists
  have hε1' : (0 : ℝ) < ε1 := hε1
  have hβ : β ≠ 0 := hb1.1
  have hv1 : nt.Gp m (y0 + ε1 • w) = k * ε1 * β / K := hb1.2
  -- the band line fixes the sign of `β τ_m`
  have hsign : nt.Tp m ≠ 0 → 0 < β * nt.Tp m := by
    intro hT
    rcases lt_or_gt_of_ne (mul_ne_zero hβ hT) with hneg | hpos
    · exfalso
      have hτ2 : 0 < nt.Tp m ^ 2 := by positivity
      have hγ : 0 < -(k * β / (K * nt.Tp m)) := by
        have e : -(k * β / (K * nt.Tp m)) = k * (-(β * nt.Tp m)) / (K * nt.Tp m ^ 2) := by
          field_simp
          ring
        rw [e]
        exact div_pos (mul_pos hk (neg_pos.2 hneg)) (mul_pos hK hτ2)
      refine kink_line nt h hnm hnc hmc hdm hTc hf hw hT hn0 hγ ?_
      filter_upwards [hB] with ε hε
      rw [hε.2]
      field_simp
      ring
    · exact hpos
  -- limits along the non-band line
  have hGm : Tendsto (fun ε : ℝ => nt.Gp m (y0 + ε • v)) (𝓝[>] 0) (𝓝 0) := by
    have h0 := tendsto_line (nt.Gp m) (continuous_Gp nt m) y0 v
    rwa [hG0] at h0
  have hGn := tendsto_line (nt.Gp n) (continuous_Gp nt n) y0 v
  have ht1 : Tendsto (fun ε : ℝ => -nt.Gp m (y0 + ε • v) / β) (𝓝[>] 0) (𝓝 0) := by
    have h0 := hGm.neg.div_const β
    rwa [neg_zero, zero_div] at h0
  have ht2 : Tendsto (fun ε : ℝ => -nt.Gp m (y0 + ε • v) / nt.Tp m) (𝓝[>] 0) (𝓝 0) := by
    have h0 := hGm.neg.div_const (nt.Tp m)
    rwa [neg_zero, zero_div] at h0
  have hzA : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, nt.s j ≠ 0 → fhat nt j ≠ u →
      lin (fhat nt j) (y0 + ε • v) < -nt.Gp m (y0 + ε • v) / β := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : nt.s j ≠ 0 ∧ fhat nt j ≠ u
    · have hneg : lin (fhat nt j) y0 < 0 := (hf.2 j hj.1).resolve_left hj.2
      have hT := (tendsto_line (lin (fhat nt j)) (WipZ5.continuous_lin4 _) y0 v).sub ht1
      rw [sub_zero] at hT
      filter_upwards [hT.eventually (gt_mem_nhds hneg)] with ε hε
      intro _ _
      linarith
    · exact Filter.eventually_of_forall fun ε h1 h2 => absurd ⟨h1, h2⟩ hj
  have hnA : ∀ᶠ ε in 𝓝[>] (0 : ℝ), nt.Gp n (y0 + ε • v) +
      -nt.Gp m (y0 + ε • v) / β * (nt.Tp n - Omega nt n u) ≠ 0 := by
    have hT := hGn.add (ht1.mul_const (nt.Tp n - Omega nt n u))
    rw [zero_mul, add_zero] at hT
    exact hT.eventually_ne hn0
  have hnB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), nt.Gp n (y0 + ε • v) +
      -nt.Gp m (y0 + ε • v) / nt.Tp m * nt.Tp n ≠ 0 := by
    have hT := hGn.add (ht2.mul_const (nt.Tp n))
    rw [zero_mul, add_zero] at hT
    exact hT.eventually_ne hn0
  filter_upwards [hFv, hzA, hnA, hnB, zone_eventually nt hf v 0, self_mem_nhdsWithin] with
    ε hFε hzε hn1 hn2 hz0 hε0
  have hε : (0 : ℝ) < ε := hε0
  have hfac : OnFacet nt u (y0 + ε • v) := onFacet_line nt hf hv (by rw [mul_zero]) hz0
  -- no crossing of `m` below the facet
  have hbelow : nt.Gp m (y0 + ε • v) * β ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    have hq : 0 < nt.Gp m (y0 + ε • v) / β := by
      have e : nt.Gp m (y0 + ε • v) / β = nt.Gp m (y0 + ε • v) * β / β ^ 2 := by
        field_simp
        ring
      rw [e]
      exact div_pos hpos (by positivity)
    have ht1n : -nt.Gp m (y0 + ε • v) / β < 0 := by rw [neg_div]; linarith
    refine kink_below nt h hnm hnc hmc hdm hfac ht1n hzε hβ ?_ hn1 ?_
    · field_simp
    · have h2 := hcomp (y0 + ε • v)
      rw [hFε, div_eq_iff hΩ] at h2
      rw [h2, hTc, zero_sub]
      have e : k' * ε / K * Omega nt c u + -nt.Gp m (y0 + ε • v) / β * -Omega nt c u =
          Omega nt c u * (k' * ε / K + nt.Gp m (y0 + ε • v) / β) := by ring
      rw [e]
      exact mul_ne_zero hΩ (ne_of_gt (add_pos (div_pos (mul_pos hk' hε) hK) hq))
  -- no crossing of `m` above the facet
  have habove : nt.Tp m ≠ 0 → 0 ≤ nt.Gp m (y0 + ε • v) * nt.Tp m := by
    intro hT
    by_contra hneg
    push_neg at hneg
    have ht2p : 0 < -nt.Gp m (y0 + ε • v) / nt.Tp m := by
      have e : -nt.Gp m (y0 + ε • v) / nt.Tp m =
          -(nt.Gp m (y0 + ε • v) * nt.Tp m) / nt.Tp m ^ 2 := by
        field_simp
        ring
      rw [e]
      exact div_pos (neg_pos.2 hneg) (by positivity)
    refine kink_above nt h hnm hnc hmc hdm hTc hfac ht2p hT ?_ hn2
    field_simp
  by_cases hT : nt.Tp m = 0
  · rcases hog with hT' | ⟨-, hpos | hneg⟩
    · exact absurd hT hT'
    · have hβp : 0 < β := by
        have h3 := hpos (y0 + ε1 • w)
        rw [hv1] at h3
        rcases lt_or_gt_of_ne hβ with hb | hb
        · exfalso
          have : k * ε1 * β / K < 0 :=
            div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hk hε1') hb) hK
          linarith
        · exact hb
      have h3 := hpos (y0 + ε • v)
      have h4 : nt.Gp m (y0 + ε • v) ≤ 0 := by
        by_contra hc
        push_neg at hc
        have := mul_pos hc hβp
        linarith
      linarith
    · have hβn : β < 0 := by
        have h3 := hneg (y0 + ε1 • w)
        rw [hv1] at h3
        rcases lt_or_gt_of_ne hβ with hb | hb
        · exact hb
        · exfalso
          have : 0 < k * ε1 * β / K := div_pos (mul_pos (mul_pos hk hε1') hb) hK
          linarith
      have h3 := hneg (y0 + ε • v)
      have h4 : 0 ≤ nt.Gp m (y0 + ε • v) := by
        by_contra hc
        push_neg at hc
        have := mul_pos_of_neg_of_neg hc hβn
        linarith
      linarith
  · have h1 := hsign hT
    have h2 := habove hT
    have hprod : nt.Gp m (y0 + ε • v) * β * (nt.Gp m (y0 + ε • v) * nt.Tp m) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hbelow h2
    by_contra hne
    have hsq : 0 < nt.Gp m (y0 + ε • v) ^ 2 := by positivity
    have : 0 < nt.Gp m (y0 + ε • v) ^ 2 * (β * nt.Tp m) := mul_pos hsq h1
    nlinarith

/-! ## The vertex of the wrong type -/

/-- Coordinates of a lifted step from a vertex point. -/
lemma vtx_step_apply (u v : Point 4) (a : Fin 4) (ε : ℝ) (k : Fin 4) :
    (vtx u a + ε • liftU u v) k =
      (-(if k = a then (1 : ℝ) else 0) + ε * v k) + (-(u a) + ε * lin u v) := by
  simp only [vtx, liftU, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, uv_apply, diag]
  ring

/-- The comparator near a vertex point of the second pair. -/
lemma F_vtx2 (u v : Point 4) {i j a b : Fin 4} (hia : i ≠ a) (hja : j ≠ a) (hab : a ≠ b)
    (ε : ℝ) :
    max ((vtx u a + ε • liftU u v) i) ((vtx u a + ε • liftU u v) j) -
        max ((vtx u a + ε • liftU u v) a) ((vtx u a + ε • liftU u v) b) =
      max (ε * v i) (ε * v j) - max (-1 + ε * v a) (ε * v b) := by
  rw [vtx_step_apply u v a ε i, vtx_step_apply u v a ε j, vtx_step_apply u v a ε a,
    vtx_step_apply u v a ε b, max_add_add_right, max_add_add_right, if_pos rfl, if_neg hia,
    if_neg hja, if_neg hab.symm]
  simp only [neg_zero, zero_add]
  ring

/-- **Vertex ray of the wrong type.** `y* = vtx u a` on the open facet of `u`, the local
comparator `F = max(x_i,x_j) - max(x_a,x_b)` with `Gp_c / Ω_c = F / K`, `K > 0`, and
`Gp_n(y*) ≠ 0`: contradiction. -/
theorem vertex_wrong_core (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hdn : 0 ≤ nt.d n) (hdc : 0 < nt.d c)
    (hTc : nt.Tp c = 0) (hdm : nt.d m ≠ 0) (hog : OneGateAt nt m)
    {i j a b : Fin 4} (hij : i ≠ j) (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b)
    (hab : a ≠ b)
    {F : Point 4 → ℝ} (hF : ∀ x, F x = max (x i) (x j) - max (x a) (x b))
    {u : Point 4} (hu : ∑ k, u k = -1) (hf : OnFacet nt u (vtx u a))
    (hΩ : Omega nt c u ≠ 0) {K : ℝ} (hK : 0 < K)
    (hcomp : ∀ x, nt.Gp c x / Omega nt c u = F x / K)
    (hn0 : nt.Gp n (vtx u a) ≠ 0) : False := by
  obtain ⟨w1, hw1⟩ : ∃ v : Point 4, v = (2 : ℝ) • unitVec b + unitVec i := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ v : Point 4, v = (2 : ℝ) • unitVec b + unitVec j := ⟨_, rfl⟩
  have a1 : ∀ k, w1 k = 2 * (if k = b then 1 else 0) + (if k = i then 1 else 0) := fun k => by
    rw [hw1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, uv_apply, uv_apply]
  have a2 : ∀ k, w2 k = 2 * (if k = b then 1 else 0) + (if k = j then 1 else 0) := fun k => by
    rw [hw2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, uv_apply, uv_apply]
  have c1i : w1 i = 1 := by rw [a1, if_neg hib, if_pos rfl]; ring
  have c1j : w1 j = 0 := by rw [a1, if_neg hjb, if_neg hij.symm]; ring
  have c1a : w1 a = 0 := by rw [a1, if_neg hab, if_neg hia.symm]; ring
  have c1b : w1 b = 2 := by rw [a1, if_pos rfl, if_neg hib.symm]; ring
  have c2i : w2 i = 0 := by rw [a2, if_neg hib, if_neg hij]; ring
  have c2j : w2 j = 1 := by rw [a2, if_neg hjb, if_pos rfl]; ring
  have c2a : w2 a = 0 := by rw [a2, if_neg hab, if_neg hja.symm]; ring
  have c2b : w2 b = 2 := by rw [a2, if_pos rfl, if_neg hjb.symm]; ring
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 (1 / 8) :=
    Ioo_mem_nhdsWithin_Ioi ⟨le_rfl, by norm_num⟩
  -- values of the local comparator on the six test lines
  have F1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (vtx u a + ε • liftU u w1) = -(1 * ε) := by
    filter_upwards [hsmall] with ε hε
    obtain ⟨h0, h1⟩ := hε
    rw [hF, F_vtx2 u w1 hia hja hab, c1i, c1j, c1a, c1b]
    simp only [max_def]
    split_ifs <;> linarith
  have F2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (vtx u a + ε • liftU u w2) = -(1 * ε) := by
    filter_upwards [hsmall] with ε hε
    obtain ⟨h0, h1⟩ := hε
    rw [hF, F_vtx2 u w2 hia hja hab, c2i, c2j, c2a, c2b]
    simp only [max_def]
    split_ifs <;> linarith
  have F3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (vtx u a + ε • liftU u (w1 + w2)) = -(3 * ε) := by
    filter_upwards [hsmall] with ε hε
    obtain ⟨h0, h1⟩ := hε
    rw [hF, F_vtx2 u (w1 + w2) hia hja hab]
    simp only [Pi.add_apply, c1i, c1j, c1a, c1b, c2i, c2j, c2a, c2b, max_def]
    split_ifs <;> linarith
  have G1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (vtx u a + ε • liftU u (-w1)) = 2 * ε := by
    filter_upwards [hsmall] with ε hε
    obtain ⟨h0, h1⟩ := hε
    rw [hF, F_vtx2 u (-w1) hia hja hab]
    simp only [Pi.neg_apply, c1i, c1j, c1a, c1b, max_def]
    split_ifs <;> linarith
  have G2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (vtx u a + ε • liftU u (-w2)) = 2 * ε := by
    filter_upwards [hsmall] with ε hε
    obtain ⟨h0, h1⟩ := hε
    rw [hF, F_vtx2 u (-w2) hia hja hab]
    simp only [Pi.neg_apply, c2i, c2j, c2a, c2b, max_def]
    split_ifs <;> linarith
  have G3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (vtx u a + ε • liftU u (-(w1 + w2))) = 3 * ε := by
    filter_upwards [hsmall] with ε hε
    obtain ⟨h0, h1⟩ := hε
    rw [hF, F_vtx2 u (-(w1 + w2)) hia hja hab]
    simp only [Pi.neg_apply, Pi.add_apply, c1i, c1j, c1a, c1b, c2i, c2j, c2a, c2b, max_def]
    split_ifs <;> linarith
  -- band lock on `w₁, w₂, w₁ + w₂`; one-sided zero on their negatives
  have B1 := band_lock nt h hnm hnc hmc hdn hdc hTc hf hΩ hK hcomp (lin_liftU hu w1) one_pos F1
  have B2 := band_lock nt h hnm hnc hmc hdn hdc hTc hf hΩ hK hcomp (lin_liftU hu w2) one_pos F2
  have B3 := band_lock nt h hnm hnc hmc hdn hdc hTc hf hΩ hK hcomp (lin_liftU hu (w1 + w2))
    (by norm_num : (0 : ℝ) < 3) F3
  have Z1 := onesided_line nt h hnm hnc hmc hdn hdc hTc hdm hog hf hΩ hK hcomp hn0
    (lin_liftU hu w1) one_pos F1 (lin_liftU hu (-w1)) two_pos G1
  have Z2 := onesided_line nt h hnm hnc hmc hdn hdc hTc hdm hog hf hΩ hK hcomp hn0
    (lin_liftU hu w1) one_pos F1 (lin_liftU hu (-w2)) two_pos G2
  have Z3 := onesided_line nt h hnm hnc hmc hdn hdc hTc hdm hog hf hΩ hK hcomp hn0
    (lin_liftU hu w1) one_pos F1 (lin_liftU hu (-(w1 + w2))) (by norm_num : (0 : ℝ) < 3) G3
  -- local odd linearity of `Gp_m` at the vertex point
  have hLO : LocOddLin (nt.Gp m) (vtx u a) :=
    (((locAff_lin (linPart nt m) (vtx u a)).locOddLin).add
      (WipZ5.hs_locOddLin nt.A (zeroW nt m) (vtx u a))).congr fun x => (Gp_split nt m x).symm
  obtain ⟨cv, hcv⟩ := hLO
  obtain ⟨ε0, ⟨⟨⟨⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, z1⟩, z2⟩, z3⟩, l1⟩, l2⟩, l3⟩, hε0⟩⟩ :=
    (((((((((B1.and B2).and B3).and Z1).and Z2).and Z3).and (hcv (liftU u w1))).and
      (hcv (liftU u w2))).and (hcv (liftU u (w1 + w2)))).and self_mem_nhdsWithin).exists
  have hε0' : (0 : ℝ) < ε0 := hε0
  have hβ : nt.Tp m - Omega nt m u ≠ 0 := b1.1
  rw [sub_liftU, b1.2, z1] at l1
  rw [sub_liftU, b2.2, z2] at l2
  rw [sub_liftU, b3.2, z3, liftU_add, lin_add_right] at l3
  rw [mul_add] at l3
  have k1 : ε0 * lin cv (liftU u w1) = ε0 * (nt.Tp m - Omega nt m u) / K := by rw [← l1]; ring
  have k2 : ε0 * lin cv (liftU u w2) = ε0 * (nt.Tp m - Omega nt m u) / K := by rw [← l2]; ring
  have k3 : ε0 * lin cv (liftU u w1) + ε0 * lin cv (liftU u w2) =
      3 * (ε0 * (nt.Tp m - Omega nt m u) / K) := by rw [← l3]; ring
  have hzero : ε0 * (nt.Tp m - Omega nt m u) / K = 0 := by linarith
  exact div_ne_zero (mul_ne_zero hε0'.ne' hβ) hK.ne' hzero

/-! ## Both vertex types for one local comparator -/

/-- **Vertex points of both pairs.** For the local comparator
`F = max(x_i,x_{i'}) - max(x_a,x_b)` with `Gp_c / Ω_c = F / K`, `K > 0`: at a vertex point of
the first pair (`vtx u i`) and at a vertex point of the second pair (`vtx u a`) on the open
facet of `u`, both `Gp_m` and `Gp_n` vanish. -/
theorem vertex_pair_core (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hdn : 0 ≤ nt.d n) (hdc : 0 < nt.d c)
    (hTc : nt.Tp c = 0) (hdm : nt.d m ≠ 0) (hog : OneGateAt nt m)
    {i i' a b : Fin 4} (hii' : i ≠ i') (hia : i ≠ a) (hib : i ≠ b) (hi'a : i' ≠ a)
    (hi'b : i' ≠ b) (hab : a ≠ b)
    {F : Point 4 → ℝ} (hF : ∀ x, F x = max (x i) (x i') - max (x a) (x b))
    {u : Point 4} (hu : ∑ k, u k = -1) (hΩ : Omega nt c u ≠ 0) {K : ℝ} (hK : 0 < K)
    (hcomp : ∀ x, nt.Gp c x / Omega nt c u = F x / K) :
    (OnFacet nt u (vtx u i) → nt.Gp m (vtx u i) = 0 ∧ nt.Gp n (vtx u i) = 0) ∧
      (OnFacet nt u (vtx u a) → nt.Gp m (vtx u a) = 0 ∧ nt.Gp n (vtx u a) = 0) := by
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 1 :=
    Ioo_mem_nhdsWithin_Ioi ⟨le_rfl, one_pos⟩
  obtain ⟨vq, hvq⟩ : ∃ v : Point 4, v = unitVec i' := ⟨_, rfl⟩
  have aqi : vq i = 0 := by rw [hvq, uv_apply, if_neg hii']
  have aqi' : vq i' = 1 := by rw [hvq, uv_apply, if_pos rfl]
  have aqa : vq a = 0 := by rw [hvq, uv_apply, if_neg hi'a.symm]
  have aqb : vq b = 0 := by rw [hvq, uv_apply, if_neg hi'b.symm]
  obtain ⟨w1, hw1⟩ : ∃ v : Point 4, v = (2 : ℝ) • unitVec b + unitVec i := ⟨_, rfl⟩
  have a1 : ∀ k, w1 k = 2 * (if k = b then 1 else 0) + (if k = i then 1 else 0) := fun k => by
    rw [hw1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, uv_apply, uv_apply]
  have c1i : w1 i = 1 := by rw [a1, if_neg hib, if_pos rfl]; ring
  have c1j : w1 i' = 0 := by rw [a1, if_neg hi'b, if_neg hii'.symm]; ring
  have c1a : w1 a = 0 := by rw [a1, if_neg hab, if_neg hia.symm]; ring
  have c1b : w1 b = 2 := by rw [a1, if_pos rfl, if_neg hib.symm]; ring
  refine ⟨fun hf => ⟨?_, ?_⟩, fun hf => ⟨?_, ?_⟩⟩
  · -- band line `-e_{i'}` at the vertex of the first pair
    have hFq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (vtx u i + ε • liftU u (-vq)) = -(1 * ε) := by
      filter_upwards [hsmall] with ε hε
      obtain ⟨_, h1⟩ := hε
      rw [hF, F_vtx u (-vq) hii' hia hib]
      simp only [Pi.neg_apply, aqi, aqi', aqa, aqb, max_def]
      split_ifs <;> linarith
    exact gpm_zero_of_band nt h hnm hnc hmc hdn hdc hTc hf hΩ hK hcomp (lin_liftU hu _) one_pos
      hFq
  · by_contra hne
    exact vertex_core nt h hnm hnc hmc hdn hdc hTc hdm hog hii' hia hib hi'a hi'b hab hF hu hf
      hΩ hK hcomp (Or.inr hne)
  · -- band line `2e_b + e_i` at the vertex of the second pair
    have hFw : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (vtx u a + ε • liftU u w1) = -(1 * ε) := by
      filter_upwards [hsmall] with ε hε
      obtain ⟨h0, h1⟩ := hε
      rw [hF, F_vtx2 u w1 hia hi'a hab, c1i, c1j, c1a, c1b]
      simp only [max_def]
      split_ifs <;> linarith
    exact gpm_zero_of_band nt h hnm hnc hmc hdn hdc hTc hf hΩ hK hcomp (lin_liftU hu _) one_pos
      hFw
  · by_contra hne
    exact vertex_wrong_core nt h hnm hnc hmc hdn hdc hTc hdm hog hii' hia hib hi'a hi'b hab hF
      hu hf hΩ hK hcomp hne

lemma pick_zero_zero (s : ℝ) : pick s 0 0 = 0 := by
  unfold pick
  split_ifs <;> rfl

/-- The second-pair maximum at a vertex point: `max(y*_r, y*_s) = -uᵢ`. -/
lemma max_vtx (u : Point 4) (i : Fin 4) {r s : Fin 4} (hrs : r ≠ s) :
    max ((-unitVec i + diag (-(u i)) : Point 4) r) ((-unitVec i + diag (-(u i)) : Point 4) s) =
      -(u i) := by
  simp only [Pi.add_apply, Pi.neg_apply, uv_apply, diag]
  by_cases hr : r = i
  · rw [if_pos hr, if_neg (fun e => hrs (hr.trans e.symm)), max_eq_right (by linarith)]
    ring
  · rw [if_neg hr]
    by_cases hs : s = i
    · rw [if_pos hs, max_eq_left (by linarith)]
      ring
    · rw [if_neg hs, max_self]
      ring

/-! ## The step theorem -/

/-- **F3 at vertex rays, full form (`a3e`, partial).** For an exact `(7,3)` network with
`OneGateEnd`, with the roles and the comparator of `comparator73`, the same witnesses carry:
the clause of `unlocked73`, the clause of `vertex73`, the **vertex zero clause** (a vertex point
`y* = -eᵢ + (-uᵢ)·1` on the open facet of `u` with `Ω_c(u) ≠ 0` has `Gp_m(y*) = Gp_n(y*) = 0` and
`uᵢ = 0`), and its contrapositive, the **one-sided lock clause**: a vertex point on the open facet
with `uᵢ ≠ 0` forces `Ω_c(u) = 0`. -/
theorem onesided73_full (net : ExactFiber 4 7 3) (h1 : OneGateEnd net) :
    ∃ n m c : Fin 3, n ≠ m ∧ n ≠ c ∧ m ≠ c ∧
      0 < net.val.toZ.Tp n ∧ 0 < net.val.w₃ n ∧
      0 < net.val.toZ.negIn.Tp m ∧ net.val.w₃ m < 0 ∧
      net.val.toZ.Tp c = 0 ∧ 0 < net.val.w₃ c ∧ OneGateAt net.val.toZ m ∧
      ∃ p q r s : Fin 4, p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
        (∀ x, net.val.w₃ c * net.val.toZ.Gp c x = max (x p) (x q) - max (x r) (x s)) ∧
        (∀ x, net.val.w₃ n * net.val.toZ.Gp n x + net.val.w₃ m *
          pick (net.val.toZ.Tp m) (net.val.toZ.Gp m x) (relu (net.val.toZ.Gp m x)) =
          max (x r) (x s)) ∧
        (∀ u y0 : Point 4, ∑ i, u i = -1 → OnFacet net.val.toZ u y0 →
          max (y0 p) (y0 q) = max (y0 r) (y0 s) →
          (net.val.toZ.Gp m y0 ≠ 0 ∨
            ∀ᶠ ε in 𝓝 (0 : ℝ), net.val.toZ.Gp m (y0 + ε • wallDir u p q) = 0) →
          Omega net.val.toZ c u = 0) ∧
        (∀ (u : Point 4) (i : Fin 4), ∑ k, u k = -1 →
          OnFacet net.val.toZ u (-unitVec i + diag (-(u i))) →
          ((0 < Omega net.val.toZ c u ∧ (i = p ∨ i = q)) ∨
            (Omega net.val.toZ c u < 0 ∧ (i = r ∨ i = s))) →
          (net.val.toZ.Tp m = 0 ∨ net.val.toZ.Gp n (-unitVec i + diag (-(u i))) ≠ 0) →
          Omega net.val.toZ c u = 0) ∧
        (∀ (u : Point 4) (i : Fin 4), ∑ k, u k = -1 →
          OnFacet net.val.toZ u (-unitVec i + diag (-(u i))) →
          Omega net.val.toZ c u ≠ 0 →
          net.val.toZ.Gp m (-unitVec i + diag (-(u i))) = 0 ∧
            net.val.toZ.Gp n (-unitVec i + diag (-(u i))) = 0 ∧ u i = 0) ∧
        ∀ (u : Point 4) (i : Fin 4), ∑ k, u k = -1 →
          OnFacet net.val.toZ u (-unitVec i + diag (-(u i))) → u i ≠ 0 →
          Omega net.val.toZ c u = 0 := by
  obtain ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, hog, p, q, r, s, hpq, hpr, hps,
    hqr, hqs, hrs, hcomp, hB, hU, hV⟩ := vertex73_full net h1
  have hz : ∀ x, net.val.toZ.eval x = Maximum 4 x := net.val.toZ_eval_of_max net.property
  have hdc' : 0 < net.val.toZ.d c := hdc
  have hdn' : 0 ≤ net.val.toZ.d n := hdn.le
  have hdm' : net.val.toZ.d m ≠ 0 := hdm.ne
  have hVZ : ∀ (u : Point 4) (i : Fin 4), ∑ k, u k = -1 →
      OnFacet net.val.toZ u (-unitVec i + diag (-(u i))) →
      Omega net.val.toZ c u ≠ 0 →
      net.val.toZ.Gp m (-unitVec i + diag (-(u i))) = 0 ∧
        net.val.toZ.Gp n (-unitVec i + diag (-(u i))) = 0 := by
    intro u i hu hf hΩ
    have hf' : OnFacet net.val.toZ u (vtx u i) := hf
    show net.val.toZ.Gp m (vtx u i) = 0 ∧ net.val.toZ.Gp n (vtx u i) = 0
    rcases lt_or_gt_of_ne hΩ with hneg | hpos
    · have hK : 0 < -(net.val.w₃ c * Omega net.val.toZ c u) :=
        neg_pos.2 (mul_neg_of_pos_of_neg hdc hneg)
      have hc1 : ∀ x : Point 4, net.val.toZ.Gp c x / Omega net.val.toZ c u =
          (max (x r) (x s) - max (x p) (x q)) / -(net.val.w₃ c * Omega net.val.toZ c u) :=
        fun x => by
          rw [show max (x r) (x s) - max (x p) (x q) = -(net.val.w₃ c * net.val.toZ.Gp c x) by
            rw [hcomp x]; ring, neg_div_neg_eq, mul_div_mul_left _ _ hdc.ne']
      have P1 := vertex_pair_core net.val.toZ hz hnm hnc hmc hdn' hdc' hTc hdm' hog hrs
        hpr.symm hqr.symm hps.symm hqs.symm hpq
        (F := fun x => max (x r) (x s) - max (x p) (x q)) (fun x => rfl) hu hΩ hK hc1
      have P2 := vertex_pair_core net.val.toZ hz hnm hnc hmc hdn' hdc' hTc hdm' hog hrs.symm
        hqs.symm hps.symm hqr.symm hpr.symm hpq.symm
        (F := fun x => max (x s) (x r) - max (x q) (x p)) (fun x => rfl) hu hΩ hK
        (fun x => by rw [hc1 x, max_comm (x r), max_comm (x p)])
      rcases cover4 p q r s hpq hpr hps hqr hqs hrs i with e | e | e | e <;> subst e
      · exact P1.2 hf'
      · exact P2.2 hf'
      · exact P1.1 hf'
      · exact P2.1 hf'
    · have hK : 0 < net.val.w₃ c * Omega net.val.toZ c u := mul_pos hdc hpos
      have hc1 : ∀ x : Point 4, net.val.toZ.Gp c x / Omega net.val.toZ c u =
          (max (x p) (x q) - max (x r) (x s)) / (net.val.w₃ c * Omega net.val.toZ c u) :=
        fun x => by rw [← hcomp x, mul_div_mul_left _ _ hdc.ne']
      have P3 := vertex_pair_core net.val.toZ hz hnm hnc hmc hdn' hdc' hTc hdm' hog hpq hpr hps
        hqr hqs hrs (F := fun x => max (x p) (x q) - max (x r) (x s)) (fun x => rfl) hu hΩ hK
        hc1
      have P4 := vertex_pair_core net.val.toZ hz hnm hnc hmc hdn' hdc' hTc hdm' hog hpq.symm
        hqs hqr hps hpr hrs.symm (F := fun x => max (x q) (x p) - max (x s) (x r))
        (fun x => rfl) hu hΩ hK (fun x => by rw [hc1 x, max_comm (x p), max_comm (x r)])
      rcases cover4 p q r s hpq hpr hps hqr hqs hrs i with e | e | e | e <;> subst e
      · exact P3.1 hf'
      · exact P4.1 hf'
      · exact P3.2 hf'
      · exact P4.2 hf'
  have hVU : ∀ (u : Point 4) (i : Fin 4), ∑ k, u k = -1 →
      OnFacet net.val.toZ u (-unitVec i + diag (-(u i))) →
      Omega net.val.toZ c u ≠ 0 →
      net.val.toZ.Gp m (-unitVec i + diag (-(u i))) = 0 ∧
        net.val.toZ.Gp n (-unitVec i + diag (-(u i))) = 0 ∧ u i = 0 := by
    intro u i hu hf hΩ
    obtain ⟨hm0, hn0⟩ := hVZ u i hu hf hΩ
    refine ⟨hm0, hn0, ?_⟩
    have e := hB (-unitVec i + diag (-(u i)))
    rw [hm0, hn0, relu_of_nonneg (le_refl (0 : ℝ)), pick_zero_zero, mul_zero, mul_zero,
      zero_add, max_vtx u i hrs] at e
    linarith
  refine ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, hog, p, q, r, s, hpq, hpr, hps,
    hqr, hqs, hrs, hcomp, hB, hU, hV, hVU, fun u i hu hf hui => ?_⟩
  by_contra hΩ
  exact hui (hVU u i hu hf hΩ).2.2

/-- **The one-sided lock at vertex rays (`a3e`, partial).** For an exact `(7,3)` network with
`OneGateEnd`, with the roles and the comparator of `comparator73`: if the vertex point
`y* = -eᵢ + (-uᵢ)·1` lies on the open facet of a class `u` and `uᵢ ≠ 0`, then `Ω_c(u) = 0`. -/
theorem onesided73 (net : ExactFiber 4 7 3) (h1 : OneGateEnd net) :
    ∃ n m c : Fin 3, n ≠ m ∧ n ≠ c ∧ m ≠ c ∧
      0 < net.val.toZ.Tp n ∧ 0 < net.val.w₃ n ∧
      0 < net.val.toZ.negIn.Tp m ∧ net.val.w₃ m < 0 ∧
      net.val.toZ.Tp c = 0 ∧ 0 < net.val.w₃ c ∧ OneGateAt net.val.toZ m ∧
      ∃ p q r s : Fin 4, p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
        (∀ x, net.val.w₃ c * net.val.toZ.Gp c x = max (x p) (x q) - max (x r) (x s)) ∧
        (∀ x, net.val.w₃ n * net.val.toZ.Gp n x + net.val.w₃ m *
          pick (net.val.toZ.Tp m) (net.val.toZ.Gp m x) (relu (net.val.toZ.Gp m x)) =
          max (x r) (x s)) ∧
        ∀ (u : Point 4) (i : Fin 4), ∑ k, u k = -1 →
          OnFacet net.val.toZ u (-unitVec i + diag (-(u i))) → u i ≠ 0 →
          Omega net.val.toZ c u = 0 := by
  obtain ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, hog, p, q, r, s, hpq, hpr, hps,
    hqr, hqs, hrs, hcomp, hB, -, -, -, hO⟩ := onesided73_full net h1
  exact ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, hog, p, q, r, s, hpq, hpr, hps,
    hqr, hqs, hrs, hcomp, hB, hO⟩

/-! ## Test: the hypotheses of the headline hold on `ex4` -/

/-- **Test.** For `ex4`, the class `u = fhat 4 = -e₃` and `i = 3`: `Σu = -1`, the vertex point
`(1,1,1,0)` lies on the open facet, and `u₃ = -1 ≠ 0`; so `onesided73` is in force there (and
`ex4` indeed has `Ω_c(u) = 0`). -/
theorem ex4_onesided_hyp :
    ∑ k, fhat ex4.toZ 4 k = -1 ∧
      OnFacet ex4.toZ (fhat ex4.toZ 4) (-unitVec 3 + diag (-(fhat ex4.toZ 4 3))) ∧
      fhat ex4.toZ 4 3 ≠ 0 := by
  refine ⟨ex4_vertex_pt.1, ex4_vertex_pt.2, ?_⟩
  rw [ex4_fhat4]
  show (-1 : ℝ) ≠ 0
  norm_num

end MaxCaterpillar.Fiber.WipRelay73

#print axioms MaxCaterpillar.Fiber.WipRelay73.kink_below
#print axioms MaxCaterpillar.Fiber.WipRelay73.gpm_zero_of_band
#print axioms MaxCaterpillar.Fiber.WipRelay73.onesided_line
#print axioms MaxCaterpillar.Fiber.WipRelay73.vertex_wrong_core
#print axioms MaxCaterpillar.Fiber.WipRelay73.vertex_pair_core
#print axioms MaxCaterpillar.Fiber.WipRelay73.onesided73_full
#print axioms MaxCaterpillar.Fiber.WipRelay73.onesided73
#print axioms MaxCaterpillar.Fiber.WipRelay73.ex4_onesided_hyp
