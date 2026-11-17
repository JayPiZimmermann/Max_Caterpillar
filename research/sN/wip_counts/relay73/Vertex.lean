import research.sN.wip_counts.relay73.Comparator
import research.sN.wip_counts.relay73.Lock
import research.sN.wip_counts.relay73.Unlocked

/-! # relay73 / Vertex: `Ω_c(u) = 0` at a vertex ray of the right type (sub-step `a3d` of F3)

Let `u` be a class (coordinate sum `-1`) and `y* = -eᵢ + (-uᵢ)·1` (`vtx u i`), a point of
`u·y = 0`. Suppose `y*` lies on the open facet of `u`, and `i ∈ {p, q}` if `Ω_c(u) > 0`,
`i ∈ {r, s}` if `Ω_c(u) < 0` (matching of `comparator73`, `A = max(x_p,x_q)`,
`B = max(x_r,x_s)`). Write `{i, i'}` for the pair containing `i` and `{a, b}` for the other pair,
and `F = max(x_i,x_{i'}) - max(x_a,x_b)`, so that `Gp_c / Ω_c = F / K` with `K > 0`
(`K = d_c Ω_c` or `K = -d_c Ω_c`). Near `y*`, `F(y* + h) = h_{i'} - max(h_a, h_b)`.

1. **Band lock** (`band_lock`, from `facet_lock`). At every facet point `y` near `y*` with
   `F(y) = -kε < 0`, `Gp_m(y) = kε β / K` with `β = τ_m - Ω_m(u) ≠ 0`.
2. **Two-sided lock** (local odd linearity of the hinge sum `Gp_m` at `y*`, `hs_locOddLin`).
   Test directions, lifted into `u·y = 0` by `liftU u v = v + (u·v)·1`:
   `v₁ = e_a - e_b`, `v₃ = 2v₁ + e_{i'}`, `v_q = e_{i'}`; all of `±v₁`, `v₃`, `-v₃`, `-v_q` lie
   on the band side (`F = -ε, -ε, -ε, -3ε, -ε`). The odd part `c·w` of `Gp_m` gives
   `c·v₁ = 0`, `c·v₃ = -2β/K`, hence `c·v_q = -2β/K`, and
   `Gp_m(y* + ε v_q) = -εβ/K`, `Gp_m(y* - ε v_q) = εβ/K`: `Gp_m` changes sign at `y*`.
3. If `τ_m = 0` this contradicts `OneGateAt m`. If `τ_m ≠ 0`, choose the side where
   `t = -Gp_m(y)/τ_m > 0`. Above the facet (`preact_above`) every preactivation is affine in
   `t ≥ 0`, so the kink of `m` at `t` (size `d_m |τ_m| ≠ 0`) must be cancelled; `c` has no kink
   (`τ_c = 0`) and `n` none near `t` when `Gp_n(y*) ≠ 0` (`kink_above`, `kink_line`).

`vertex73`: for an exact `(7,3)` network with `OneGateEnd`, with the roles and the comparator of
`comparator73`, `Ω_c(u) = 0` whenever such a vertex point lies on the open facet of `u` and
`τ_m = 0 ∨ Gp_n(y*) ≠ 0`. `vertex73_full` also keeps the clause of `unlocked73` for the same
roles and matching.

Test (`ex4_vertex_pt`): for `ex4` and `u = fhat 4 = -e₃`, the vertex point of `i = 3` is
`(1,1,1,0)`, a point of the open facet.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipRelay73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2 MaxCaterpillar.Fiber.WipNormal73z2.R1S73

variable {h₁ : ℕ}

/-! ## Above a facet: affine preactivations and the kink test -/

/-- Row form of `preact_above`. -/
lemma row_above (nt : ZNet 4 h₁ 3) {u y : Point 4} (hf : OnFacet nt u y) {t : ℝ} (ht : 0 ≤ t)
    (W : ℝ) (j : Fin h₁) :
    W * relu (lin (nt.A j) y + t * nt.s j) =
      W * pick (nt.s j) (lin (nt.A j) y) (relu (lin (nt.A j) y)) +
        t * (W * pick (nt.s j) (nt.s j) 0) := by
  rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
  · rw [pick_neg hs, pick_neg hs]
    rcases hf.2 j hs.ne with he | hl
    · have ha := lin_A_eq_zero_of_class nt hf.1 hs.ne he
      rw [ha, zero_add, relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht hs.le)]
      ring
    · have ha := (sign_of_neg_class nt hl).2 hs
      have hts := mul_nonpos_of_nonneg_of_nonpos ht hs.le
      rw [relu_of_nonpos (by linarith)]
      ring
  · rw [pick_zero hs, pick_zero hs, hs, mul_zero, add_zero]
    ring
  · rw [pick_pos hs, pick_pos hs]
    rcases hf.2 j hs.ne' with he | hl
    · have ha := lin_A_eq_zero_of_class nt hf.1 hs.ne' he
      rw [ha, zero_add, relu_of_nonneg (mul_nonneg ht hs.le)]
      ring
    · have ha := (sign_of_neg_class nt hl).1 hs
      have hts := mul_nonneg ht hs.le
      rw [relu_of_nonneg (by linarith)]
      ring

/-- **Affine preactivations above a facet.** For `t ≥ 0`:
`preact k (y + t·1) = Gp_k(y) + t τ_k`. -/
theorem preact_above (nt : ZNet 4 h₁ 3) {u y : Point 4} (hf : OnFacet nt u y) {t : ℝ}
    (ht : 0 ≤ t) (k : Fin 3) :
    preact nt k (y + diag t) = nt.Gp k y + t * nt.Tp k := by
  unfold preact ZNet.Gp ZNet.Tp
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nt.lin_add_diag, row_above nt hf ht (nt.W k j) j]

/-- **No isolated kink above a facet.** If `m` crosses zero at `t > 0` on the diagonal above a
facet point (`τ_m ≠ 0`), `τ_c = 0`, and `n` does not cross zero at `t`, the output is not
affine: contradiction. -/
theorem kink_above (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hdm : nt.d m ≠ 0) (hTc : nt.Tp c = 0)
    {u y : Point 4} (hf : OnFacet nt u y) {t : ℝ} (ht : 0 < t) (hTm : nt.Tp m ≠ 0)
    (hm : nt.Gp m y + t * nt.Tp m = 0) (hn : nt.Gp n y + t * nt.Tp n ≠ 0) : False := by
  have hI : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioo 0 t := Ioo_mem_nhdsWithin_Ioi ⟨le_rfl, ht⟩
  obtain ⟨δ, hδn, hδ0, hδt⟩ := ((eventually_small (nt.Tp n) (abs_pos.2 hn)).and hI).exists
  have hM : ∀ s, nt.eval (y + diag s) = Maximum 4 y + s := fun s => by
    rw [h, Maximum_add_diag]
  have hsd : ∀ k, nt.d k * (relu ((nt.Gp k y + t * nt.Tp k) + δ * nt.Tp k) +
      relu ((nt.Gp k y + t * nt.Tp k) - δ * nt.Tp k) - 2 * relu (nt.Gp k y + t * nt.Tp k)) =
      nt.d k * relu (preact nt k (y + diag (t + δ))) +
        nt.d k * relu (preact nt k (y + diag (t - δ))) -
        2 * (nt.d k * relu (preact nt k (y + diag t))) := by
    intro k
    rw [preact_above nt hf (by linarith : (0 : ℝ) ≤ t + δ) k,
      preact_above nt hf (by linarith : (0 : ℝ) ≤ t - δ) k, preact_above nt hf ht.le k,
      show nt.Gp k y + (t + δ) * nt.Tp k = (nt.Gp k y + t * nt.Tp k) + δ * nt.Tp k by ring,
      show nt.Gp k y + (t - δ) * nt.Tp k = (nt.Gp k y + t * nt.Tp k) - δ * nt.Tp k by ring]
    ring
  have htot : ∑ k, nt.d k * (relu ((nt.Gp k y + t * nt.Tp k) + δ * nt.Tp k) +
      relu ((nt.Gp k y + t * nt.Tp k) - δ * nt.Tp k) - 2 * relu (nt.Gp k y + t * nt.Tp k)) =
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
  have hc : relu ((nt.Gp c y + t * nt.Tp c) + δ * nt.Tp c) +
      relu ((nt.Gp c y + t * nt.Tp c) - δ * nt.Tp c) - 2 * relu (nt.Gp c y + t * nt.Tp c) =
      0 := by
    rw [hTc]
    simp only [mul_zero, add_zero, sub_zero]
    ring
  have hn' := relu_second_zero hn hδn
  have hm' : relu ((nt.Gp m y + t * nt.Tp m) + δ * nt.Tp m) +
      relu ((nt.Gp m y + t * nt.Tp m) - δ * nt.Tp m) - 2 * relu (nt.Gp m y + t * nt.Tp m) =
      δ * |nt.Tp m| := by
    rw [hm]
    exact relu_second_kink δ _ hδ0
  rw [hc, hn', hm', mul_zero, mul_zero, zero_add, add_zero] at htot
  rcases mul_eq_zero.1 htot with h0 | h0
  · exact hdm h0
  · rcases mul_eq_zero.1 h0 with h1 | h1
    · exact hδ0.ne' h1
    · exact hTm (abs_eq_zero.1 h1)

/-! ## Facet points along a line -/

/-- Every other class stays below `ε b` along `y₀ + ε w`, for small `ε > 0`. -/
lemma zone_eventually (nt : ZNet 4 h₁ 3) {u y0 : Point 4} (hf : OnFacet nt u y0) (w : Point 4)
    (b : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, nt.s j ≠ 0 → fhat nt j ≠ u →
      lin (fhat nt j) (y0 + ε • w) < ε * b := by
  refine Filter.eventually_all.2 fun j => ?_
  by_cases hj : nt.s j ≠ 0 ∧ fhat nt j ≠ u
  · have hneg : lin (fhat nt j) y0 < 0 := (hf.2 j hj.1).resolve_left hj.2
    filter_upwards [eventually_small (lin (fhat nt j) w - b) (neg_pos.2 hneg)] with ε hε
    intro _ _
    rw [lin_add_right, lin_smul_right]
    have h2 := (abs_lt.1 hε).2
    linarith
  · exact Filter.eventually_of_forall fun ε h1 h2 => absurd ⟨h1, h2⟩ hj

lemma onFacet_line (nt : ZNet 4 h₁ 3) {u y0 w : Point 4} (hf : OnFacet nt u y0)
    (hw : lin u w = 0) {ε b : ℝ} (hb : ε * b ≤ 0)
    (hz : ∀ j, nt.s j ≠ 0 → fhat nt j ≠ u → lin (fhat nt j) (y0 + ε • w) < ε * b) :
    OnFacet nt u (y0 + ε • w) := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [lin_add_right, lin_smul_right, hf.1, hw, mul_zero, add_zero]
  · by_cases he : fhat nt j = u
    · exact Or.inl he
    · exact Or.inr (lt_of_lt_of_le (hz j hj he) hb)

lemma eventually_ne_line (f : Point 4 → ℝ) (hc : Continuous f) (y0 w : Point 4) (b : ℝ)
    (h0 : f y0 ≠ 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f (y0 + ε • w) + ε * b ≠ 0 := by
  have hg : Continuous (fun ε : ℝ => f (y0 + ε • w) + ε * b) :=
    (hc.comp (continuous_const.add (continuous_id.smul continuous_const))).add
      (continuous_id.mul continuous_const)
  have h1 : (fun ε : ℝ => f (y0 + ε • w) + ε * b) 0 ≠ 0 := by
    simp only [zero_smul, add_zero, zero_mul]
    exact h0
  exact nhdsWithin_le_nhds ((hg.tendsto 0).eventually_ne h1)

/-- **A crossing of `m` above facet points near `y₀`.** If `Gp_m(y₀ + εw) = -εγ τ_m` for small
`ε > 0` (`γ > 0`, `w` in `u·y = 0`), `τ_m ≠ 0`, `τ_c = 0` and `Gp_n(y₀) ≠ 0`: contradiction. -/
theorem kink_line (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hdm : nt.d m ≠ 0) (hTc : nt.Tp c = 0)
    {u y0 w : Point 4} (hf : OnFacet nt u y0) (hw : lin u w = 0) (hTm : nt.Tp m ≠ 0)
    (hn0 : nt.Gp n y0 ≠ 0) {γ : ℝ} (hγ : 0 < γ)
    (hm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), nt.Gp m (y0 + ε • w) + ε * γ * nt.Tp m = 0) : False := by
  obtain ⟨ε, ⟨⟨hmε, hz⟩, hnε⟩, hε⟩ := (((hm.and (zone_eventually nt hf w 0)).and
    (eventually_ne_line (nt.Gp n) (continuous_Gp nt n) y0 w (γ * nt.Tp n) hn0)).and
    self_mem_nhdsWithin).exists
  have hε' : (0 : ℝ) < ε := hε
  have hfac : OnFacet nt u (y0 + ε • w) := onFacet_line nt hf hw (by rw [mul_zero]) hz
  refine kink_above nt h hnm hnc hmc hdm hTc hfac (mul_pos hε' hγ) hTm hmε ?_
  rw [mul_assoc]
  exact hnε

/-! ## The band lock near a point of the facet -/

/-- **Band lock along a line.** With `Gp_c / Ω_c = F / K` (`K > 0`), along a line
`y₀ + εw` in `u·y = 0` on which `F = -kε` (`k > 0`), for small `ε > 0`:
`τ_m - Ω_m(u) ≠ 0` and `Gp_m(y₀ + εw) = kε (τ_m - Ω_m(u)) / K`. -/
theorem band_lock (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hdn : 0 ≤ nt.d n) (hdc : 0 < nt.d c)
    (hTc : nt.Tp c = 0) {u y0 : Point 4} (hf : OnFacet nt u y0) (hΩ : Omega nt c u ≠ 0)
    {K : ℝ} (hK : 0 < K) {F : Point 4 → ℝ} (hcomp : ∀ x, nt.Gp c x / Omega nt c u = F x / K)
    {w : Point 4} (hw : lin u w = 0) {k : ℝ} (hk : 0 < k)
    (hF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (y0 + ε • w) = -(k * ε)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), nt.Tp m - Omega nt m u ≠ 0 ∧
      nt.Gp m (y0 + ε • w) = k * ε * (nt.Tp m - Omega nt m u) / K := by
  filter_upwards [hF, zone_eventually nt hf w (-(k / K)), self_mem_nhdsWithin] with ε hFε hz hε
  have hε' : (0 : ℝ) < ε := hε
  have ht0 : nt.Gp c (y0 + ε • w) / Omega nt c u = -(k * ε) / K := by rw [hcomp, hFε]
  have hneg : -(k * ε) / K < 0 := div_neg_of_neg_of_pos (by nlinarith) hK
  have hzε : ∀ j, nt.s j ≠ 0 → fhat nt j ≠ u →
      lin (fhat nt j) (y0 + ε • w) < -(k * ε) / K := by
    intro j h1 h2
    have h3 := hz j h1 h2
    have e : ε * -(k / K) = -(k * ε) / K := by ring
    rw [e] at h3
    exact h3
  have hfac : OnFacet nt u (y0 + ε • w) := by
    refine ⟨?_, fun j hj => ?_⟩
    · rw [lin_add_right, lin_smul_right, hf.1, hw, mul_zero, add_zero]
    · by_cases he : fhat nt j = u
      · exact Or.inl he
      · exact Or.inr (lt_trans (hzε j hj he) hneg)
  obtain ⟨hb, heq⟩ := facet_lock nt h hnm hnc hmc hdn hdc hTc hfac hΩ
    (by rw [ht0]; exact hneg) (by rw [ht0]; exact hzε)
  rw [ht0] at heq
  refine ⟨hb, ?_⟩
  have e : -(k * ε) / K * (nt.Tp m - Omega nt m u) =
      -(k * ε * (nt.Tp m - Omega nt m u) / K) := by ring
  rw [e] at heq
  linarith

/-! ## The vertex point and the lifted test directions -/

/-- The vertex point `y* = -eᵢ + (-uᵢ)·1` of `u·y = 0`. -/
noncomputable def vtx (u : Point 4) (i : Fin 4) : Point 4 := -unitVec i + diag (-(u i))

/-- The lift `v + (u·v)·1` of a direction into the hyperplane `u·y = 0`. -/
noncomputable def liftU (u v : Point 4) : Point 4 := v + diag (lin u v)

lemma lin_liftU {u : Point 4} (hu : ∑ i, u i = -1) (v : Point 4) : lin u (liftU u v) = 0 :=
  lin_lift_self u v hu

lemma lin_vtx {u : Point 4} (hu : ∑ i, u i = -1) (i : Fin 4) : lin u (vtx u i) = 0 := by
  unfold vtx
  rw [lin_add_right, lin_neg_right, lin_unitVec, lin_diag, hu]
  ring

lemma liftU_neg (u v : Point 4) : liftU u (-v) = -liftU u v := by
  unfold liftU
  rw [lin_neg_right]
  funext j
  simp only [Pi.add_apply, Pi.neg_apply, diag]
  ring

lemma liftU_add (u v w : Point 4) : liftU u (v + w) = liftU u v + liftU u w := by
  unfold liftU
  rw [lin_add_right]
  funext j
  simp only [Pi.add_apply, diag]
  ring

lemma liftU_smul (u v : Point 4) (a : ℝ) : liftU u (a • v) = a • liftU u v := by
  unfold liftU
  rw [lin_smul_right]
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, diag]
  ring

lemma sub_liftU (y0 u v : Point 4) (ε : ℝ) :
    y0 - ε • liftU u v = y0 + ε • liftU u (-v) := by
  rw [liftU_neg, smul_neg, sub_eq_add_neg]

lemma uv_apply (j k : Fin 4) : (unitVec j : Point 4) k = if k = j then 1 else 0 := rfl

/-- The local comparator at the vertex point. -/
lemma F_vtx (u v : Point 4) {i i' a b : Fin 4} (hii' : i ≠ i') (hia : i ≠ a) (hib : i ≠ b)
    (ε : ℝ) :
    max ((vtx u i + ε • liftU u v) i) ((vtx u i + ε • liftU u v) i') -
        max ((vtx u i + ε • liftU u v) a) ((vtx u i + ε • liftU u v) b) =
      max (-1 + ε * v i) (ε * v i') - max (ε * v a) (ε * v b) := by
  have e : ∀ j, (vtx u i + ε • liftU u v) j =
      (-(if j = i then (1 : ℝ) else 0) + ε * v j) + (-(u i) + ε * lin u v) := by
    intro j
    simp only [vtx, liftU, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, uv_apply,
      diag]
    ring
  rw [e i, e i', e a, e b, max_add_add_right, max_add_add_right, if_pos rfl, if_neg hii'.symm,
    if_neg hia.symm, if_neg hib.symm]
  simp only [neg_zero, zero_add]
  ring

/-! ## The vertex lemma -/

/-- **Core of F3 at a vertex ray.** `y* = vtx u i` on the open facet of `u`, the local
comparator `F = max(x_i,x_{i'}) - max(x_a,x_b)` with `Gp_c / Ω_c = F / K`, `K > 0`, and
`τ_m = 0 ∨ Gp_n(y*) ≠ 0`: contradiction. -/
theorem vertex_core (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hdn : 0 ≤ nt.d n) (hdc : 0 < nt.d c)
    (hTc : nt.Tp c = 0) (hdm : nt.d m ≠ 0) (hog : OneGateAt nt m)
    {i i' a b : Fin 4} (hii' : i ≠ i') (hia : i ≠ a) (hib : i ≠ b) (hi'a : i' ≠ a)
    (hi'b : i' ≠ b) (hab : a ≠ b)
    {F : Point 4 → ℝ} (hF : ∀ x, F x = max (x i) (x i') - max (x a) (x b))
    {u : Point 4} (hu : ∑ k, u k = -1) (hf : OnFacet nt u (vtx u i))
    (hΩ : Omega nt c u ≠ 0) {K : ℝ} (hK : 0 < K)
    (hcomp : ∀ x, nt.Gp c x / Omega nt c u = F x / K)
    (hgate : nt.Tp m = 0 ∨ nt.Gp n (vtx u i) ≠ 0) : False := by
  -- test directions
  obtain ⟨v1, hv1⟩ : ∃ v : Point 4, v = unitVec a - unitVec b := ⟨_, rfl⟩
  obtain ⟨vq, hvq⟩ : ∃ v : Point 4, v = unitVec i' := ⟨_, rfl⟩
  obtain ⟨v3, hv3⟩ : ∃ v : Point 4, v = (2 : ℝ) • v1 + vq := ⟨_, rfl⟩
  have a1i : v1 i = 0 := by rw [hv1, Pi.sub_apply, uv_apply, uv_apply, if_neg hia, if_neg hib,
    sub_zero]
  have a1i' : v1 i' = 0 := by rw [hv1, Pi.sub_apply, uv_apply, uv_apply, if_neg hi'a,
    if_neg hi'b, sub_zero]
  have a1a : v1 a = 1 := by rw [hv1, Pi.sub_apply, uv_apply, uv_apply, if_pos rfl, if_neg hab,
    sub_zero]
  have a1b : v1 b = -1 := by rw [hv1, Pi.sub_apply, uv_apply, uv_apply, if_neg hab.symm,
    if_pos rfl, zero_sub]
  have aqi : vq i = 0 := by rw [hvq, uv_apply, if_neg hii']
  have aqi' : vq i' = 1 := by rw [hvq, uv_apply, if_pos rfl]
  have aqa : vq a = 0 := by rw [hvq, uv_apply, if_neg hi'a.symm]
  have aqb : vq b = 0 := by rw [hvq, uv_apply, if_neg hi'b.symm]
  have a3 : ∀ j, v3 j = 2 * v1 j + vq j := fun j => by
    rw [hv3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 1 :=
    Ioo_mem_nhdsWithin_Ioi ⟨le_rfl, one_pos⟩
  -- values of the local comparator on the test lines
  have F1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (vtx u i + ε • liftU u v1) = -(1 * ε) := by
    filter_upwards [hsmall] with ε hε
    obtain ⟨h0, h1⟩ := hε
    rw [hF, F_vtx u v1 hii' hia hib, a1i, a1i', a1a, a1b]
    simp only [max_def]
    split_ifs <;> linarith
  have F1n : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (vtx u i + ε • liftU u (-v1)) = -(1 * ε) := by
    filter_upwards [hsmall] with ε hε
    obtain ⟨h0, h1⟩ := hε
    rw [hF, F_vtx u (-v1) hii' hia hib]
    simp only [Pi.neg_apply, a1i, a1i', a1a, a1b, max_def]
    split_ifs <;> linarith
  have F3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (vtx u i + ε • liftU u v3) = -(1 * ε) := by
    filter_upwards [hsmall] with ε hε
    obtain ⟨h0, h1⟩ := hε
    rw [hF, F_vtx u v3 hii' hia hib]
    simp only [a3, a1i, a1i', a1a, a1b, aqi, aqi', aqa, aqb, max_def]
    split_ifs <;> linarith
  have F3n : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (vtx u i + ε • liftU u (-v3)) = -(3 * ε) := by
    filter_upwards [hsmall] with ε hε
    obtain ⟨h0, h1⟩ := hε
    rw [hF, F_vtx u (-v3) hii' hia hib]
    simp only [Pi.neg_apply, a3, a1i, a1i', a1a, a1b, aqi, aqi', aqa, aqb, max_def]
    split_ifs <;> linarith
  have Fqn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (vtx u i + ε • liftU u (-vq)) = -(1 * ε) := by
    filter_upwards [hsmall] with ε hε
    obtain ⟨_, h1⟩ := hε
    rw [hF, F_vtx u (-vq) hii' hia hib]
    simp only [Pi.neg_apply, aqi, aqi', aqa, aqb, max_def]
    split_ifs <;> linarith
  -- the band lock on the test lines
  have B1 := band_lock nt h hnm hnc hmc hdn hdc hTc hf hΩ hK hcomp (lin_liftU hu v1) one_pos F1
  have B1n := band_lock nt h hnm hnc hmc hdn hdc hTc hf hΩ hK hcomp (lin_liftU hu (-v1))
    one_pos F1n
  have B3 := band_lock nt h hnm hnc hmc hdn hdc hTc hf hΩ hK hcomp (lin_liftU hu v3) one_pos F3
  have B3n := band_lock nt h hnm hnc hmc hdn hdc hTc hf hΩ hK hcomp (lin_liftU hu (-v3))
    (by norm_num : (0 : ℝ) < 3) F3n
  have Bqn := band_lock nt h hnm hnc hmc hdn hdc hTc hf hΩ hK hcomp (lin_liftU hu (-vq))
    one_pos Fqn
  -- local odd linearity of `Gp_m` at the vertex point
  have hLO : LocOddLin (nt.Gp m) (vtx u i) :=
    (((locAff_lin (linPart nt m) (vtx u i)).locOddLin).add
      (WipZ5.hs_locOddLin nt.A (zeroW nt m) (vtx u i))).congr fun x => (Gp_split nt m x).symm
  obtain ⟨cv, hcv⟩ := hLO
  -- the odd part on the test directions
  obtain ⟨ε0, ⟨⟨⟨⟨⟨b1, b1n⟩, b3⟩, b3n⟩, l1⟩, l3⟩, hε0⟩ :=
    ((((((B1.and B1n).and B3).and B3n).and (hcv (liftU u v1))).and (hcv (liftU u v3))).and
      self_mem_nhdsWithin).exists
  have hε0' : (0 : ℝ) < ε0 := hε0
  have hβ : nt.Tp m - Omega nt m u ≠ 0 := b1.1
  rw [sub_liftU, b1.2, b1n.2] at l1
  rw [sub_liftU, b3.2, b3n.2] at l3
  have X1 : lin cv (liftU u v1) = 0 := by
    have e : ε0 * lin cv (liftU u v1) = ε0 * 0 := by rw [← l1]; ring
    exact mul_left_cancel₀ hε0'.ne' e
  have X3 : lin cv (liftU u v3) = -2 * (nt.Tp m - Omega nt m u) / K := by
    have e : ε0 * lin cv (liftU u v3) = ε0 * (-2 * (nt.Tp m - Omega nt m u) / K) := by
      rw [← l3]; ring
    exact mul_left_cancel₀ hε0'.ne' e
  have hl3 : liftU u v3 = (2 : ℝ) • liftU u v1 + liftU u vq := by
    rw [hv3, liftU_add, liftU_smul]
  have Xq : lin cv (liftU u vq) = -2 * (nt.Tp m - Omega nt m u) / K := by
    have e := X3
    rw [hl3, lin_add_right, lin_smul_right, X1] at e
    linarith
  -- `Gp_m` changes sign at the vertex point
  have Pm : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      nt.Gp m (vtx u i + ε • liftU u vq) = -(ε * (nt.Tp m - Omega nt m u) / K) ∧
      nt.Gp m (vtx u i + ε • liftU u (-vq)) = ε * (nt.Tp m - Omega nt m u) / K := by
    filter_upwards [Bqn, hcv (liftU u vq)] with ε hb hl
    rw [sub_liftU, hb.2, Xq] at hl
    refine ⟨?_, ?_⟩
    · have e : nt.Gp m (vtx u i + ε • liftU u vq) =
          1 * ε * (nt.Tp m - Omega nt m u) / K + ε * (-2 * (nt.Tp m - Omega nt m u) / K) := by
        linarith
      rw [e]
      ring
    · rw [hb.2]
      ring
  by_cases hT0 : nt.Tp m = 0
  · -- `τ_m = 0`: `Gp_m` has constant sign by `OneGateAt m`
    obtain ⟨ε, hP, hε⟩ := (Pm.and self_mem_nhdsWithin).exists
    have hε' : (0 : ℝ) < ε := hε
    have hne : ε * (nt.Tp m - Omega nt m u) / K ≠ 0 :=
      div_ne_zero (mul_ne_zero hε'.ne' hβ) hK.ne'
    rcases hog with hT | ⟨-, hpos | hneg⟩
    · exact hT hT0
    · have c1 := hpos (vtx u i + ε • liftU u vq)
      have c2 := hpos (vtx u i + ε • liftU u (-vq))
      rw [hP.1] at c1
      rw [hP.2] at c2
      exact hne (by linarith)
    · have c1 := hneg (vtx u i + ε • liftU u vq)
      have c2 := hneg (vtx u i + ε • liftU u (-vq))
      rw [hP.1] at c1
      rw [hP.2] at c2
      exact hne (by linarith)
  · -- `τ_m ≠ 0`: an uncancelled crossing of `m` above the facet
    have hn0 := hgate.resolve_left hT0
    have hr : (nt.Tp m - Omega nt m u) / K / nt.Tp m ≠ 0 :=
      div_ne_zero (div_ne_zero hβ hK.ne') hT0
    have e : (nt.Tp m - Omega nt m u) / K / nt.Tp m * nt.Tp m =
        (nt.Tp m - Omega nt m u) / K := div_mul_cancel _ hT0
    rcases lt_or_gt_of_ne hr with hrn | hrp
    · refine kink_line nt h hnm hnc hmc hdm hTc hf (lin_liftU hu (-vq)) hT0 hn0
        (neg_pos.2 hrn) ?_
      filter_upwards [Pm] with ε hP
      rw [hP.2]
      linear_combination (-ε) * e
    · refine kink_line nt h hnm hnc hmc hdm hTc hf (lin_liftU hu vq) hT0 hn0 hrp ?_
      filter_upwards [Pm] with ε hP
      rw [hP.1]
      linear_combination ε * e

/-- **F3 at vertex rays (`a3d`), with the clause of `unlocked73`.** For an exact `(7,3)` network
with `OneGateEnd`, with the roles and the comparator of `comparator73`: the clause of
`unlocked73`, and `Ω_c(u) = 0` whenever the vertex point `y* = -eᵢ + (-uᵢ)·1` lies on the open
facet of `u`, `i ∈ {p, q}` if `Ω_c(u) > 0`, `i ∈ {r, s}` if `Ω_c(u) < 0`, and
`τ_m = 0 ∨ Gp_n(y*) ≠ 0`. -/
theorem vertex73_full (net : ExactFiber 4 7 3) (h1 : OneGateEnd net) :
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
        ∀ (u : Point 4) (i : Fin 4), ∑ k, u k = -1 →
          OnFacet net.val.toZ u (-unitVec i + diag (-(u i))) →
          ((0 < Omega net.val.toZ c u ∧ (i = p ∨ i = q)) ∨
            (Omega net.val.toZ c u < 0 ∧ (i = r ∨ i = s))) →
          (net.val.toZ.Tp m = 0 ∨ net.val.toZ.Gp n (-unitVec i + diag (-(u i))) ≠ 0) →
          Omega net.val.toZ c u = 0 := by
  obtain ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, hog, p, q, r, s, hpq, hpr, hps,
    hqr, hqs, hrs, hcomp, hB, hU⟩ := unlocked73 net h1
  refine ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, hog, p, q, r, s, hpq, hpr, hps,
    hqr, hqs, hrs, hcomp, hB, hU, fun u i hu hf hcase hgate => ?_⟩
  by_contra hΩ
  have hz : ∀ x, net.val.toZ.eval x = Maximum 4 x := net.val.toZ_eval_of_max net.property
  have hf' : OnFacet net.val.toZ u (vtx u i) := hf
  have hgate' : net.val.toZ.Tp m = 0 ∨ net.val.toZ.Gp n (vtx u i) ≠ 0 := hgate
  have hdc' : 0 < net.val.toZ.d c := hdc
  have hdn' : 0 ≤ net.val.toZ.d n := hdn.le
  have hdm' : net.val.toZ.d m ≠ 0 := hdm.ne
  rcases hcase with ⟨hpos, hi⟩ | ⟨hneg, hi⟩
  · have hK : 0 < net.val.w₃ c * Omega net.val.toZ c u := mul_pos hdc hpos
    have hc1 : ∀ x : Point 4, net.val.toZ.Gp c x / Omega net.val.toZ c u =
        (max (x p) (x q) - max (x r) (x s)) / (net.val.w₃ c * Omega net.val.toZ c u) :=
      fun x => by rw [← hcomp x, mul_div_mul_left _ _ hdc.ne']
    rcases hi with hi | hi
    · rw [hi] at hf' hgate'
      exact vertex_core net.val.toZ hz hnm hnc hmc hdn' hdc' hTc hdm' hog hpq hpr hps hqr hqs
        hrs (F := fun x => max (x p) (x q) - max (x r) (x s)) (fun x => rfl) hu hf' hΩ hK hc1
        hgate'
    · rw [hi] at hf' hgate'
      exact vertex_core net.val.toZ hz hnm hnc hmc hdn' hdc' hTc hdm' hog hpq.symm hqr hqs hpr
        hps hrs (F := fun x => max (x q) (x p) - max (x r) (x s)) (fun x => rfl) hu hf' hΩ hK
        (fun x => by rw [hc1 x, max_comm (x p)]) hgate'
  · have hK : 0 < -(net.val.w₃ c * Omega net.val.toZ c u) :=
      neg_pos.2 (mul_neg_of_pos_of_neg hdc hneg)
    have hc1 : ∀ x : Point 4, net.val.toZ.Gp c x / Omega net.val.toZ c u =
        (max (x r) (x s) - max (x p) (x q)) / -(net.val.w₃ c * Omega net.val.toZ c u) :=
      fun x => by
        rw [show max (x r) (x s) - max (x p) (x q) = -(net.val.w₃ c * net.val.toZ.Gp c x) by
          rw [hcomp x]; ring, neg_div_neg_eq, mul_div_mul_left _ _ hdc.ne']
    rcases hi with hi | hi
    · rw [hi] at hf' hgate'
      exact vertex_core net.val.toZ hz hnm hnc hmc hdn' hdc' hTc hdm' hog hrs hpr.symm
        hqr.symm hps.symm hqs.symm hpq (F := fun x => max (x r) (x s) - max (x p) (x q))
        (fun x => rfl) hu hf' hΩ hK hc1 hgate'
    · rw [hi] at hf' hgate'
      exact vertex_core net.val.toZ hz hnm hnc hmc hdn' hdc' hTc hdm' hog hrs.symm hps.symm
        hqs.symm hpr.symm hqr.symm hpq (F := fun x => max (x s) (x r) - max (x p) (x q))
        (fun x => rfl) hu hf' hΩ hK (fun x => by rw [hc1 x, max_comm (x r)]) hgate'

/-- **F3 at vertex rays (`a3d`).** For an exact `(7,3)` network with `OneGateEnd`, with the roles
and the comparator of `comparator73`: `Ω_c(u) = 0` whenever the vertex point
`y* = -eᵢ + (-uᵢ)·1` lies on the open facet of `u`, `i ∈ {p, q}` if `Ω_c(u) > 0`,
`i ∈ {r, s}` if `Ω_c(u) < 0`, and `τ_m = 0 ∨ Gp_n(y*) ≠ 0`. -/
theorem vertex73 (net : ExactFiber 4 7 3) (h1 : OneGateEnd net) :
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
          OnFacet net.val.toZ u (-unitVec i + diag (-(u i))) →
          ((0 < Omega net.val.toZ c u ∧ (i = p ∨ i = q)) ∨
            (Omega net.val.toZ c u < 0 ∧ (i = r ∨ i = s))) →
          (net.val.toZ.Tp m = 0 ∨ net.val.toZ.Gp n (-unitVec i + diag (-(u i))) ≠ 0) →
          Omega net.val.toZ c u = 0 := by
  obtain ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, hog, p, q, r, s, hpq, hpr, hps,
    hqr, hqs, hrs, hcomp, hB, -, hV⟩ := vertex73_full net h1
  exact ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, hog, p, q, r, s, hpq, hpr, hps,
    hqr, hqs, hrs, hcomp, hB, hV⟩

/-! ## Test: the vertex point of `ex4` -/

/-- **Test.** For `ex4` and the class `u = fhat 4 = -e₃`, the vertex point of `i = 3`
(`= (1,1,1,0)`) lies on the open facet `{y₃ = 0, y₀ > 0}` of `u`. -/
theorem ex4_vertex_pt :
    ∑ k, fhat ex4.toZ 4 k = -1 ∧
      OnFacet ex4.toZ (fhat ex4.toZ 4) (-unitVec 3 + diag (-(fhat ex4.toZ 4 3))) := by
  have h3 : fhat ex4.toZ 4 3 = -1 := by
    rw [ex4_fhat4]
    rfl
  refine ⟨sum_fhat _ 4 (by rw [ex4_s.1]; norm_num), ?_⟩
  rw [ex4_facets.2.1]
  simp only [Pi.add_apply, Pi.neg_apply, uv_apply, diag, h3]
  rw [if_neg (by decide : ¬ ((0 : Fin 4) = 3))]
  norm_num

end MaxCaterpillar.Fiber.WipRelay73

#print axioms MaxCaterpillar.Fiber.WipRelay73.preact_above
#print axioms MaxCaterpillar.Fiber.WipRelay73.kink_above
#print axioms MaxCaterpillar.Fiber.WipRelay73.band_lock
#print axioms MaxCaterpillar.Fiber.WipRelay73.vertex_core
#print axioms MaxCaterpillar.Fiber.WipRelay73.vertex73_full
#print axioms MaxCaterpillar.Fiber.WipRelay73.vertex73
#print axioms MaxCaterpillar.Fiber.WipRelay73.ex4_vertex_pt
