import research.sN.wip_counts.relay73.Roles

/-! # relay73 / Crease: the crease lemma and the facet signs (step `a4d`)

Fix a role tuple `Roles73 net n m c p q r s` (`d_c Gp_c = A - B`, `A = max(x_p,x_q)`,
`B = max(x_r,x_s)`, `d_n Gp_n + d_m pick(τ_m, Gp_m, σ(Gp_m)) = B`).

1. **Second difference of a far field** (`gp_second_zero`). `Gp_k = L_k·x + Σ_{s_j=0} W_kj σ(A_j·x)`
   (`Gp_split`). If every nonzero zero-sum row of `k` with nonzero weight is nonzero at `y`, then
   `Gp_k(y + εw) + Gp_k(y - εw) - 2 Gp_k(y) = 0` for small `ε > 0`.
2. **Crease core** (`crease_core`). At a point `y₀` of the open facet of `u` with `Ω_c(u) ≠ 0`,
   `Gp_c/Ω_c = F/K` (`K > 0`) and a line `y₀ + εw` in `u·y = 0` on which `F = -ε` for all small
   `ε` (both signs), and `Gp_n(y₀) ≠ 0`: some nonzero zero-sum row of `m` with nonzero weight
   vanishes at `y₀`. Otherwise `Gp_m` has zero second difference at `y₀` along `w` (item 1),
   while `band_lock` gives `Gp_m(y₀ + εw) = εβ/K` (`β ≠ 0`), `onesided_line` gives
   `Gp_m(y₀ - εw) = 0`, and `gpm_zero_of_band` gives `Gp_m(y₀) = 0`.
3. **Crease lemma** (`crease73_strong`, step theorem `crease73`). On the cross wall piece
   `y_a = y_b > y_c', y_d'` (`a ∈ {p,q}`, `b ∈ {r,s}`) we have `A - B = x_a - x_b` near `y₀`
   (`AB_eq`, `AB_near`); with `w = ∓ liftU u (e_a)` (sign of `Ω_c`) the line is a band line.
   `gpm_zero_of_band` and the comparator give `d_n Gp_n(y₀) = B(y₀) ≠ 0`, and item 2 applies.
4. **Crease row** (step theorem `crease_row73`). The cross wall piece of the open facet is
   relatively open in the plane `P₀ = {u·y = 0, y_a = y_b}`, spanned by `liftU u e_c'` and
   `liftU u e_d'`. A zero-sum row restricts to `(A_c', A_d')` on this basis, and `y ↦ y_b` to
   `(u_c', u_d')`, which is nonzero unless `u = μe_a - (1+μ)e_b`. Along the line
   `y₀ + λ liftU u (e_c' + t e_d')` with generic `t` and small generic `λ > 0`, item 3 yields a
   nonzero zero-sum row of `m` with `A_c' = A_d' = 0`.
5. **Kinks above a facet** (`kink_sum_above`): at `t > 0` above a facet point,
   `Σ_k d_k [Gp_k(y) + tτ_k = 0] |τ_k| = 0`. **Slope identity** (`slope73`): `τ_m > 0` gives
   `d_n τ_n + d_m τ_m = 1` (comparator along the diagonal, `Gp_diag73`).
6. **Facet signs** (step theorem `facet_signs73`): at every facet point `y`,
   `τ_m ≥ 0 ⇒ Gp_n(y) ≥ 0`, `τ_m > 0 ⇒ Gp_m(y) ≥ 0`, and if `τ_m < 0` and
   (`Gp_n(y) < 0` or `Gp_m(y) > 0`), then `Gp_m(y) τ_n = Gp_n(y) τ_m`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipRelay73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2 MaxCaterpillar.Fiber.WipNormal73z2.R1S73

variable {h₁ : ℕ}

/-! ## Small tools -/

/-- An affine function of `λ` that is not identically zero is nonzero for small `λ > 0`. -/
lemma ev_ne {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : ∀ᶠ l in 𝓝[>] (0 : ℝ), a + l * b ≠ 0 := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := h.resolve_left (not_not.2 ha)
    filter_upwards [self_mem_nhdsWithin] with l hl
    have hl' : (0 : ℝ) < l := hl
    rw [ha, zero_add]
    exact mul_ne_zero hl'.ne' hb
  · have hc : Continuous (fun l : ℝ => a + l * b) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have ht := hc.tendsto 0
    simp only [zero_mul, add_zero] at ht
    exact (ht.eventually_ne ha).filter_mono nhdsWithin_le_nhds

lemma ev_small0 (b : ℝ) {β : ℝ} (hβ : 0 < β) : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε * b| < β := by
  have hc : Continuous (fun ε : ℝ => |ε * b|) := (continuous_id.mul continuous_const).abs
  have ht := hc.tendsto 0
  simp only [zero_mul, abs_zero] at ht
  exact ht.eventually (gt_mem_nhds hβ)

lemma line_apply (y0 g : Point 4) (ε : ℝ) (k : Fin 4) : (y0 + ε • g) k = y0 k + ε * g k := rfl

lemma liftU_apply (u v : Point 4) (k : Fin 4) : liftU u v k = v k + lin u v := rfl

/-- Translation of the far field along the diagonal. -/
lemma Gp_diag73 (nt : ZNet 4 h₁ 3) (k : Fin 3) (x : Point 4) (t : ℝ) :
    nt.Gp k (x + diag t) = nt.Gp k x + t * nt.Tp k := by
  unfold ZNet.Gp ZNet.Tp
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nt.lin_add_diag]
  rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
  · simp only [pick_neg hs]
    ring
  · simp only [pick_zero hs]
    simp only [hs, mul_zero, add_zero]
  · simp only [pick_pos hs]
    ring

/-! ## The second difference of a far field -/

/-- **Zero second difference.** If every nonzero zero-sum row of `k` with nonzero weight is
nonzero at `y`, then `Gp_k` has zero second difference at `y` along `w`, for small `ε > 0`. -/
lemma gp_second_zero (nt : ZNet 4 h₁ 3) (k : Fin 3) (y w : Point 4)
    (hgen : ∀ j, nt.s j = 0 → nt.W k j ≠ 0 → nt.A j ≠ 0 → lin (nt.A j) y ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      nt.Gp k (y + ε • w) + nt.Gp k (y - ε • w) - 2 * nt.Gp k y = 0 := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, zeroW nt k j *
      (relu (lin (nt.A j) y + ε * lin (nt.A j) w) + relu (lin (nt.A j) y - ε * lin (nt.A j) w) -
        2 * relu (lin (nt.A j) y)) = 0 := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hz : zeroW nt k j = 0
    · exact Filter.eventually_of_forall fun _ => by rw [hz, zero_mul]
    · have hs : nt.s j = 0 := by
        by_contra h
        apply hz
        unfold zeroW
        rw [if_neg h]
      have hW : nt.W k j ≠ 0 := by
        intro h
        apply hz
        unfold zeroW
        rw [if_pos hs, h]
      by_cases hA : nt.A j = 0
      · refine Filter.eventually_of_forall fun ε => ?_
        rw [hA, lin_zero_left, lin_zero_left, mul_zero, add_zero, sub_zero,
          relu_of_nonneg (le_refl (0 : ℝ))]
        ring
      · filter_upwards [eventually_small (lin (nt.A j) w) (abs_pos.2 (hgen j hs hW hA))] with ε hε
        rw [relu_second_zero (hgen j hs hW hA) hε, mul_zero]
  filter_upwards [hev] with ε hε
  rw [Gp_split nt k (y + ε • w), Gp_split nt k (y - ε • w), Gp_split nt k y]
  have hsum : WipZ5.hs nt.A (zeroW nt k) (y + ε • w) + WipZ5.hs nt.A (zeroW nt k) (y - ε • w) -
      2 * WipZ5.hs nt.A (zeroW nt k) y = 0 := by
    unfold WipZ5.hs
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [lin_add_right, lin_sub_right, lin_smul_right, ← hε j]
    ring
  have hlin : lin (linPart nt k) (y + ε • w) + lin (linPart nt k) (y - ε • w) -
      2 * lin (linPart nt k) y = 0 := by
    rw [lin_add_right, lin_sub_right, lin_smul_right]
    ring
  linarith

/-! ## The crease core -/

/-- **Crease core.** `y₀` on the open facet of `u`, `Ω_c(u) ≠ 0`, `Gp_c/Ω_c = F/K` with `K > 0`,
`Gp_n(y₀) ≠ 0`, and a line `y₀ + εw` in `u·y = 0` with `F = -ε` for all small `ε`: some nonzero
zero-sum row of `m` with nonzero weight vanishes at `y₀`. -/
theorem crease_core (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hdn : 0 ≤ nt.d n) (hdc : 0 < nt.d c)
    (hTc : nt.Tp c = 0) (hdm : nt.d m ≠ 0) (hog : OneGateAt nt m)
    {u y0 : Point 4} (hf : OnFacet nt u y0) (hΩ : Omega nt c u ≠ 0)
    {K : ℝ} (hK : 0 < K) {F : Point 4 → ℝ} (hcomp : ∀ x, nt.Gp c x / Omega nt c u = F x / K)
    (hn0 : nt.Gp n y0 ≠ 0) {w : Point 4} (hw : lin u w = 0)
    (hF : ∀ᶠ ε in 𝓝 (0 : ℝ), F (y0 + ε • w) = -ε) :
    ∃ j, nt.s j = 0 ∧ nt.W m j ≠ 0 ∧ nt.A j ≠ 0 ∧ lin (nt.A j) y0 = 0 := by
  by_contra hno
  push_neg at hno
  have hFw : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (y0 + ε • w) = -(1 * ε) :=
    (hF.filter_mono nhdsWithin_le_nhds).mono fun ε h => by rw [h, one_mul]
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have hFv : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (y0 + ε • (-w)) = 1 * ε :=
    ((hneg.eventually hF).filter_mono nhdsWithin_le_nhds).mono fun ε h => by
      have h' : F (y0 + (-ε) • w) = -(-ε) := h
      rw [smul_neg, ← neg_smul, h', neg_neg, one_mul]
  have hv : lin u (-w) = 0 := by rw [lin_neg_right, hw, neg_zero]
  have hband := band_lock nt h hnm hnc hmc hdn hdc hTc hf hΩ hK hcomp hw one_pos hFw
  have hone := onesided_line nt h hnm hnc hmc hdn hdc hTc hdm hog hf hΩ hK hcomp hn0 hw one_pos
    hFw hv one_pos hFv
  have hG0 := gpm_zero_of_band nt h hnm hnc hmc hdn hdc hTc hf hΩ hK hcomp hw one_pos hFw
  have hsec := gp_second_zero nt m y0 w hno
  obtain ⟨ε, ⟨⟨h1, h2⟩, h3⟩, hε⟩ := (((hband.and hone).and hsec).and self_mem_nhdsWithin).exists
  have hε' : (0 : ℝ) < ε := hε
  have e : y0 - ε • w = y0 + ε • (-w) := by rw [smul_neg, ← sub_eq_add_neg]
  rw [e, h1.2, h2, hG0] at h3
  have h4 : 1 * ε * (nt.Tp m - Omega nt m u) / K = 0 := by linarith
  rcases div_eq_zero_iff.1 h4 with h5 | h5
  · rcases mul_eq_zero.1 h5 with h6 | h6
    · linarith
    · exact h1.1 h6
  · exact hK.ne' h5

/-! ## The comparator on a cross wall piece -/

/-- On the cross wall piece (`x_a`, `x_b` above the two other coordinates), `A = x_a` and
`B = x_b`. -/
lemma AB_eq {p q r s a b : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) (ha : a = p ∨ a = q) (hb : b = r ∨ b = s) (x : Point 4)
    (hxa : ∀ k, k ≠ a → k ≠ b → x k ≤ x a) (hxb : ∀ k, k ≠ a → k ≠ b → x k ≤ x b) :
    max (x p) (x q) = x a ∧ max (x r) (x s) = x b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨max_eq_left (hxa _ hpq.symm hqr), max_eq_left (hxb _ hps.symm hrs.symm)⟩
  · exact ⟨max_eq_left (hxa _ hpq.symm hqs), max_eq_right (hxb _ hpr.symm hrs)⟩
  · exact ⟨max_eq_right (hxa _ hpq hpr), max_eq_left (hxb _ hqs.symm hrs.symm)⟩
  · exact ⟨max_eq_right (hxa _ hpq hps), max_eq_right (hxb _ hqr.symm hrs)⟩

/-- `A = x_a`, `B = x_b` at points of the cross wall piece. -/
lemma AB_of_piece {p q r s a b c' d' : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (ha : a = p ∨ a = q) (hb : b = r ∨ b = s)
    (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d') (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (x : Point 4) (hc : x c' ≤ x a ∧ x c' ≤ x b) (hd : x d' ≤ x a ∧ x d' ≤ x b) :
    max (x p) (x q) = x a ∧ max (x r) (x s) = x b := by
  refine AB_eq hpq hpr hps hqr hqs hrs ha hb x (fun k hka hkb => ?_) (fun k hka hkb => ?_)
  · rcases cover4 a b c' d' hab hac had hbc hbd hcd k with e | e | e | e
    · exact absurd e hka
    · exact absurd e hkb
    · rw [e]; exact hc.1
    · rw [e]; exact hd.1
  · rcases cover4 a b c' d' hab hac had hbc hbd hcd k with e | e | e | e
    · exact absurd e hka
    · exact absurd e hkb
    · rw [e]; exact hc.2
    · rw [e]; exact hd.2

/-- Near a point of the open cross wall piece, along any line, `A = x_a` and `B = x_b`. -/
lemma AB_near {p q r s a b c' d' : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (ha : a = p ∨ a = q) (hb : b = r ∨ b = s)
    (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d') (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    {y0 : Point 4} (hy : y0 a = y0 b ∧ y0 c' < y0 a ∧ y0 d' < y0 a) (g : Point 4) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), max ((y0 + ε • g) p) ((y0 + ε • g) q) = (y0 + ε • g) a ∧
      max ((y0 + ε • g) r) ((y0 + ε • g) s) = (y0 + ε • g) b := by
  obtain ⟨hab0, hc0, hd0⟩ := hy
  filter_upwards [ev_small0 (g c' - g a) (sub_pos.2 hc0), ev_small0 (g c' - g b) (sub_pos.2 hc0),
    ev_small0 (g d' - g a) (sub_pos.2 hd0), ev_small0 (g d' - g b) (sub_pos.2 hd0)] with
    ε h1 h2 h3 h4
  have h1' := (abs_lt.1 h1).2
  have h2' := (abs_lt.1 h2).2
  have h3' := (abs_lt.1 h3).2
  have h4' := (abs_lt.1 h4).2
  refine AB_of_piece hpq hpr hps hqr hqs hrs ha hb hab hac had hbc hbd hcd _ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;>
    simp only [line_apply]
  · linarith
  · linarith
  · linarith
  · linarith

/-! ## The crease lemma -/

/-- **Crease lemma, strong form.** At a point `y₀` of the open facet of `u` with `Ω_c(u) ≠ 0`, on
the cross wall piece `y_a = y_b > y_c', y_d'` (`a ∈ {p,q}`, `b ∈ {r,s}`) with `B(y₀) ≠ 0`, some
nonzero zero-sum row of `m` with nonzero weight vanishes at `y₀`. -/
theorem crease73_strong {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s)
    {u y0 : Point 4} (hu : ∑ i, u i = -1) (hf : OnFacet net.val.toZ u y0)
    (hΩ : Omega net.val.toZ c u ≠ 0)
    {a b c' d' : Fin 4} (ha : a = p ∨ a = q) (hb : b = r ∨ b = s) (hab : a ≠ b) (hac : a ≠ c')
    (had : a ≠ d') (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (hy : y0 a = y0 b ∧ y0 c' < y0 a ∧ y0 d' < y0 a) (hB : max (y0 r) (y0 s) ≠ 0) :
    ∃ j, net.val.toZ.s j = 0 ∧ net.val.toZ.W m j ≠ 0 ∧ net.val.toZ.A j ≠ 0 ∧
      lin (net.val.toZ.A j) y0 = 0 := by
  obtain ⟨hnm, hnc, hmc, -, hdn, -, hdm, hTc, hdc, hog, hpq, hpr, hps, hqr, hqs, hrs, hcomp,
    hBm⟩ := hR
  have hz : ∀ x, net.val.toZ.eval x = Maximum 4 x := net.val.toZ_eval_of_max net.property
  have hdc' : 0 < net.val.toZ.d c := hdc
  have hdn' : 0 ≤ net.val.toZ.d n := hdn.le
  have hdm' : net.val.toZ.d m ≠ 0 := hdm.ne
  -- `A - B` along the lifted direction `t e_a`
  have hline : ∀ t : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ),
      max ((y0 + ε • liftU u (t • unitVec a)) p) ((y0 + ε • liftU u (t • unitVec a)) q) -
        max ((y0 + ε • liftU u (t • unitVec a)) r) ((y0 + ε • liftU u (t • unitVec a)) s) =
        ε * t := by
    intro t
    filter_upwards [AB_near hpq hpr hps hqr hqs hrs ha hb hab hac had hbc hbd hcd hy
      (liftU u (t • unitVec a))] with ε hε
    rw [hε.1, hε.2, line_apply, line_apply, liftU_apply, liftU_apply]
    simp only [Pi.smul_apply, smul_eq_mul, uv_apply, if_neg hab.symm, if_true, mul_one,
      mul_zero]
    rw [hy.1]
    ring
  -- the band data
  obtain ⟨K, F, w, hK, hc1, hw, hF⟩ : ∃ (K : ℝ) (F : Point 4 → ℝ) (w : Point 4), 0 < K ∧
      (∀ x, net.val.toZ.Gp c x / Omega net.val.toZ c u = F x / K) ∧ lin u w = 0 ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ), F (y0 + ε • w) = -ε := by
    rcases lt_or_gt_of_ne hΩ with hneg | hpos
    · refine ⟨-(net.val.w₃ c * Omega net.val.toZ c u),
        fun x => max (x r) (x s) - max (x p) (x q), liftU u ((1 : ℝ) • unitVec a),
        neg_pos.2 (mul_neg_of_pos_of_neg hdc hneg), fun x => ?_, lin_liftU hu _, ?_⟩
      · show net.val.toZ.Gp c x / Omega net.val.toZ c u =
          (max (x r) (x s) - max (x p) (x q)) / -(net.val.w₃ c * Omega net.val.toZ c u)
        rw [show max (x r) (x s) - max (x p) (x q) = -(net.val.w₃ c * net.val.toZ.Gp c x) by
            rw [hcomp x]; ring, neg_div_neg_eq, mul_div_mul_left _ _ hdc.ne']
      · filter_upwards [hline 1] with ε hε
        show max _ _ - max _ _ = -ε
        linarith
    · refine ⟨net.val.w₃ c * Omega net.val.toZ c u,
        fun x => max (x p) (x q) - max (x r) (x s), liftU u ((-1 : ℝ) • unitVec a),
        mul_pos hdc hpos, fun x => ?_, lin_liftU hu _, ?_⟩
      · show net.val.toZ.Gp c x / Omega net.val.toZ c u =
          (max (x p) (x q) - max (x r) (x s)) / (net.val.w₃ c * Omega net.val.toZ c u)
        rw [← hcomp x, mul_div_mul_left _ _ hdc.ne']
      · filter_upwards [hline (-1)] with ε hε
        show max _ _ - max _ _ = -ε
        linarith
  have hFw : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (y0 + ε • w) = -(1 * ε) :=
    (hF.filter_mono nhdsWithin_le_nhds).mono fun ε h => by rw [h, one_mul]
  have hG0 := gpm_zero_of_band net.val.toZ hz hnm hnc hmc hdn' hdc' hTc hf hΩ hK hc1 hw one_pos
    hFw
  have hn0 : net.val.toZ.Gp n y0 ≠ 0 := by
    intro h0
    have e := hBm y0
    rw [hG0, h0, relu_of_nonneg (le_refl (0 : ℝ)), pick_zero_zero, mul_zero, mul_zero,
      zero_add] at e
    exact hB e.symm
  exact crease_core net.val.toZ hz hnm hnc hmc hdn' hdc' hTc hdm' hog hf hΩ hK hc1 hn0 hw hF

/-- **Crease lemma** (step `a4d`). -/
theorem crease73 {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s)
    {u y0 : Point 4} (hu : ∑ i, u i = -1) (hf : OnFacet net.val.toZ u y0)
    (hΩ : Omega net.val.toZ c u ≠ 0)
    {a b c' d' : Fin 4} (ha : a = p ∨ a = q) (hb : b = r ∨ b = s) (hab : a ≠ b) (hac : a ≠ c')
    (had : a ≠ d') (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (hy : y0 a = y0 b ∧ y0 c' < y0 a ∧ y0 d' < y0 a) (hB : max (y0 r) (y0 s) ≠ 0) :
    ∃ j, net.val.toZ.s j = 0 ∧ net.val.toZ.W m j ≠ 0 ∧ lin (net.val.toZ.A j) y0 = 0 := by
  obtain ⟨j, h1, h2, -, h4⟩ :=
    crease73_strong hR hu hf hΩ ha hb hab hac had hbc hbd hcd hy hB
  exact ⟨j, h1, h2, h4⟩

/-! ## The crease row -/

/-- **Crease row** (step `a4d`). If the open facet of `u` (`Ω_c(u) ≠ 0`) meets the cross wall
piece `y_a = y_b > y_c', y_d'` and `u` is not of the form `μe_a - (1+μ)e_b`, then `m` has a
nonzero zero-sum row with nonzero weight supported on `{a, b}`. -/
theorem crease_row73 {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) {u : Point 4} (hu : ∑ i, u i = -1)
    (hΩ : Omega net.val.toZ c u ≠ 0)
    {a b c' d' : Fin 4} (ha : a = p ∨ a = q) (hb : b = r ∨ b = s) (hab : a ≠ b) (hac : a ≠ c')
    (had : a ≠ d') (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (hpt : ∃ y0, OnFacet net.val.toZ u y0 ∧ y0 a = y0 b ∧ y0 c' < y0 a ∧ y0 d' < y0 a)
    (hexc : ∀ μ : ℝ, u ≠ μ • unitVec a - (1 + μ) • unitVec b) :
    ∃ j, net.val.toZ.s j = 0 ∧ net.val.toZ.W m j ≠ 0 ∧ net.val.toZ.A j ≠ 0 ∧
      net.val.toZ.A j c' = 0 ∧ net.val.toZ.A j d' = 0 := by
  obtain ⟨y0, hf, hya, hyc, hyd⟩ := hpt
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  by_contra hno
  push_neg at hno
  have hbad : ∀ j, net.val.toZ.s j = 0 → net.val.toZ.W m j ≠ 0 → net.val.toZ.A j ≠ 0 →
      net.val.toZ.A j c' ≠ 0 ∨ net.val.toZ.A j d' ≠ 0 := by
    intro j h1 h2 h3
    by_cases h4 : net.val.toZ.A j c' = 0
    · exact Or.inr (hno j h1 h2 h3 h4)
    · exact Or.inl h4
  -- `y ↦ y_b` is a nonzero functional on the plane `P₀`
  have hucd : u c' ≠ 0 ∨ u d' ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hexc (u a)
    funext k
    have h4 := sum4 a b c' d' hab hac had hbc hbd hcd u
    show u k = u a * (if k = a then 1 else 0) - (1 + u a) * (if k = b then 1 else 0)
    rcases cover4 a b c' d' hab hac had hbc hbd hcd k with e | e | e | e <;> rw [e]
    · rw [if_pos rfl, if_neg hab]
      ring
    · rw [if_neg hab.symm, if_pos rfl]
      linarith [hcon.1, hcon.2]
    · rw [if_neg hac.symm, if_neg hbc.symm, hcon.1]
      ring
    · rw [if_neg had.symm, if_neg hbd.symm, hcon.2]
      ring
  -- a generic direction `g = liftU u (e_c' + t e_d')` in `P₀`
  have hev_t : ∀ᶠ t in 𝓝[>] (0 : ℝ), u c' + t * u d' ≠ 0 ∧
      ∀ j, net.val.toZ.s j = 0 → net.val.toZ.W m j ≠ 0 → net.val.toZ.A j ≠ 0 →
        net.val.toZ.A j c' + t * net.val.toZ.A j d' ≠ 0 := by
    refine (ev_ne hucd).and (Filter.eventually_all.2 fun j => ?_)
    by_cases hj : net.val.toZ.s j = 0 ∧ net.val.toZ.W m j ≠ 0 ∧ net.val.toZ.A j ≠ 0
    · exact (ev_ne (hbad j hj.1 hj.2.1 hj.2.2)).mono fun t ht _ _ _ => ht
    · exact Filter.eventually_of_forall fun t h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hj
  obtain ⟨t, htu, htj⟩ := hev_t.exists
  set g : Point 4 := liftU u (unitVec c' + t • unitVec d') with hg
  have hgu : lin u g = 0 := lin_liftU hu _
  have hL : lin u (unitVec c' + t • unitVec d') = u c' + t * u d' := by
    rw [lin_add_right, lin_smul_right, lin_unitVec, lin_unitVec]
  have hga : g a = u c' + t * u d' := by
    rw [hg, liftU_apply, hL]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, uv_apply, if_neg hac, if_neg had]
    ring
  have hgb : g b = u c' + t * u d' := by
    rw [hg, liftU_apply, hL]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, uv_apply, if_neg hbc, if_neg hbd]
    ring
  have hgrow : ∀ j, net.val.toZ.s j = 0 →
      lin (net.val.toZ.A j) g = net.val.toZ.A j c' + t * net.val.toZ.A j d' := by
    intro j hs
    have hs' : ∑ i, net.val.toZ.A j i = 0 := hs
    rw [hg]
    unfold liftU
    rw [lin_add_right, lin_diag, hs', mul_zero, add_zero, lin_add_right, lin_smul_right,
      lin_unitVec, lin_unitVec]
  -- a generic point on the line `y₀ + λ g`
  have hev : ∀ᶠ l in 𝓝[>] (0 : ℝ), OnFacet net.val.toZ u (y0 + l • g) ∧
      (y0 + l • g) c' < (y0 + l • g) a ∧ (y0 + l • g) d' < (y0 + l • g) a ∧
      y0 b + l * (u c' + t * u d') ≠ 0 ∧
      ∀ j, net.val.toZ.s j = 0 → net.val.toZ.W m j ≠ 0 → net.val.toZ.A j ≠ 0 →
        lin (net.val.toZ.A j) y0 + l * (net.val.toZ.A j c' + t * net.val.toZ.A j d') ≠ 0 := by
    refine ((zone_eventually net.val.toZ hf g 0).mono fun l hz =>
      onFacet_line net.val.toZ hf hgu (by rw [mul_zero]) hz).and
      (((eventually_small (g c' - g a) (sub_pos.2 hyc)).mono fun l hl => ?_).and
      (((eventually_small (g d' - g a) (sub_pos.2 hyd)).mono fun l hl => ?_).and
      ((ev_ne (Or.inr htu)).and (Filter.eventually_all.2 fun j => ?_))))
    · have h1 := (abs_lt.1 hl).2
      rw [line_apply, line_apply]
      linarith
    · have h1 := (abs_lt.1 hl).2
      rw [line_apply, line_apply]
      linarith
    · by_cases hj : net.val.toZ.s j = 0 ∧ net.val.toZ.W m j ≠ 0 ∧ net.val.toZ.A j ≠ 0
      · exact (ev_ne (Or.inr (htj j hj.1 hj.2.1 hj.2.2))).mono fun l hl _ _ _ => hl
      · exact Filter.eventually_of_forall fun l h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hj
  obtain ⟨l, hfl, hcl, hdl, hbl, hjl⟩ := hev.exists
  have hyab : (y0 + l • g) a = (y0 + l • g) b := by
    rw [line_apply, line_apply, hga, hgb, hya]
  have hABl := AB_of_piece hpq hpr hps hqr hqs hrs ha hb hab hac had hbc hbd hcd (y0 + l • g)
    ⟨hcl.le, hyab ▸ hcl.le⟩ ⟨hdl.le, hyab ▸ hdl.le⟩
  have hBl : max ((y0 + l • g) r) ((y0 + l • g) s) ≠ 0 := by
    rw [hABl.2, line_apply, hgb]
    exact hbl
  obtain ⟨j, hs, hW, hA, h0⟩ := crease73_strong hR hu hfl hΩ ha hb hab hac had hbc hbd hcd
    ⟨hyab, hcl, hdl⟩ hBl
  apply hjl j hs hW hA
  rw [← hgrow j hs, ← lin_smul_right, ← lin_add_right]
  exact h0

/-! ## Kinks above a facet and the slope identity -/

/-- **Kinks above a facet cancel.** At `t > 0` above a facet point `y`:
`Σ_k d_k [Gp_k(y) + tτ_k = 0] |τ_k| = 0`. -/
theorem kink_sum_above (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {u y : Point 4}
    (hf : OnFacet nt u y) {t : ℝ} (ht : 0 < t) :
    ∑ k, nt.d k * (if nt.Gp k y + t * nt.Tp k = 0 then |nt.Tp k| else 0) = 0 := by
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, relu ((nt.Gp k y + t * nt.Tp k) + δ * nt.Tp k) +
      relu ((nt.Gp k y + t * nt.Tp k) - δ * nt.Tp k) - 2 * relu (nt.Gp k y + t * nt.Tp k) =
      δ * (if nt.Gp k y + t * nt.Tp k = 0 then |nt.Tp k| else 0) := by
    refine Filter.eventually_all.2 fun k => ?_
    by_cases hP : nt.Gp k y + t * nt.Tp k = 0
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      rw [if_pos hP, hP]
      exact relu_second_kink δ _ hδ
    · filter_upwards [eventually_small (nt.Tp k) (abs_pos.2 hP)] with δ hδ
      rw [if_neg hP, mul_zero]
      exact relu_second_zero hP hδ
  have hI : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioo 0 t := Ioo_mem_nhdsWithin_Ioi ⟨le_rfl, ht⟩
  obtain ⟨δ, hδk, hδ0, hδt⟩ := (hev.and hI).exists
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
  rw [Finset.sum_congr rfl fun k _ => by rw [hδk k]] at htot
  have e : ∑ k, nt.d k * (δ * (if nt.Gp k y + t * nt.Tp k = 0 then |nt.Tp k| else 0)) =
      δ * ∑ k, nt.d k * (if nt.Gp k y + t * nt.Tp k = 0 then |nt.Tp k| else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e] at htot
  exact (mul_eq_zero.1 htot).resolve_left hδ0.ne'

/-- **Slope identity.** If `τ_m > 0`, then `d_n τ_n + d_m τ_m = 1`. -/
theorem slope73 {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hTm : 0 < net.val.toZ.Tp m) :
    net.val.toZ.d n * net.val.toZ.Tp n + net.val.toZ.d m * net.val.toZ.Tp m = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hB⟩ := hR
  have e0 := hB 0
  have e1 := hB (0 + diag 1)
  rw [Gp_diag73, Gp_diag73, pick_pos hTm] at e1
  rw [pick_pos hTm] at e0
  have hm : max ((0 + diag 1 : Point 4) r) ((0 + diag 1 : Point 4) s) =
      max ((0 : Point 4) r) ((0 : Point 4) s) + 1 := by
    simp only [Pi.add_apply, diag]
    exact max_add_add_right _ _ _
  rw [hm] at e1
  show net.val.w₃ n * net.val.toZ.Tp n + net.val.w₃ m * net.val.toZ.Tp m = 1
  linarith

/-! ## The facet signs -/

/-- **Facet signs** (step `a4d`). At every facet point `y`: `τ_m ≥ 0 ⇒ Gp_n(y) ≥ 0`;
`τ_m > 0 ⇒ Gp_m(y) ≥ 0`; if `τ_m < 0` and (`Gp_n(y) < 0` or `Gp_m(y) > 0`), the crossings of
`n` and `m` above `y` coincide: `Gp_m(y) τ_n = Gp_n(y) τ_m`. -/
theorem facet_signs73 {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) : ∀ u y : Point 4, OnFacet net.val.toZ u y →
    (0 ≤ net.val.toZ.Tp m → 0 ≤ net.val.toZ.Gp n y) ∧
    (0 < net.val.toZ.Tp m → 0 ≤ net.val.toZ.Gp m y) ∧
    (net.val.toZ.Tp m < 0 → (net.val.toZ.Gp n y < 0 ∨ 0 < net.val.toZ.Gp m y) →
      net.val.toZ.Gp m y * net.val.toZ.Tp n = net.val.toZ.Gp n y * net.val.toZ.Tp m) := by
  have hslope := fun h => slope73 hR h
  obtain ⟨hnm, hnc, hmc, hTn, hdn, -, hdm, hTc, -, -, -, -, -, -, -, -, -, -⟩ := hR
  have hz : ∀ x, net.val.toZ.eval x = Maximum 4 x := net.val.toZ_eval_of_max net.property
  intro u y hf
  set nt := net.val.toZ
  have hdn' : 0 < nt.d n := hdn
  have hdm' : nt.d m < 0 := hdm
  have hTn0 : nt.Tp n ≠ 0 := hTn.ne'
  have hks : ∀ t : ℝ, 0 < t →
      nt.d n * (if nt.Gp n y + t * nt.Tp n = 0 then |nt.Tp n| else 0) +
        nt.d m * (if nt.Gp m y + t * nt.Tp m = 0 then |nt.Tp m| else 0) = 0 := by
    intro t ht
    have h0 := kink_sum_above nt hz hf ht
    rw [sum3 _ hnm hnc hmc, hTc, abs_zero, ite_self, mul_zero, add_zero] at h0
    exact h0
  have hn_pos : 0 < nt.d n * |nt.Tp n| := mul_pos hdn' (abs_pos.2 hTn0)
  refine ⟨fun hTm0 => ?_, fun hTm => ?_, fun hTm hcase => ?_⟩
  · -- `τ_m ≥ 0`: a crossing of `n` above the facet cannot be cancelled
    by_contra hneg
    push_neg at hneg
    have ht : 0 < -nt.Gp n y / nt.Tp n := div_pos (neg_pos.2 hneg) hTn
    have hPn : nt.Gp n y + -nt.Gp n y / nt.Tp n * nt.Tp n = 0 := by
      rw [div_mul_cancel _ hTn0]
      ring
    have h0 := hks _ ht
    rw [if_pos hPn] at h0
    by_cases hPm : nt.Gp m y + -nt.Gp n y / nt.Tp n * nt.Tp m = 0
    · rw [if_pos hPm] at h0
      rcases eq_or_lt_of_le hTm0 with he | hpos
      · rw [← he, abs_zero, mul_zero, add_zero] at h0
        linarith
      · have hs := hslope hpos
        rw [abs_of_pos hTn, abs_of_pos hpos] at h0
        linarith
    · rw [if_neg hPm, mul_zero, add_zero] at h0
      linarith
  · -- `τ_m > 0`: a crossing of `m` above the facet cannot be cancelled
    by_contra hneg
    push_neg at hneg
    have hTm0 : nt.Tp m ≠ 0 := hTm.ne'
    have ht : 0 < -nt.Gp m y / nt.Tp m := div_pos (neg_pos.2 hneg) hTm
    have hPm : nt.Gp m y + -nt.Gp m y / nt.Tp m * nt.Tp m = 0 := by
      rw [div_mul_cancel _ hTm0]
      ring
    have h0 := hks _ ht
    rw [if_pos hPm] at h0
    have hm_neg : nt.d m * |nt.Tp m| < 0 := mul_neg_of_neg_of_pos hdm' (abs_pos.2 hTm0)
    by_cases hPn : nt.Gp n y + -nt.Gp m y / nt.Tp m * nt.Tp n = 0
    · rw [if_pos hPn] at h0
      have hs := hslope hTm
      rw [abs_of_pos hTn, abs_of_pos hTm] at h0
      linarith
    · rw [if_neg hPn, mul_zero, zero_add] at h0
      linarith
  · -- `τ_m < 0`: crossings of `n` and `m` above the facet coincide
    have hTm0 : nt.Tp m ≠ 0 := hTm.ne
    have hm_ne : nt.d m * |nt.Tp m| ≠ 0 := mul_ne_zero hdm'.ne (abs_pos.2 hTm0).ne'
    rcases hcase with hneg | hpos
    · have ht : 0 < -nt.Gp n y / nt.Tp n := div_pos (neg_pos.2 hneg) hTn
      have hPn : nt.Gp n y + -nt.Gp n y / nt.Tp n * nt.Tp n = 0 := by
        rw [div_mul_cancel _ hTn0]
        ring
      have h0 := hks _ ht
      rw [if_pos hPn] at h0
      by_cases hPm : nt.Gp m y + -nt.Gp n y / nt.Tp n * nt.Tp m = 0
      · have key : nt.Gp m y * nt.Tp n - nt.Gp n y * nt.Tp m =
            (nt.Gp m y + -nt.Gp n y / nt.Tp n * nt.Tp m) * nt.Tp n := by
          field_simp
          ring
        rw [hPm, zero_mul] at key
        linarith
      · rw [if_neg hPm, mul_zero, add_zero] at h0
        linarith
    · have ht : 0 < -nt.Gp m y / nt.Tp m := div_pos_of_neg_of_neg (by linarith) hTm
      have hPm : nt.Gp m y + -nt.Gp m y / nt.Tp m * nt.Tp m = 0 := by
        rw [div_mul_cancel _ hTm0]
        ring
      have h0 := hks _ ht
      rw [if_pos hPm] at h0
      by_cases hPn : nt.Gp n y + -nt.Gp m y / nt.Tp m * nt.Tp n = 0
      · have key : nt.Gp n y * nt.Tp m - nt.Gp m y * nt.Tp n =
            (nt.Gp n y + -nt.Gp m y / nt.Tp m * nt.Tp n) * nt.Tp m := by
          field_simp
          ring
        rw [hPn, zero_mul] at key
        linarith
      · rw [if_neg hPn, mul_zero, zero_add] at h0
        exact absurd h0 hm_ne

end MaxCaterpillar.Fiber.WipRelay73

#print axioms MaxCaterpillar.Fiber.WipRelay73.gp_second_zero
#print axioms MaxCaterpillar.Fiber.WipRelay73.crease_core
#print axioms MaxCaterpillar.Fiber.WipRelay73.crease73_strong
#print axioms MaxCaterpillar.Fiber.WipRelay73.crease73
#print axioms MaxCaterpillar.Fiber.WipRelay73.crease_row73
#print axioms MaxCaterpillar.Fiber.WipRelay73.kink_sum_above
#print axioms MaxCaterpillar.Fiber.WipRelay73.slope73
#print axioms MaxCaterpillar.Fiber.WipRelay73.facet_signs73
