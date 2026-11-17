import research.sN.wip_counts.relay73.Z3Grid
import research.sN.wip_counts.relay73.Crease

/-! # relay73 / Z3RootII: `z = 3` with one root (step `a6d`)

Fix a role tuple `Roles73 net n m c p q r s` of an exact `(7,3)` network with `z = 3` zero-sum
rows, `NoProp`, and the root cross pair `(p, r)`. The zero-sum rows are the two frame rows
`κ₁(e_p - e_q)`, `κ₂(e_r - e_s)` and the root row `κ₃(e_p - e_r)` (`rows73`). Write
`ω_j = W_cj |s_j|` and `u_j = fhat_j`.

* `minus_kink` (any first width): if `β_c = 0`, the `-∞` far field `Gm_c` has no transversal
  zero at a point where no zero-sum row vanishes and the maximum is locally affine
  (`max_eq_minus`: there `d_c σ(Gm_c)` would have a convex kink that only the convex
  `d_n σ(Gm_n)` could meet).
* `coeffs73`: on the cone `C₀` where every zero-sum row is `≤ 0` all hinges of `Gp` vanish, so
  the two comparator identities of `Roles73` give `d_c L_c = e_a - e_b` and
  `d_n L_n + γ d_m L_m = e_b` (`a = q` if `κ₁ > 0`, else `p`; `b = s` if `κ₂ > 0`, else `r`;
  `γ ∈ {0,1}` by `OneGateAt m`).
* `pline73`: hence `W_c P1 ≠ 0`, `ω_P1 + ω_P2 = 0`, and both positive-sum classes vanish at the
  two indices off `{a, b}`: they lie on the line `{μ e_a - (1+μ) e_b}`.
* Cases on `(a, b)`: for `(p,r)`, `(p,s)`, `(q,r)` no positive-sum class survives (`hsurv`,
  `visible73`), so every class carries a cancelling negative-sum row. For `(q,s)`: two surviving
  positive-sum classes have partners off the line whose `p`- and `r`-coordinates contradict the
  crossing of the class segments; one surviving positive-sum class gives `β_c = 0` and
  `d_c Gm_c = A - B - θ (x_α - x_β)` with `θ ≠ 0`, contradicting `minus_kink`.
* `z3_rootII` (step theorem).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipRelay73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2 MaxCaterpillar.Fiber.WipNormal73z2.R1S73

variable {h₁ : ℕ}

/-! ## The `-∞` kink lemma -/

/-- The slope of `Gm_k` at `x0` along `w`. -/
noncomputable def gmSlope (nt : ZNet 4 h₁ 3) (k : Fin 3) (x0 w : Point 4) : ℝ :=
  ∑ j, nt.W k j * pick (-nt.s j) (lin (nt.A j) w)
    (if 0 < lin (nt.A j) x0 then lin (nt.A j) w else 0)

/-- `Gm_k` is affine along a line through a point where no zero-sum row vanishes. -/
lemma gm_line (nt : ZNet 4 h₁ 3) (k : Fin 3) (x0 w : Point 4)
    (hrow : ∀ j, nt.s j = 0 → lin (nt.A j) x0 ≠ 0) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), Gm nt k (x0 + ε • w) = Gm nt k x0 + ε * gmSlope nt k x0 w := by
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ j, nt.s j = 0 →
      |ε * lin (nt.A j) w| < |lin (nt.A j) x0| := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : nt.s j = 0
    · exact (ev_small0 (lin (nt.A j) w) (abs_pos.2 (hrow j hj))).mono fun ε h _ => h
    · exact Filter.eventually_of_forall fun ε h => absurd h hj
  filter_upwards [hev] with ε hε
  rw [Gm_eq, Gm_eq]
  unfold gmSlope
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lin_add_right, lin_smul_right]
  rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
  · rw [pick_pos (neg_pos.2 hs), pick_pos (neg_pos.2 hs), pick_pos (neg_pos.2 hs)]
    ring
  · have hs' : -nt.s j = 0 := by rw [hs, neg_zero]
    rw [pick_zero hs', pick_zero hs', pick_zero hs']
    have hj := hε j hs
    rcases lt_or_gt_of_ne (hrow j hs) with hl | hl
    · rw [abs_of_neg hl] at hj
      have h1 := (abs_lt.1 hj).2
      rw [relu_of_nonpos (by linarith), relu_of_nonpos hl.le, if_neg (not_lt.2 hl.le)]
      ring
    · rw [abs_of_pos hl] at hj
      have h1 := (abs_lt.1 hj).1
      rw [relu_of_nonneg (by linarith), relu_of_nonneg hl.le, if_pos hl]
      ring
  · rw [pick_neg (neg_neg_of_pos hs), pick_neg (neg_neg_of_pos hs),
      pick_neg (neg_neg_of_pos hs)]
    ring

lemma eventually_neg0 {P : ℝ → Prop} (hP : ∀ᶠ ε in 𝓝 (0 : ℝ), P ε) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), P (-ε) := by
  have ht : Tendsto (fun ε : ℝ => -ε) (𝓝 0) (𝓝 0) := by
    have := (continuous_neg (G := ℝ)).tendsto 0
    simpa using this
  exact ht.eventually hP

/-- **The `-∞` kink lemma.** With `β_c = 0` (so that `c` enters the `-∞` far-field identity
through `d_c σ(Gm_c)`), `Gm_c` cannot cross zero transversally at a point `x0` where no zero-sum
row vanishes and the maximum is affine along the test line. -/
theorem minus_kink (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hdn : 0 < nt.d n) (hdc : 0 < nt.d c)
    (hβm : 0 < nt.negIn.Tp m) (hβc : nt.negIn.Tp c = 0) (x0 w : Point 4)
    (hrow : ∀ j, nt.s j = 0 → lin (nt.A j) x0 ≠ 0)
    (hmax : ∀ᶠ ε in 𝓝 (0 : ℝ),
      Maximum 4 (x0 + ε • w) + Maximum 4 (x0 + (-ε) • w) = 2 * Maximum 4 x0)
    {a : ℝ} (ha : a ≠ 0) (hc : ∀ᶠ ε in 𝓝 (0 : ℝ), Gm nt c (x0 + ε • w) = ε * a) : False := by
  have hGn := gm_line nt n x0 w hrow
  have hGm := gm_line nt m x0 w hrow
  have hc0 : Gm nt c x0 = 0 := by
    have e := hc.self_of_nhds
    rw [zero_smul, add_zero, zero_mul] at e
    exact e
  have hall := ((hGn.and (eventually_neg0 hGn)).and (hGm.and (eventually_neg0 hGm))).and
    ((hc.and (eventually_neg0 hc)).and hmax)
  obtain ⟨ε, ⟨⟨⟨hn1, hn2⟩, ⟨hm1, hm2⟩⟩, ⟨hc1, hc2⟩, hmx⟩, hεpos⟩ :=
    ((hall.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).and
      self_mem_nhdsWithin).exists
  have hε : (0 : ℝ) < ε := hεpos
  have e0 := max_eq_minus nt h hnm hnc hmc hβm x0
  have e1 := max_eq_minus nt h hnm hnc hmc hβm (x0 + ε • w)
  have e2 := max_eq_minus nt h hnm hnc hmc hβm (x0 + (-ε) • w)
  rw [pick_zero hβc] at e0 e1 e2
  rw [hc0, relu_of_nonpos (le_refl (0 : ℝ))] at e0
  rw [hn1, hm1, hc1] at e1
  rw [hn2, hm2, hc2] at e2
  set G := Gm nt n x0
  set D := gmSlope nt n x0 w
  set β := nt.negIn.Tp n
  have hconv : 2 * pick β G (relu G) ≤
      pick β (G + ε * D) (relu (G + ε * D)) + pick β (G + -ε * D) (relu (G + -ε * D)) := by
    rcases lt_trichotomy β 0 with hb | hb | hb
    · rw [pick_neg hb, pick_neg hb, pick_neg hb]
      norm_num
    · rw [pick_zero hb, pick_zero hb, pick_zero hb]
      have := relu_second_diff_nonneg G (ε * D)
      have e : G + -ε * D = G - ε * D := by ring
      rw [e]
      exact this
    · rw [pick_pos hb, pick_pos hb, pick_pos hb]
      linarith
  have hcpos : 0 < relu (ε * a) + relu (-ε * a) := by
    rcases lt_or_gt_of_ne ha with hn | hp
    · have h1 : -ε * a > 0 := by nlinarith [mul_pos hε (neg_pos.2 hn)]
      rw [relu_of_nonneg h1.le]
      have h2 := relu_nonneg (ε * a)
      linarith
    · have h1 : ε * a > 0 := mul_pos hε hp
      rw [relu_of_nonneg h1.le]
      have h2 := relu_nonneg (-ε * a)
      linarith
  have k1 := mul_nonneg hdn.le (sub_nonneg.2 hconv)
  have k2 := mul_pos hdc hcpos
  have hm' : Gm nt m x0 + ε * gmSlope nt m x0 w + (Gm nt m x0 + -ε * gmSlope nt m x0 w) =
      2 * Gm nt m x0 := by ring
  have : nt.d n * (pick β (G + ε * D) (relu (G + ε * D)) +
      pick β (G + -ε * D) (relu (G + -ε * D)) - 2 * pick β G (relu G)) +
      nt.d c * (relu (ε * a) + relu (-ε * a)) = 0 := by
    linear_combination -e1 - e2 + 2 * e0 + hmx - nt.d m * hm'
  linarith

/-! ## The zero-sum rows at `z = 3` with the root `(p, r)` -/

lemma pair_root {nt : ZNet 4 7 3} {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {j : Fin 7} (hj : RootRow nt p r j) :
    nt.A j = nt.A j p • (unitVec p - unitVec r) := by
  obtain ⟨hs, -, -, h0⟩ := hj
  have hs' : ∑ i, nt.A j i = 0 := hs
  rw [sum4 p q r s hpq hpr hps hqr hqs hrs, h0 q hpq.symm hqr, h0 s hps.symm hrs.symm] at hs'
  funext i
  rw [pairVec_apply]
  rcases cover4 p q r s hpq hpr hps hqr hqs hrs i with h | h | h | h <;> rw [h]
  · rw [if_pos rfl, if_neg hpr]
    ring
  · rw [if_neg hpq.symm, if_neg hqr, h0 q hpq.symm hqr]
    ring
  · rw [if_neg hpr.symm, if_pos rfl]
    linarith
  · rw [if_neg hps.symm, if_neg hrs.symm, h0 s hps.symm hrs.symm]
    ring

/-- **The zero-sum rows.** At `z = 3` with the root `(p, r)` the zero-sum rows are the two frame
rows and the root row. -/
theorem rows73 (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3)
    (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s) :
    ∃ (f1 f2 f3 : Fin 7) (κ1 κ2 κ3 : ℝ), κ1 ≠ 0 ∧ κ2 ≠ 0 ∧ κ3 ≠ 0 ∧
      net.val.toZ.A f1 = κ1 • (unitVec p - unitVec q) ∧
      net.val.toZ.A f2 = κ2 • (unitVec r - unitVec s) ∧
      net.val.toZ.A f3 = κ3 • (unitVec p - unitVec r) ∧
      ∀ j, net.val.toZ.s j = 0 → j = f1 ∨ j = f2 ∨ j = f3 := by
  obtain ⟨⟨f1, hs1, -, κ1, hκ1, hA1⟩, ⟨f2, hs2, -, κ2, hκ2, hA2⟩⟩ := frame73 hR
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  obtain ⟨f3, hf3⟩ := rootRow_of_not_freePair hpr hpq hps hqr.symm hrs hqs hroot
  have hj1 := rootRow_of_frame hpq hs1 hκ1 hA1
  have hj2 := rootRow_of_frame hrs hs2 hκ2 hA2
  have h12 : f1 ≠ f2 := hj1.ne hj2 r hpr.symm hqr.symm (Or.inl rfl)
  have h13 : f1 ≠ f3 := hj1.ne hf3 r hpr.symm hqr.symm (Or.inr rfl)
  have h23 : f2 ≠ f3 := hj2.ne hf3 p hpr hps (Or.inl rfl)
  have hz' : (Finset.univ.filter fun j => net.val.toZ.s j = 0).card = 3 := hz
  refine ⟨f1, f2, f3, κ1, κ2, net.val.toZ.A f3 p, hκ1, hκ2, hf3.2.1, hA1, hA2,
    pair_root hpq hpr hps hqr hqs hrs hf3, fun j hj => ?_⟩
  by_contra hne
  push_neg at hne
  have h4 := four_le_card hj hs1 hs2 hf3.1 hne.1 hne.2.1 hne.2.2 h12 h13 h23
  rw [hz'] at h4
  norm_num at h4

/-! ## Four nonzero-sum rows -/

/-- The four nonzero-sum rows of `z3_crossing`. -/
structure Rows4 (nt : ZNet 4 7 3) (P1 P2 N1 N2 : Fin 7) : Prop where
  p12 : P1 ≠ P2
  n12 : N1 ≠ N2
  sP1 : 0 < nt.s P1
  sP2 : 0 < nt.s P2
  sN1 : nt.s N1 < 0
  sN2 : nt.s N2 < 0
  cov : ∀ j, nt.s j ≠ 0 → j = P1 ∨ j = P2 ∨ j = N1 ∨ j = N2

namespace Rows4

variable {nt : ZNet 4 7 3} {P1 P2 N1 N2 : Fin 7}

lemma swapP (R : Rows4 nt P1 P2 N1 N2) : Rows4 nt P2 P1 N1 N2 :=
  ⟨R.p12.symm, R.n12, R.sP2, R.sP1, R.sN1, R.sN2, fun j hj => by
    rcases R.cov j hj with e | e | e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))⟩

lemma swapN (R : Rows4 nt P1 P2 N1 N2) : Rows4 nt P1 P2 N2 N1 :=
  ⟨R.p12, R.n12.symm, R.sP1, R.sP2, R.sN2, R.sN1, fun j hj => by
    rcases R.cov j hj with e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inr e))
    · exact Or.inr (Or.inr (Or.inl e))⟩

lemma d13 (R : Rows4 nt P1 P2 N1 N2) : P1 ≠ N1 := fun e => by
  have h := R.sP1; rw [e] at h; linarith [R.sN1]
lemma d14 (R : Rows4 nt P1 P2 N1 N2) : P1 ≠ N2 := fun e => by
  have h := R.sP1; rw [e] at h; linarith [R.sN2]
lemma d23 (R : Rows4 nt P1 P2 N1 N2) : P2 ≠ N1 := fun e => by
  have h := R.sP2; rw [e] at h; linarith [R.sN1]
lemma d24 (R : Rows4 nt P1 P2 N1 N2) : P2 ≠ N2 := fun e => by
  have h := R.sP2; rw [e] at h; linarith [R.sN2]

lemma off (R : Rows4 nt P1 P2 N1 N2) (j : Fin 7) (h1 : j ≠ P1) (h2 : j ≠ P2) (h3 : j ≠ N1)
    (h4 : j ≠ N2) : nt.s j = 0 := by
  by_contra hs
  rcases R.cov j hs with e | e | e | e
  · exact h1 e
  · exact h2 e
  · exact h3 e
  · exact h4 e

lemma sum (R : Rows4 nt P1 P2 N1 N2) (f : Fin 7 → ℝ) (hf : ∀ j, nt.s j = 0 → f j = 0) :
    ∑ j, f j = f P1 + f P2 + f N1 + f N2 :=
  sum_four73 R.p12 R.d13 R.d14 R.d23 R.d24 R.n12 fun j h1 h2 h3 h4 =>
    hf j (R.off j h1 h2 h3 h4)

lemma omega (R : Rows4 nt P1 P2 N1 N2) (k : Fin 3) (u : Point 4) :
    Omega nt k u = (if fhat nt P1 = u then nt.W k P1 * |nt.s P1| else 0) +
      (if fhat nt P2 = u then nt.W k P2 * |nt.s P2| else 0) +
      (if fhat nt N1 = u then nt.W k N1 * |nt.s N1| else 0) +
      (if fhat nt N2 = u then nt.W k N2 * |nt.s N2| else 0) :=
  omega_four R.p12 R.d13 R.d14 R.d23 R.d24 R.n12 (fun j h1 h2 h3 h4 => R.off j h1 h2 h3 h4)
    R.sP1.ne' R.sP2.ne' R.sN1.ne R.sN2.ne u

lemma tp (R : Rows4 nt P1 P2 N1 N2) (k : Fin 3) :
    nt.Tp k = nt.W k P1 * nt.s P1 + nt.W k P2 * nt.s P2 := by
  unfold ZNet.Tp
  rw [R.sum _ fun j hj => by rw [pick_zero hj, mul_zero], pick_pos R.sP1, pick_pos R.sP2,
    pick_neg R.sN1, pick_neg R.sN2]
  ring

lemma negTp (R : Rows4 nt P1 P2 N1 N2) (k : Fin 3) :
    nt.negIn.Tp k = nt.W k N1 * (-nt.s N1) + nt.W k N2 * (-nt.s N2) := by
  unfold ZNet.Tp
  simp only [ZNet.negIn_s]
  change ∑ j, nt.W k j * pick (-nt.s j) (-nt.s j) 0 = _
  rw [R.sum _ fun j hj => by
      have : -nt.s j = 0 := by rw [hj, neg_zero]
      rw [pick_zero this, mul_zero],
    pick_neg (neg_neg_of_pos R.sP1), pick_neg (neg_neg_of_pos R.sP2),
    pick_pos (neg_pos.2 R.sN1), pick_pos (neg_pos.2 R.sN2)]
  ring

lemma linPart_eq (R : Rows4 nt P1 P2 N1 N2) (k : Fin 3) (i : Fin 4) :
    linPart nt k i = nt.W k P1 * nt.A P1 i + nt.W k P2 * nt.A P2 i := by
  unfold linPart
  rw [R.sum _ fun j hj => by rw [if_neg (by rw [hj]; exact lt_irrefl 0), mul_zero],
    if_pos R.sP1, if_pos R.sP2, if_neg (not_lt.2 R.sN1.le), if_neg (not_lt.2 R.sN2.le)]
  ring

end Rows4

lemma A_fhat (nt : ZNet 4 7 3) {j : Fin 7} (hs : nt.s j ≠ 0) (i : Fin 4) :
    nt.A j i = -(nt.s j * fhat nt j i) := by
  unfold fhat
  field_simp
  ring

lemma lin_A_fhat (nt : ZNet 4 7 3) {j : Fin 7} (hs : nt.s j ≠ 0) (x : Point 4) :
    lin (nt.A j) x = -(nt.s j * lin (fhat nt j) x) := by
  rw [lin_fhat]
  field_simp
  ring

lemma fhat_ne_P (nt : ZNet 4 7 3) (hnp : WipNormal73z2.NoProp nt) {j j' : Fin 7} (hjj : j ≠ j')
    (hs : 0 < nt.s j) (hs' : 0 < nt.s j') : fhat nt j ≠ fhat nt j' := fun e => by
  have h := neg_ratio nt hnp j j' hjj hs.ne' hs'.ne' e.symm
  have := div_pos hs' hs
  linarith

lemma fhat_ne_N (nt : ZNet 4 7 3) (hnp : WipNormal73z2.NoProp nt) {j j' : Fin 7} (hjj : j ≠ j')
    (hs : nt.s j < 0) (hs' : nt.s j' < 0) : fhat nt j ≠ fhat nt j' := fun e => by
  have h := neg_ratio nt hnp j j' hjj hs.ne hs'.ne e.symm
  have := div_pos_of_neg_of_neg hs' hs
  linarith

/-- Points of `ℝ⁴` agreeing at all four coordinates of a matching are equal. -/
lemma pt_ext4 {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) {u v : Point 4} (h1 : u p = v p) (h2 : u q = v q)
    (h3 : u r = v r) (h4 : u s = v s) : u = v := by
  funext i
  rcases cover4 p q r s hpq hpr hps hqr hqs hrs i with e | e | e | e <;> rw [e] <;> assumption

/-! ## The linear parts of the `+∞` far fields -/

lemma gp_C0 (nt : ZNet 4 h₁ 3) (k : Fin 3) (x : Point 4)
    (hx : ∀ j, nt.s j = 0 → lin (nt.A j) x ≤ 0) : nt.Gp k x = lin (linPart nt k) x := by
  rw [Gp_split]
  have h0 : WipZ5.hs nt.A (zeroW nt k) x = 0 := by
    unfold WipZ5.hs zeroW
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : nt.s j = 0
    · rw [if_pos hj, relu_of_nonpos (hx j hj), mul_zero]
    · rw [if_neg hj, zero_mul]
  rw [h0, add_zero]

lemma lin_pair (κ : ℝ) (a b : Fin 4) (x : Point 4) :
    lin (κ • (unitVec a - unitVec b)) x = κ * (x a - x b) := by
  rw [lin_smul_left, lin_sub_left4, WipZ5.lin_unitVec_left, WipZ5.lin_unitVec_left]

lemma lin_det (ℓ v x0 : Point 4)
    (h : ∀ (i : Fin 4) (t : ℝ), 0 ≤ t → t ≤ 1 → lin ℓ (x0 + t • unitVec i) = lin v (x0 + t • unitVec i)) :
    ℓ = v := by
  funext i
  have h1 := h i 1 zero_le_one le_rfl
  have h0 := h i 0 le_rfl zero_le_one
  rw [lin_add_right, lin_add_right, lin_smul_right, lin_smul_right, lin_unitVec,
    lin_unitVec] at h1 h0
  linarith

noncomputable def sg (κ : ℝ) : ℝ := if 0 < κ then 1 else -1

lemma mul_sg {κ : ℝ} (h : κ ≠ 0) : κ * sg κ = |κ| := by
  unfold sg
  split_ifs with hk
  · rw [mul_one, abs_of_pos hk]
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 hk) h)]
    ring

/-- The base test point of the cone `C₀`. -/
noncomputable def xs73 (q r s : Fin 4) (σ1 σ2 σ3 : ℝ) : Point 4 :=
  fun i => if i = q then σ1 else if i = r then σ3 else if i = s then σ3 + σ2 else 0

lemma c0_test {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) {κ1 κ2 κ3 : ℝ} (h1 : κ1 ≠ 0) (h2 : κ2 ≠ 0) (h3 : κ3 ≠ 0)
    (i : Fin 4) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    κ1 * ((xs73 q r s (sg κ1) (sg κ2) (sg κ3) + t • unitVec i) p -
        (xs73 q r s (sg κ1) (sg κ2) (sg κ3) + t • unitVec i) q) ≤ 0 ∧
    κ2 * ((xs73 q r s (sg κ1) (sg κ2) (sg κ3) + t • unitVec i) r -
        (xs73 q r s (sg κ1) (sg κ2) (sg κ3) + t • unitVec i) s) ≤ 0 ∧
    κ3 * ((xs73 q r s (sg κ1) (sg κ2) (sg κ3) + t • unitVec i) p -
        (xs73 q r s (sg κ1) (sg κ2) (sg κ3) + t • unitVec i) r) ≤ 0 := by
  have e1 := mul_sg h1
  have e2 := mul_sg h2
  have e3 := mul_sg h3
  have P1 := mul_le_mul_of_nonneg_right (le_abs_self κ1) ht0
  have P2 := mul_le_mul_of_nonneg_right (le_abs_self κ2) ht0
  have P3 := mul_le_mul_of_nonneg_right (le_abs_self κ3) ht0
  have Q1 := mul_le_mul_of_nonneg_right (neg_abs_le_self κ1) ht0
  have Q2 := mul_le_mul_of_nonneg_right (neg_abs_le_self κ2) ht0
  have Q3 := mul_le_mul_of_nonneg_right (neg_abs_le_self κ3) ht0
  have R1 := mul_le_mul_of_nonneg_left ht1 (abs_nonneg κ1)
  have R2 := mul_le_mul_of_nonneg_left ht1 (abs_nonneg κ2)
  have R3 := mul_le_mul_of_nonneg_left ht1 (abs_nonneg κ3)
  have vp : ∀ (k : Fin 4), (xs73 q r s (sg κ1) (sg κ2) (sg κ3) + t • unitVec i) k =
      xs73 q r s (sg κ1) (sg κ2) (sg κ3) k + t * (if k = i then 1 else 0) := fun k => rfl
  simp only [vp, xs73, if_neg hpq, if_neg hpr, if_neg hps, if_pos rfl, if_neg hqr.symm,
    if_neg hqs.symm, if_neg hrs.symm, ite_true, ite_false]
  rcases cover4 p q r s hpq hpr hps hqr hqs hrs i with e | e | e | e <;> rw [e] <;>
    simp only [if_pos rfl, if_neg hpq, if_neg hpr, if_neg hps, if_neg hqr, if_neg hqs, if_neg hrs,
      if_neg hpq.symm, if_neg hpr.symm, if_neg hps.symm, if_neg hqr.symm, if_neg hqs.symm,
      if_neg hrs.symm, ite_true, ite_false] <;>
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

lemma max_sel {κ y1 y2 : ℝ} (hκ : κ ≠ 0) (h : κ * (y1 - y2) ≤ 0) :
    max y1 y2 = if 0 < κ then y2 else y1 := by
  split_ifs with hk
  · refine max_eq_right ?_
    by_contra hc
    push_neg at hc
    have := mul_pos hk (sub_pos.2 hc)
    linarith
  · have hneg : κ < 0 := lt_of_le_of_ne (not_lt.1 hk) hκ
    refine max_eq_left ?_
    by_contra hc
    push_neg at hc
    have := mul_pos_of_neg_of_neg hneg (sub_neg.2 hc)
    linarith

lemma gamma_of_oneGate (nt : ZNet 4 7 3) (m : Fin 3) (hog : OneGateAt nt m) :
    ∃ γ0 : ℝ, ∀ x, pick (nt.Tp m) (nt.Gp m x) (relu (nt.Gp m x)) = γ0 * nt.Gp m x := by
  rcases hog with hT | ⟨hT, hG | hG⟩
  · rcases lt_or_gt_of_ne hT with hn | hp
    · exact ⟨0, fun x => by rw [pick_neg hn, zero_mul]⟩
    · exact ⟨1, fun x => by rw [pick_pos hp, one_mul]⟩
  · exact ⟨1, fun x => by rw [pick_zero hT, relu_of_nonneg (hG x), one_mul]⟩
  · exact ⟨0, fun x => by rw [pick_zero hT, relu_of_nonpos (hG x), zero_mul]⟩

/-- **The linear parts** (coefficient extraction on the cone `C₀`). -/
theorem coeffs73 (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) {f1 f2 f3 : Fin 7} {κ1 κ2 κ3 : ℝ} (h1 : κ1 ≠ 0)
    (h2 : κ2 ≠ 0) (h3 : κ3 ≠ 0)
    (hA1 : net.val.toZ.A f1 = κ1 • (unitVec p - unitVec q))
    (hA2 : net.val.toZ.A f2 = κ2 • (unitVec r - unitVec s))
    (hA3 : net.val.toZ.A f3 = κ3 • (unitVec p - unitVec r))
    (hzero : ∀ j, net.val.toZ.s j = 0 → j = f1 ∨ j = f2 ∨ j = f3) :
    net.val.w₃ c • linPart net.val.toZ c =
        unitVec (if 0 < κ1 then q else p) - unitVec (if 0 < κ2 then s else r) ∧
    ∃ γ : ℝ, net.val.w₃ n • linPart net.val.toZ n + γ • linPart net.val.toZ m =
        unitVec (if 0 < κ2 then s else r) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hog, hpq, hpr, hps, hqr, hqs, hrs, hcomp, hB⟩ := hR
  have hC0 : ∀ (i : Fin 4) (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ j, net.val.toZ.s j = 0 →
      lin (net.val.toZ.A j) (xs73 q r s (sg κ1) (sg κ2) (sg κ3) + t • unitVec i) ≤ 0 := by
    intro i t ht0 ht1 j hj
    obtain ⟨c1, c2, c3⟩ := c0_test hpq hpr hps hqr hqs hrs h1 h2 h3 i ht0 ht1
    rcases hzero j hj with e | e | e <;> rw [e]
    · rw [hA1, lin_pair]
      exact c1
    · rw [hA2, lin_pair]
      exact c2
    · rw [hA3, lin_pair]
      exact c3
  have hsel : ∀ (i : Fin 4) (t : ℝ), 0 ≤ t → t ≤ 1 →
      max ((xs73 q r s (sg κ1) (sg κ2) (sg κ3) + t • unitVec i) p)
          ((xs73 q r s (sg κ1) (sg κ2) (sg κ3) + t • unitVec i) q) =
        (xs73 q r s (sg κ1) (sg κ2) (sg κ3) + t • unitVec i) (if 0 < κ1 then q else p) ∧
      max ((xs73 q r s (sg κ1) (sg κ2) (sg κ3) + t • unitVec i) r)
          ((xs73 q r s (sg κ1) (sg κ2) (sg κ3) + t • unitVec i) s) =
        (xs73 q r s (sg κ1) (sg κ2) (sg κ3) + t • unitVec i) (if 0 < κ2 then s else r) := by
    intro i t ht0 ht1
    obtain ⟨c1, c2, -⟩ := c0_test hpq hpr hps hqr hqs hrs h1 h2 h3 i ht0 ht1
    refine ⟨?_, ?_⟩
    · rw [max_sel h1 c1]
      split_ifs <;> rfl
    · rw [max_sel h2 c2]
      split_ifs <;> rfl
  refine ⟨lin_det _ _ (xs73 q r s (sg κ1) (sg κ2) (sg κ3)) fun i t ht0 ht1 => ?_, ?_⟩
  · rw [lin_smul_left, ← gp_C0 _ c _ (hC0 i t ht0 ht1), hcomp, (hsel i t ht0 ht1).1,
      (hsel i t ht0 ht1).2, lin_sub_left4, WipZ5.lin_unitVec_left, WipZ5.lin_unitVec_left]
  · obtain ⟨γ0, hγ⟩ := gamma_of_oneGate net.val.toZ m hog
    refine ⟨net.val.w₃ m * γ0,
      lin_det _ _ (xs73 q r s (sg κ1) (sg κ2) (sg κ3)) fun i t ht0 ht1 => ?_⟩
    have e := hB (xs73 q r s (sg κ1) (sg κ2) (sg κ3) + t • unitVec i)
    rw [hγ, gp_C0 _ n _ (hC0 i t ht0 ht1), gp_C0 _ m _ (hC0 i t ht0 ht1),
      (hsel i t ht0 ht1).2] at e
    rw [lin_add_left, lin_smul_left, lin_smul_left, WipZ5.lin_unitVec_left, ← e]
    ring

/-- **The positive-sum classes lie on the line `{μ e_a - (1+μ) e_b}`.** -/
theorem pline73 {nt : ZNet 4 7 3} {P1 P2 N1 N2 : Fin 7} (R : Rows4 nt P1 P2 N1 N2)
    {k n m : Fin 3} {dc dn γ : ℝ} {a b : Fin 4} (hab : a ≠ b)
    (hc : dc • linPart nt k = unitVec a - unitVec b)
    (hn : dn • linPart nt n + γ • linPart nt m = unitVec b) (hTc : nt.Tp k = 0) :
    nt.W k P1 ≠ 0 ∧ nt.W k P1 * nt.s P1 + nt.W k P2 * nt.s P2 = 0 ∧
      ∀ i, i ≠ a → i ≠ b → fhat nt P1 i = 0 ∧ fhat nt P2 i = 0 := by
  have hτ : nt.W k P1 * nt.s P1 + nt.W k P2 * nt.s P2 = 0 := by rw [← R.tp k]; exact hTc
  have hcI : ∀ i, dc * (nt.W k P1 * nt.A P1 i + nt.W k P2 * nt.A P2 i) =
      (if i = a then 1 else 0) - (if i = b then 1 else 0) := by
    intro i
    have := congrFun hc i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, uv_apply] at this
    rw [← R.linPart_eq]
    exact this
  have hnI : ∀ i, (dn * nt.W n P1 + γ * nt.W m P1) * nt.A P1 i +
      (dn * nt.W n P2 + γ * nt.W m P2) * nt.A P2 i = (if i = b then 1 else 0) := by
    intro i
    have := congrFun hn i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, uv_apply] at this
    rw [R.linPart_eq, R.linPart_eq] at this
    linear_combination this
  have hsP1 := R.sP1.ne'
  have hsP2 := R.sP2.ne'
  have hW1 : nt.W k P1 ≠ 0 := by
    intro h0
    have h2 : nt.W k P2 = 0 := by
      rw [h0, zero_mul, zero_add] at hτ
      exact (mul_eq_zero.1 hτ).resolve_right hsP2
    have := hcI a
    rw [h0, h2, if_pos rfl, if_neg hab] at this
    norm_num at this
  have hdc : dc ≠ 0 := by
    intro h0
    have := hcI a
    rw [h0, if_pos rfl, if_neg hab] at this
    norm_num at this
  -- the sum of the `n`-identity
  have hsum : (dn * nt.W n P1 + γ * nt.W m P1) * nt.s P1 +
      (dn * nt.W n P2 + γ * nt.W m P2) * nt.s P2 = 1 := by
    have e := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hnI i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_ite_eq' Finset.univ b (fun _ => (1 : ℝ))] at e
    simp only [Finset.mem_univ, if_true] at e
    exact e
  refine ⟨hW1, hτ, fun i hia hib => ?_⟩
  have hc0 := hcI i
  rw [if_neg hia, if_neg hib, sub_zero] at hc0
  have hc1 : nt.W k P1 * nt.A P1 i + nt.W k P2 * nt.A P2 i = 0 :=
    (mul_eq_zero.1 hc0).resolve_left hdc
  rw [A_fhat nt hsP1, A_fhat nt hsP2] at hc1
  have hW2 : nt.W k P2 * nt.s P2 = -(nt.W k P1 * nt.s P1) := by linarith
  have heq : fhat nt P1 i = fhat nt P2 i := by
    have : nt.W k P1 * nt.s P1 * (fhat nt P1 i - fhat nt P2 i) = 0 := by
      linear_combination -hc1 - (fhat nt P2 i) * hW2
    have h' := (mul_eq_zero.1 this).resolve_left (mul_ne_zero hW1 hsP1)
    linarith
  have hn0 := hnI i
  rw [if_neg hib, A_fhat nt hsP1, A_fhat nt hsP2, ← heq] at hn0
  have : fhat nt P1 i = 0 := by
    have e2 : -(fhat nt P1 i) * ((dn * nt.W n P1 + γ * nt.W m P1) * nt.s P1 +
        (dn * nt.W n P2 + γ * nt.W m P2) * nt.s P2) = 0 := by linear_combination hn0
    rw [hsum, mul_one, neg_eq_zero] at e2
    exact e2
  exact ⟨this, heq ▸ this⟩

/-! ## The `-∞` far field of `c` through the four rows -/

lemma lin_ellD' (nt : ZNet 4 h₁ 3) (k : Fin 3) (x : Point 4) :
    lin (ellD nt k) x = ∑ j, nt.W k j * (sgnSel (nt.s j) * lin (nt.A j) x) := by
  unfold lin ellD
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma sgnSel_pos {t : ℝ} (h : 0 < t) : sgnSel t = 1 := by
  rw [sgnSel, pick_pos h, pick_neg (neg_neg_of_pos h)]
  ring

lemma sgnSel_neg {t : ℝ} (h : t < 0) : sgnSel t = -1 := by
  rw [sgnSel, pick_neg h, pick_pos (neg_pos.2 h)]
  ring

lemma sgnSel_zero {t : ℝ} (h : t = 0) : sgnSel t = 0 := by
  have h' : -t = 0 := by rw [h, neg_zero]
  rw [sgnSel, pick_zero h, pick_zero h']
  ring

lemma Rows4.gm {nt : ZNet 4 7 3} {P1 P2 N1 N2 : Fin 7} (R : Rows4 nt P1 P2 N1 N2) (k : Fin 3)
    (x : Point 4) :
    Gm nt k x = nt.Gp k x - (nt.W k P1 * lin (nt.A P1) x + nt.W k P2 * lin (nt.A P2) x -
      nt.W k N1 * lin (nt.A N1) x - nt.W k N2 * lin (nt.A N2) x) := by
  have e := Gp_sub_Gm nt k x
  rw [lin_ellD', R.sum _ fun j hj => by rw [sgnSel_zero hj, zero_mul, mul_zero],
    sgnSel_pos R.sP1, sgnSel_pos R.sP2, sgnSel_neg R.sN1, sgnSel_neg R.sN2] at e
  linear_combination -e

lemma fsum4 (nt : ZNet 4 7 3) {j : Fin 7} (hs : nt.s j ≠ 0) {p q r s : Fin 4} (hpq : p ≠ q)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    fhat nt j p + fhat nt j q + fhat nt j r + fhat nt j s = -1 := by
  rw [← sum4 p q r s hpq hpr hps hqr hqs hrs (fhat nt j)]
  exact sum_fhat nt j hs

/-! ## Fiber partners -/

open Classical in
/-- **Fiber partner.** If the class of `P1` survives and the class of `P2` is off its fiber at
`(c', d')`, a vanishing fiber sum gives a negative-sum row `N` in the fiber, with a class of its
own that survives; if the other negative-sum row has the class of `P2`, then `ω_P1 + ω_N = 0`. -/
lemma partner73 {nt : ZNet 4 7 3} {P1 P2 N1 N2 : Fin 7} (R : Rows4 nt P1 P2 N1 N2)
    (hUN : fhat nt N1 ≠ fhat nt N2) {k : Fin 3} {c' d' : Fin 4}
    (hv : ∑ j in Finset.univ.filter (InFib nt (fhat nt P1) c' d'), nt.W k j * |nt.s j| = 0)
    (hΩ : Omega nt k (fhat nt P1) ≠ 0)
    (hout : ¬ (fhat nt P2 c' = fhat nt P1 c' ∧ fhat nt P2 d' = fhat nt P1 d')) :
    ∃ N, (N = N1 ∨ N = N2) ∧ fhat nt N c' = fhat nt P1 c' ∧ fhat nt N d' = fhat nt P1 d' ∧
      fhat nt N ≠ fhat nt P1 ∧ Omega nt k (fhat nt N) ≠ 0 ∧
      (∀ N', (N' = N1 ∨ N' = N2) → N' ≠ N → fhat nt N' = fhat nt P2 →
        nt.W k P1 * |nt.s P1| + nt.W k N * |nt.s N| = 0) := by
  rw [Finset.sum_filter, R.sum _ fun j hj => if_neg fun h => h.1 hj] at hv
  have i1 : InFib nt (fhat nt P1) c' d' P1 := ⟨R.sP1.ne', rfl, rfl⟩
  have i2 : ¬ InFib nt (fhat nt P1) c' d' P2 := fun h => hout ⟨h.2.1, h.2.2⟩
  have hU : fhat nt P2 ≠ fhat nt P1 := fun e => hout ⟨by rw [e], by rw [e]⟩
  rw [if_pos i1, if_neg i2, add_zero] at hv
  rw [R.omega, if_pos rfl, if_neg hU, add_zero] at hΩ
  obtain ⟨N, hN, hc, hd, hne, hω⟩ : ∃ N, (N = N1 ∨ N = N2) ∧ fhat nt N c' = fhat nt P1 c' ∧
      fhat nt N d' = fhat nt P1 d' ∧ fhat nt N ≠ fhat nt P1 ∧ nt.W k N * |nt.s N| ≠ 0 := by
    by_contra hno
    push_neg at hno
    have eq : ∀ N, (N = N1 ∨ N = N2) → nt.s N < 0 →
        (if InFib nt (fhat nt P1) c' d' N then nt.W k N * |nt.s N| else 0) =
          (if fhat nt N = fhat nt P1 then nt.W k N * |nt.s N| else 0) := by
      intro N hN hs
      by_cases g : fhat nt N = fhat nt P1
      · have h : InFib nt (fhat nt P1) c' d' N := ⟨hs.ne, by rw [g], by rw [g]⟩
        rw [if_pos h, if_pos g]
      · rw [if_neg g]
        by_cases h : InFib nt (fhat nt P1) c' d' N
        · rw [if_pos h]
          exact hno N hN h.2.1 h.2.2 g
        · rw [if_neg h]
    rw [eq N1 (Or.inl rfl) R.sN1, eq N2 (Or.inr rfl) R.sN2] at hv
    exact hΩ hv
  have h2 : fhat nt P2 ≠ fhat nt N := fun e => hout ⟨by rw [e, hc], by rw [e, hd]⟩
  refine ⟨N, hN, hc, hd, hne, ?_, fun N' hN' hNN' hb => ?_⟩
  · rw [R.omega, if_neg (Ne.symm hne), if_neg h2]
    rcases hN with e | e
    · rw [e, if_pos rfl, if_neg (Ne.symm hUN)]
      rw [e] at hω
      simpa using hω
    · rw [e, if_neg hUN, if_pos rfl]
      rw [e] at hω
      simpa using hω
  · have hsN : nt.s N ≠ 0 := by
      rcases hN with e | e <;> rw [e]
      exacts [R.sN1.ne, R.sN2.ne]
    have iN : InFib nt (fhat nt P1) c' d' N := ⟨hsN, hc, hd⟩
    have iN' : ¬ InFib nt (fhat nt P1) c' d' N' := fun h => hout ⟨by rw [← hb]; exact h.2.1,
      by rw [← hb]; exact h.2.2⟩
    rcases hN with e | e <;> rcases hN' with e' | e'
    · exact absurd (e'.trans e.symm) hNN'
    · rw [e] at iN
      rw [e'] at iN'
      rw [if_pos iN, if_neg iN', add_zero] at hv
      rw [e]
      linarith
    · rw [e] at iN
      rw [e'] at iN'
      rw [if_neg iN', if_pos iN, add_zero] at hv
      rw [e]
      linarith
    · exact absurd (e'.trans e.symm) hNN'

/-! ## The `-∞` test -/

/-- **The `-∞` test.** If `d_c Gm_c = A - B - θ (x_α - x_β)` with `θ ≠ 0` for a cross pair
`(α, β)` (partners `α'`, `β'`), then `minus_kink` fails at
`x₀ = (x_α, x_β, x_β', x_α') = (0, 1, T, T - θ)` along `e_α'`. -/
theorem gm_test (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hβc : net.val.toZ.negIn.Tp c = 0)
    {f1 f2 f3 : Fin 7} {κ1 κ2 κ3 : ℝ} (h1 : κ1 ≠ 0) (h2 : κ2 ≠ 0) (h3 : κ3 ≠ 0)
    (hA1 : net.val.toZ.A f1 = κ1 • (unitVec p - unitVec q))
    (hA2 : net.val.toZ.A f2 = κ2 • (unitVec r - unitVec s))
    (hA3 : net.val.toZ.A f3 = κ3 • (unitVec p - unitVec r))
    (hzero : ∀ j, net.val.toZ.s j = 0 → j = f1 ∨ j = f2 ∨ j = f3)
    {α α' β β' : Fin 4} (hα : (α = p ∧ α' = q) ∨ (α = q ∧ α' = p))
    (hβ : (β = r ∧ β' = s) ∨ (β = s ∧ β' = r)) {θ : ℝ} (hθ : θ ≠ 0)
    (hG : ∀ x, net.val.w₃ c * Gm net.val.toZ c x =
      max (x p) (x q) - max (x r) (x s) - θ * (x α - x β)) : False := by
  obtain ⟨hnm, hnc, hmc, -, hdn, hβm, -, -, hdc, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR
  have hz : ∀ x, net.val.toZ.eval x = Maximum 4 x := net.val.toZ_eval_of_max net.property
  -- distinctness of the test indices
  have dA : α ≠ α' := by
    rcases hα with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    exacts [hpq, hpq.symm]
  have dB : β ≠ β' := by
    rcases hβ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    exacts [hrs, hrs.symm]
  have dX : ∀ a b : Fin 4, (a = α ∨ a = α') → (b = β ∨ b = β') → a ≠ b := by
    intro a b ha hb
    have ha' : a = p ∨ a = q := by
      rcases hα with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases ha with e | e <;> rw [e]
      exacts [Or.inl e1, Or.inr e2, Or.inr e1, Or.inl e2]
    have hb' : b = r ∨ b = s := by
      rcases hβ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hb with e | e <;> rw [e]
      exacts [Or.inl e1, Or.inr e2, Or.inr e1, Or.inl e2]
    exact cross_ne hpr hps hqr hqs ha' hb'
  have d1 := dX α β (Or.inl rfl) (Or.inl rfl)
  have d2 := dX α β' (Or.inl rfl) (Or.inr rfl)
  have d3 := dX α' β (Or.inr rfl) (Or.inl rfl)
  have d4 := dX α' β' (Or.inr rfl) (Or.inr rfl)
  have hcov : ∀ i : Fin 4, i = α ∨ i = α' ∨ i = β ∨ i = β' :=
    cover4 α α' β β' dA d1 d2 d3 d4 dB
  have maxA : ∀ x : Point 4, max (x p) (x q) = max (x α) (x α') := by
    intro x
    rcases hα with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    exact max_comm _ _
  have maxB : ∀ x : Point 4, max (x r) (x s) = max (x β) (x β') := by
    intro x
    rcases hβ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    exact max_comm _ _
  -- the test point
  set T : ℝ := 3 + |θ| with hTdef
  have hT1 : 3 ≤ T - θ := by have := le_abs_self θ; linarith
  have hT2 : 3 ≤ T := by have := abs_nonneg θ; linarith
  set x0 : Point 4 := fun i => if i = α then 0 else if i = β then 1 else if i = β' then T
    else T - θ with hx0
  have vα : x0 α = 0 := by simp only [hx0, if_pos rfl, ite_true]
  have vβ : x0 β = 1 := by simp only [hx0, if_neg (Ne.symm d1), if_pos rfl, ite_true]
  have vβ' : x0 β' = T := by
    simp only [hx0, if_neg (Ne.symm d2), if_neg (Ne.symm dB), if_pos rfl, ite_true]
  have vα' : x0 α' = T - θ := by
    simp only [hx0, if_neg (Ne.symm dA), if_neg d3, if_neg d4]
  set w : Point 4 := unitVec α'
  have xe : ∀ (ε : ℝ) (i : Fin 4), (x0 + ε • w) i = x0 i + ε * (if i = α' then 1 else 0) :=
    fun _ _ => rfl
  have eα : ∀ ε : ℝ, (x0 + ε • w) α = 0 := fun ε => by rw [xe, vα, if_neg dA]; ring
  have eβ : ∀ ε : ℝ, (x0 + ε • w) β = 1 := fun ε => by rw [xe, vβ, if_neg d3.symm]; ring
  have eβ' : ∀ ε : ℝ, (x0 + ε • w) β' = T := fun ε => by rw [xe, vβ', if_neg d4.symm]; ring
  have eα' : ∀ ε : ℝ, (x0 + ε • w) α' = T - θ + ε := fun ε => by rw [xe, vα', if_pos rfl]; ring
  -- the zero-sum rows do not vanish at `x0`
  have hpq0 : x0 p - x0 q ≠ 0 := by
    rcases hα with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2, vα, vα'] <;> intro h <;> linarith
  have hrs0 : x0 r - x0 s ≠ 0 := by
    rcases hβ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2, vβ, vβ'] <;> intro h <;> linarith
  have hpr0 : x0 p - x0 r ≠ 0 := by
    rcases hα with ⟨e1, -⟩ | ⟨-, e2⟩ <;> rcases hβ with ⟨e3, -⟩ | ⟨-, e4⟩
    · rw [← e1, ← e3, vα, vβ]; norm_num
    · rw [← e1, ← e4, vα, vβ']; intro h; linarith
    · rw [← e2, ← e3, vα', vβ]; intro h; linarith
    · rw [← e2, ← e4, vα', vβ']; intro h; exact hθ (by linarith)
  have hrow : ∀ j, net.val.toZ.s j = 0 → lin (net.val.toZ.A j) x0 ≠ 0 := by
    intro j hj
    rcases hzero j hj with e | e | e <;> rw [e]
    · rw [hA1, lin_pair]; exact mul_ne_zero h1 hpq0
    · rw [hA2, lin_pair]; exact mul_ne_zero h2 hrs0
    · rw [hA3, lin_pair]; exact mul_ne_zero h3 hpr0
  -- the maximum along the test line
  have hM : ∀ ε : ℝ, |ε| < 1 → |ε| < |θ| →
      Maximum 4 (x0 + ε • w) = if 0 < θ then T else T - θ + ε := by
    intro ε he1 he2
    have b1 := (abs_lt.1 he1)
    split_ifs with hθp
    · rw [abs_of_pos hθp] at he2
      have b2 := (abs_lt.1 he2)
      refine Maximum_eq_of _ T β' (eβ' ε) fun k => ?_
      rcases hcov k with e | e | e | e <;> rw [e]
      · rw [eα]; linarith
      · rw [eα']; linarith
      · rw [eβ]; linarith
      · rw [eβ']
    · have hθn : θ < 0 := lt_of_le_of_ne (not_lt.1 hθp) hθ
      rw [abs_of_neg hθn] at he2
      have b2 := (abs_lt.1 he2)
      refine Maximum_eq_of _ (T - θ + ε) α' (eα' ε) fun k => ?_
      rcases hcov k with e | e | e | e <;> rw [e]
      · rw [eα]; linarith
      · rw [eα']
      · rw [eβ]; linarith
      · rw [eβ']; linarith
  have hsmall := (ev_small0 1 one_pos).and (ev_small0 1 (abs_pos.2 hθ))
  have hmax : ∀ᶠ ε in 𝓝 (0 : ℝ),
      Maximum 4 (x0 + ε • w) + Maximum 4 (x0 + (-ε) • w) = 2 * Maximum 4 x0 := by
    filter_upwards [hsmall] with ε hε
    rw [mul_one] at hε
    have hε' : |(-ε)| < 1 ∧ |(-ε)| < |θ| := by rw [abs_neg]; exact hε
    have h0 : Maximum 4 x0 = if 0 < θ then T else T - θ + 0 := by
      have := hM 0 (by norm_num) (by rw [abs_zero]; exact abs_pos.2 hθ)
      rw [zero_smul, add_zero] at this
      exact this
    rw [hM ε hε.1 hε.2, hM (-ε) hε'.1 hε'.2, h0]
    split_ifs <;> ring
  have hc : ∀ᶠ ε in 𝓝 (0 : ℝ), Gm net.val.toZ c (x0 + ε • w) = ε * (1 / net.val.w₃ c) := by
    filter_upwards [ev_small0 1 one_pos] with ε hε
    rw [mul_one] at hε
    have b1 := abs_lt.1 hε
    have e := hG (x0 + ε • w)
    rw [maxA, maxB, eα, eα', eβ, eβ', max_eq_right (by linarith), max_eq_right (by linarith)] at e
    have hdc' : net.val.w₃ c ≠ 0 := hdc.ne'
    field_simp
    linarith
  exact minus_kink net.val.toZ hz hnm hnc hmc hdn hdc hβm hβc x0 w hrow hmax
    (one_div_ne_zero hdc.ne') hc

/-! ## The cases -/

lemma lin4 {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) (u x : Point 4) :
    lin u x = u p * x p + u q * x q + u r * x r + u s * x s := by
  unfold lin
  exact sum4 p q r s hpq hpr hps hqr hqs hrs (fun i => u i * x i)

lemma rows4_sN {nt : ZNet 4 7 3} {P1 P2 N1 N2 : Fin 7} (R : Rows4 nt P1 P2 N1 N2) {N : Fin 7}
    (hN : N = N1 ∨ N = N2) : nt.s N ≠ 0 := by
  rcases hN with e | e <;> rw [e]
  exacts [R.sN1.ne, R.sN2.ne]

/-- **Case I**: no positive-sum class survives; then each one is carried by a cancelling
negative-sum row, and every class has `Ω_c = 0`. -/
theorem caseI73 (net : ExactFiber 4 7 3) {c : Fin 3} (hnp : WipNormal73z2.NoProp net.val.toZ)
    {P1 P2 N1 N2 : Fin 7} (R : Rows4 net.val.toZ P1 P2 N1 N2)
    (hW1 : net.val.toZ.W c P1 ≠ 0)
    (hτ : net.val.toZ.W c P1 * net.val.toZ.s P1 + net.val.toZ.W c P2 * net.val.toZ.s P2 = 0)
    (h1 : Omega net.val.toZ c (fhat net.val.toZ P1) = 0)
    (h2 : Omega net.val.toZ c (fhat net.val.toZ P2) = 0) : CorrZero73 net c := by
  set nt := net.val.toZ
  have hU := fhat_ne_P nt hnp R.p12 R.sP1 R.sP2
  have hW2 : nt.W c P2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at hτ
    exact hW1 ((mul_eq_zero.1 hτ).resolve_right R.sP1.ne')
  have hw1 : nt.W c P1 * |nt.s P1| ≠ 0 := mul_ne_zero hW1 (abs_pos.2 R.sP1.ne').ne'
  have hw2 : nt.W c P2 * |nt.s P2| ≠ 0 := mul_ne_zero hW2 (abs_pos.2 R.sP2.ne').ne'
  have g1 := h1
  have g2 := h2
  rw [R.omega, if_pos rfl, if_neg (Ne.symm hU), add_zero] at g1
  rw [R.omega, if_neg hU, if_pos rfl, zero_add] at g2
  have k1 : fhat nt N1 = fhat nt P1 ∨ fhat nt N2 = fhat nt P1 := by
    by_contra hno
    push_neg at hno
    rw [if_neg hno.1, if_neg hno.2] at g1
    exact hw1 (by linarith)
  have k2 : fhat nt N1 = fhat nt P2 ∨ fhat nt N2 = fhat nt P2 := by
    by_contra hno
    push_neg at hno
    rw [if_neg hno.1, if_neg hno.2] at g2
    exact hw2 (by linarith)
  have hN1 : Omega nt c (fhat nt N1) = 0 := by
    rcases k1 with a | a
    · rw [a]; exact h1
    · rcases k2 with b | b
      · rw [b]; exact h2
      · exact absurd (a.symm.trans b) hU
  have hN2 : Omega nt c (fhat nt N2) = 0 := by
    rcases k1 with a | a
    · rcases k2 with b | b
      · exact absurd (a.symm.trans b) hU
      · rw [b]; exact h2
    · rw [a]; exact h1
  intro j hj
  rcases R.cov j hj with e | e | e | e <;> rw [e]
  exacts [h1, h2, hN1, hN2]

/-- **Frame signs `(+, -)`** (`(a, b) = (q, r)`): a positive-sum class on the line through
`-e_q`, `-e_r` does not survive. -/
theorem nosurv_qr (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3)
    (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s)
    (hsurv : ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 →
      0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r ∧
        (0 ≤ fhat net.val.toZ j q ∨ 0 ≤ fhat net.val.toZ j s))
    {P1 P2 N1 N2 : Fin 7} (R : Rows4 net.val.toZ P1 P2 N1 N2)
    (hl1 : fhat net.val.toZ P1 p = 0 ∧ fhat net.val.toZ P1 s = 0)
    (hl2 : fhat net.val.toZ P2 p = 0 ∧ fhat net.val.toZ P2 s = 0) :
    Omega net.val.toZ c (fhat net.val.toZ P1) = 0 := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  obtain ⟨fps, -, -⟩ := roots_z3 hR hnp hz hroot
  set nt := net.val.toZ
  have hU := fhat_ne_P nt hnp R.p12 R.sP1 R.sP2
  have hUN := fhat_ne_N nt hnp R.n12 R.sN1 R.sN2
  by_contra hΩ
  obtain ⟨-, hr1, -⟩ := hsurv P1 R.sP1.ne' hΩ
  have s1 := fsum4 nt R.sP1.ne' hpq hpr hps hqr hqs hrs
  have hq1 : fhat nt P1 q < 0 := by linarith [hl1.1, hl1.2]
  have hv := visible73 hR hnp (Or.inl rfl) (Or.inr rfl) hps hpq hpr hqs.symm hrs.symm hqr fps
    (fhat nt P1) hq1
  have hout : ¬ (fhat nt P2 q = fhat nt P1 q ∧ fhat nt P2 r = fhat nt P1 r) := by
    rintro ⟨e1, e2⟩
    exact hU (pt_ext4 hpq hpr hps hqr hqs hrs (by rw [hl1.1, hl2.1]) e1.symm e2.symm
      (by rw [hl1.2, hl2.2]))
  obtain ⟨N, hN, hc, hd, hne, hΩN, -⟩ := partner73 R hUN hv hΩ hout
  have hsN := rows4_sN R hN
  obtain ⟨hNp, -, hNqs⟩ := hsurv N hsN hΩN
  have hNs : 0 ≤ fhat nt N s := hNqs.resolve_left (by rw [hc]; exact not_le.2 hq1)
  have sN := fsum4 nt hsN hpq hpr hps hqr hqs hrs
  have e1 : fhat nt N p = 0 := by linarith [hl1.1, hl1.2]
  have e2 : fhat nt N s = 0 := by linarith [hl1.1, hl1.2]
  exact hne (pt_ext4 hpq hpr hps hqr hqs hrs (by rw [e1, hl1.1]) hc hd (by rw [e2, hl1.2]))

/-- **Frame signs `(-, +)`** (`(a, b) = (p, s)`): a positive-sum class on the line through
`-e_p`, `-e_s` does not survive. -/
theorem nosurv_ps (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3)
    (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s)
    (hsurv : ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 →
      0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r ∧
        (0 ≤ fhat net.val.toZ j q ∨ 0 ≤ fhat net.val.toZ j s))
    {P1 P2 N1 N2 : Fin 7} (R : Rows4 net.val.toZ P1 P2 N1 N2)
    (hl1 : fhat net.val.toZ P1 q = 0 ∧ fhat net.val.toZ P1 r = 0)
    (hl2 : fhat net.val.toZ P2 q = 0 ∧ fhat net.val.toZ P2 r = 0) :
    Omega net.val.toZ c (fhat net.val.toZ P1) = 0 := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  obtain ⟨-, fqr, -⟩ := roots_z3 hR hnp hz hroot
  set nt := net.val.toZ
  have hU := fhat_ne_P nt hnp R.p12 R.sP1 R.sP2
  have hUN := fhat_ne_N nt hnp R.n12 R.sN1 R.sN2
  by_contra hΩ
  obtain ⟨hp1, -, -⟩ := hsurv P1 R.sP1.ne' hΩ
  have s1 := fsum4 nt R.sP1.ne' hpq hpr hps hqr hqs hrs
  have hs1 : fhat nt P1 s < 0 := by linarith [hl1.1, hl1.2]
  have hv := visible73 hR hnp (Or.inr rfl) (Or.inl rfl) hqr hqs hpq.symm hrs hpr.symm hps.symm
    (freePair_swap34.1 fqr) (fhat nt P1) hs1
  have hout : ¬ (fhat nt P2 s = fhat nt P1 s ∧ fhat nt P2 p = fhat nt P1 p) := by
    rintro ⟨e1, e2⟩
    exact hU (pt_ext4 hpq hpr hps hqr hqs hrs e2.symm (by rw [hl1.1, hl2.1])
      (by rw [hl1.2, hl2.2]) e1.symm)
  obtain ⟨N, hN, hc, hd, hne, hΩN, -⟩ := partner73 R hUN hv hΩ hout
  have hsN := rows4_sN R hN
  obtain ⟨-, hNr, hNqs⟩ := hsurv N hsN hΩN
  have hNq : 0 ≤ fhat nt N q := hNqs.resolve_right (by rw [hc]; exact not_le.2 hs1)
  have sN := fsum4 nt hsN hpq hpr hps hqr hqs hrs
  have e1 : fhat nt N q = 0 := by linarith [hl1.1, hl1.2]
  have e2 : fhat nt N r = 0 := by linarith [hl1.1, hl1.2]
  exact hne (pt_ext4 hpq hpr hps hqr hqs hrs hd (by rw [e1, hl1.1]) (by rw [e2, hl1.2]) hc)

/-- **Frame signs `(-, -)`** (`(a, b) = (p, r)`): a positive-sum class on the line through
`-e_p`, `-e_r` does not survive. -/
theorem nosurv_pr (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s)
    (hsurv : ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 →
      0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r ∧
        (0 ≤ fhat net.val.toZ j q ∨ 0 ≤ fhat net.val.toZ j s))
    {P : Fin 7} (hsP : net.val.toZ.s P ≠ 0)
    (hl : fhat net.val.toZ P q = 0 ∧ fhat net.val.toZ P s = 0) :
    Omega net.val.toZ c (fhat net.val.toZ P) = 0 := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  by_contra hΩ
  obtain ⟨hp1, hr1, -⟩ := hsurv P hsP hΩ
  have s1 := fsum4 net.val.toZ hsP hpq hpr hps hqr hqs hrs
  linarith [hl.1, hl.2]

open Classical in
/-- **Frame signs `(+, +)`** (`(a, b) = (q, s)`): the partner of a surviving positive-sum class
lies off the line, with nonnegative `p`- and `r`-coordinates of positive sum. -/
theorem partner_qs (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3)
    (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s)
    (hsurv : ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 →
      0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r ∧
        (0 ≤ fhat net.val.toZ j q ∨ 0 ≤ fhat net.val.toZ j s))
    {P1 P2 N1 N2 : Fin 7} (R : Rows4 net.val.toZ P1 P2 N1 N2)
    (hl1 : fhat net.val.toZ P1 p = 0 ∧ fhat net.val.toZ P1 r = 0)
    (hl2 : fhat net.val.toZ P2 p = 0 ∧ fhat net.val.toZ P2 r = 0)
    (hΩ : Omega net.val.toZ c (fhat net.val.toZ P1) ≠ 0) :
    ∃ N, (N = N1 ∨ N = N2) ∧ 0 ≤ fhat net.val.toZ N p ∧ 0 ≤ fhat net.val.toZ N r ∧
      0 < fhat net.val.toZ N p + fhat net.val.toZ N r ∧
      ((fhat net.val.toZ N r = 0 ∧ fhat net.val.toZ N q = fhat net.val.toZ P1 q ∧
          fhat net.val.toZ N s = fhat net.val.toZ P1 s - fhat net.val.toZ N p) ∨
        (fhat net.val.toZ N p = 0 ∧ fhat net.val.toZ N s = fhat net.val.toZ P1 s ∧
          fhat net.val.toZ N q = fhat net.val.toZ P1 q - fhat net.val.toZ N r)) ∧
      (∀ N', (N' = N1 ∨ N' = N2) → N' ≠ N → fhat net.val.toZ N' = fhat net.val.toZ P2 →
        net.val.toZ.W c P1 * |net.val.toZ.s P1| + net.val.toZ.W c N * |net.val.toZ.s N| = 0) := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  obtain ⟨fps, fqr, -⟩ := roots_z3 hR hnp hz hroot
  set nt := net.val.toZ
  have hU := fhat_ne_P nt hnp R.p12 R.sP1 R.sP2
  have hUN := fhat_ne_N nt hnp R.n12 R.sN1 R.sN2
  have s1 := fsum4 nt R.sP1.ne' hpq hpr hps hqr hqs hrs
  have s2 := fsum4 nt R.sP2.ne' hpq hpr hps hqr hqs hrs
  by_cases hq1 : fhat nt P1 q < 0
  · have hv := visible73 hR hnp (Or.inl rfl) (Or.inr rfl) hps hpq hpr hqs.symm hrs.symm hqr fps
      (fhat nt P1) hq1
    have hout : ¬ (fhat nt P2 q = fhat nt P1 q ∧ fhat nt P2 r = fhat nt P1 r) := by
      rintro ⟨e1, e2⟩
      exact hU (pt_ext4 hpq hpr hps hqr hqs hrs (by rw [hl1.1, hl2.1]) e1.symm e2.symm
        (by linarith [hl1.1, hl1.2, hl2.1, hl2.2]))
    obtain ⟨N, hN, hc, hd, hne, hΩN, hfib⟩ := partner73 R hUN hv hΩ hout
    have hsN := rows4_sN R hN
    obtain ⟨hNp, hNr, -⟩ := hsurv N hsN hΩN
    have sN := fsum4 nt hsN hpq hpr hps hqr hqs hrs
    have hr0 : fhat nt N r = 0 := by rw [hd, hl1.2]
    have hp0 : fhat nt N p ≠ 0 := by
      intro h0
      exact hne (pt_ext4 hpq hpr hps hqr hqs hrs (by rw [h0, hl1.1]) hc hd
        (by linarith [hl1.1, hl1.2]))
    refine ⟨N, hN, hNp, hNr, ?_, Or.inl ⟨hr0, hc, by linarith [hl1.1, hl1.2]⟩, hfib⟩
    rw [hr0, add_zero]
    exact lt_of_le_of_ne hNp (Ne.symm hp0)
  · have hs1 : fhat nt P1 s < 0 := by
      have := not_lt.1 hq1
      linarith [hl1.1, hl1.2]
    have hv := visible73 hR hnp (Or.inr rfl) (Or.inl rfl) hqr hqs hpq.symm hrs hpr.symm hps.symm
      (freePair_swap34.1 fqr) (fhat nt P1) hs1
    have hout : ¬ (fhat nt P2 s = fhat nt P1 s ∧ fhat nt P2 p = fhat nt P1 p) := by
      rintro ⟨e1, e2⟩
      exact hU (pt_ext4 hpq hpr hps hqr hqs hrs e2.symm (by linarith [hl1.1, hl1.2, hl2.1, hl2.2])
        (by rw [hl1.2, hl2.2]) e1.symm)
    obtain ⟨N, hN, hc, hd, hne, hΩN, hfib⟩ := partner73 R hUN hv hΩ hout
    have hsN := rows4_sN R hN
    obtain ⟨hNp, hNr, -⟩ := hsurv N hsN hΩN
    have sN := fsum4 nt hsN hpq hpr hps hqr hqs hrs
    have hp0 : fhat nt N p = 0 := by rw [hd, hl1.1]
    have hr0 : fhat nt N r ≠ 0 := by
      intro h0
      exact hne (pt_ext4 hpq hpr hps hqr hqs hrs hd (by linarith [hl1.1, hl1.2])
        (by rw [h0, hl1.2]) hc)
    refine ⟨N, hN, hNp, hNr, ?_, Or.inr ⟨hp0, hc, by linarith [hl1.1, hl1.2]⟩, hfib⟩
    rw [hp0, zero_add]
    exact lt_of_le_of_ne hNr (Ne.symm hr0)

/-- **Case IV** (frame signs `(+, +)`): both positive-sum classes survive. Their partners are the
two negative-sum rows, with nonnegative `p`, `r`-coordinates of positive sum, while the crossing
point of the class segments lies on the line `u_p = u_r = 0`. -/
theorem caseIV_qs (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3)
    (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s)
    (hsurv : ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 →
      0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r ∧
        (0 ≤ fhat net.val.toZ j q ∨ 0 ≤ fhat net.val.toZ j s))
    {P1 P2 N1 N2 : Fin 7} (R : Rows4 net.val.toZ P1 P2 N1 N2)
    (hl1 : fhat net.val.toZ P1 p = 0 ∧ fhat net.val.toZ P1 r = 0)
    (hl2 : fhat net.val.toZ P2 p = 0 ∧ fhat net.val.toZ P2 r = 0)
    (hX : ∃ X, X ∈ segment ℝ (fhat net.val.toZ P1) (fhat net.val.toZ P2) ∧
      X ∈ segment ℝ (fhat net.val.toZ N1) (fhat net.val.toZ N2))
    (h1 : Omega net.val.toZ c (fhat net.val.toZ P1) ≠ 0)
    (h2 : Omega net.val.toZ c (fhat net.val.toZ P2) ≠ 0) : False := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  set nt := net.val.toZ
  have hU := fhat_ne_P nt hnp R.p12 R.sP1 R.sP2
  obtain ⟨N, hN, hNp, hNr, hNpos, hsh, -⟩ :=
    partner_qs net hR hnp hz hroot hsurv R hl1 hl2 h1
  obtain ⟨N', hN', hN'p, hN'r, hN'pos, hsh', -⟩ :=
    partner_qs net hR hnp hz hroot hsurv R.swapP hl2 hl1 h2
  by_cases hNN : N = N'
  · rw [← hNN] at hsh'
    rcases hsh with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases hsh' with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
    · exact hU (pt_ext4 hpq hpr hps hqr hqs hrs (by rw [hl1.1, hl2.1]) (a2.symm.trans b2)
        (by rw [hl1.2, hl2.2]) (by linarith [hl1.1, hl1.2, hl2.1, hl2.2]))
    · linarith
    · linarith
    · exact hU (pt_ext4 hpq hpr hps hqr hqs hrs (by rw [hl1.1, hl2.1])
        (by linarith [hl1.1, hl1.2, hl2.1, hl2.2]) (by rw [hl1.2, hl2.2]) (a2.symm.trans b2))
  · have cover : ∀ M, (M = N1 ∨ M = N2) → M = N ∨ M = N' := by
      intro M hM
      rcases hN with e | e <;> rcases hN' with e' | e' <;> rcases hM with eM | eM <;>
        first
        | exact Or.inl (eM.trans e.symm)
        | exact Or.inr (eM.trans e'.symm)
        | exact absurd (e.trans e'.symm) hNN
    have pos : ∀ M, (M = N1 ∨ M = N2) → 0 ≤ fhat nt M p ∧ 0 ≤ fhat nt M r ∧
        0 < fhat nt M p + fhat nt M r := by
      intro M hM
      rcases cover M hM with e | e <;> rw [e]
      exacts [⟨hNp, hNr, hNpos⟩, ⟨hN'p, hN'r, hN'pos⟩]
    obtain ⟨-, -, S1⟩ := pos N1 (Or.inl rfl)
    obtain ⟨-, -, S2⟩ := pos N2 (Or.inr rfl)
    obtain ⟨X, ⟨a1, b1, -, -, -, hX1⟩, ⟨a2, b2, ha2, hb2, hab2, hX2⟩⟩ := hX
    have xp1 : X p = a1 * fhat nt P1 p + b1 * fhat nt P2 p := by
      rw [← hX1]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have xr1 : X r = a1 * fhat nt P1 r + b1 * fhat nt P2 r := by
      rw [← hX1]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have xp2 : X p = a2 * fhat nt N1 p + b2 * fhat nt N2 p := by
      rw [← hX2]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have xr2 : X r = a2 * fhat nt N1 r + b2 * fhat nt N2 r := by
      rw [← hX2]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hl1.1, hl2.1] at xp1
    rw [hl1.2, hl2.2] at xr1
    have hsum : a2 * (fhat nt N1 p + fhat nt N1 r) + b2 * (fhat nt N2 p + fhat nt N2 r) = 0 := by
      linarith
    rcases eq_or_lt_of_le ha2 with h0 | h0
    · rw [← h0] at hab2 hsum
      have : b2 = 1 := by linarith
      rw [this] at hsum
      linarith
    · have := mul_pos h0 S1
      have := mul_nonneg hb2 S2.le
      linarith

/-- **Case II, core** (frame signs `(+, +)`): the class of `P1` survives with the partner `N1`,
the class of `P2` is that of `N2` with cancelling weights. Then `β_c = 0` and
`d_c Gm_c = A - B - θ (x_α - x_β)` with `θ ≠ 0`, contradicting `gm_test`. -/
theorem caseII_core (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) {f1 f2 f3 : Fin 7} {κ1 κ2 κ3 : ℝ} (h1 : κ1 ≠ 0)
    (h2 : κ2 ≠ 0) (h3 : κ3 ≠ 0)
    (hA1 : net.val.toZ.A f1 = κ1 • (unitVec p - unitVec q))
    (hA2 : net.val.toZ.A f2 = κ2 • (unitVec r - unitVec s))
    (hA3 : net.val.toZ.A f3 = κ3 • (unitVec p - unitVec r))
    (hzero : ∀ j, net.val.toZ.s j = 0 → j = f1 ∨ j = f2 ∨ j = f3)
    {P1 P2 N1 N2 : Fin 7} (R : Rows4 net.val.toZ P1 P2 N1 N2)
    (hW1 : net.val.toZ.W c P1 ≠ 0)
    (hτ : net.val.toZ.W c P1 * net.val.toZ.s P1 + net.val.toZ.W c P2 * net.val.toZ.s P2 = 0)
    (hl1 : fhat net.val.toZ P1 p = 0 ∧ fhat net.val.toZ P1 r = 0)
    (hpos : 0 < fhat net.val.toZ N1 p + fhat net.val.toZ N1 r)
    (hsh : (fhat net.val.toZ N1 r = 0 ∧ fhat net.val.toZ N1 q = fhat net.val.toZ P1 q ∧
          fhat net.val.toZ N1 s = fhat net.val.toZ P1 s - fhat net.val.toZ N1 p) ∨
        (fhat net.val.toZ N1 p = 0 ∧ fhat net.val.toZ N1 s = fhat net.val.toZ P1 s ∧
          fhat net.val.toZ N1 q = fhat net.val.toZ P1 q - fhat net.val.toZ N1 r))
    (hb : fhat net.val.toZ N2 = fhat net.val.toZ P2)
    (hωb : net.val.toZ.W c P2 * |net.val.toZ.s P2| + net.val.toZ.W c N2 * |net.val.toZ.s N2| = 0)
    (hωN : net.val.toZ.W c P1 * |net.val.toZ.s P1| + net.val.toZ.W c N1 * |net.val.toZ.s N1| = 0) :
    False := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, hdc, -, hpq, hpr, hps, hqr, hqs, hrs, hcomp, -⟩ := hR'
  set nt := net.val.toZ with hnt
  rw [abs_of_pos R.sP1, abs_of_neg R.sN1] at hωN
  rw [abs_of_pos R.sP2, abs_of_neg R.sN2] at hωb
  have hβc : nt.negIn.Tp c = 0 := by
    rw [R.negTp]
    linarith
  have hGm : ∀ x, net.val.w₃ c * Gm nt c x = max (x p) (x q) - max (x r) (x s) +
      net.val.w₃ c * (nt.W c P1 * nt.s P1) * (lin (fhat nt P1) x - lin (fhat nt N1) x) := by
    intro x
    rw [R.gm, mul_sub, hcomp, lin_A_fhat nt R.sP1.ne', lin_A_fhat nt R.sP2.ne',
      lin_A_fhat nt R.sN1.ne, lin_A_fhat nt R.sN2.ne, hb]
    linear_combination (net.val.w₃ c * lin (fhat nt P2) x) * hωb +
      (net.val.w₃ c * lin (fhat nt N1) x) * hωN
  have hK : net.val.w₃ c * (nt.W c P1 * nt.s P1) ≠ 0 :=
    mul_ne_zero hdc.ne' (mul_ne_zero hW1 R.sP1.ne')
  rcases hsh with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · have hNp : 0 < fhat nt N1 p := by linarith
    refine gm_test net hR hβc h1 h2 h3 hA1 hA2 hA3 hzero (α := p) (α' := q) (β := s) (β' := r)
      (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (θ := net.val.w₃ c * (nt.W c P1 * nt.s P1) * fhat nt N1 p) (mul_ne_zero hK hNp.ne') ?_
    intro x
    rw [hGm, lin4 hpq hpr hps hqr hqs hrs, lin4 hpq hpr hps hqr hqs hrs, hl1.1, hl1.2, a1, a2, a3]
    ring
  · have hNr : 0 < fhat nt N1 r := by linarith
    refine gm_test net hR hβc h1 h2 h3 hA1 hA2 hA3 hzero (α := q) (α' := p) (β := r) (β' := s)
      (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (θ := -(net.val.w₃ c * (nt.W c P1 * nt.s P1) * fhat nt N1 r))
      (neg_ne_zero.2 (mul_ne_zero hK hNr.ne')) ?_
    intro x
    rw [hGm, lin4 hpq hpr hps hqr hqs hrs, lin4 hpq hpr hps hqr hqs hrs, hl1.1, hl1.2, a1, a2, a3]
    ring

/-- **Case II** (frame signs `(+, +)`): exactly the class of `P1` survives. -/
theorem caseII_qs (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3)
    (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s)
    (hsurv : ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 →
      0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r ∧
        (0 ≤ fhat net.val.toZ j q ∨ 0 ≤ fhat net.val.toZ j s))
    {f1 f2 f3 : Fin 7} {κ1 κ2 κ3 : ℝ} (h1 : κ1 ≠ 0) (h2 : κ2 ≠ 0) (h3 : κ3 ≠ 0)
    (hA1 : net.val.toZ.A f1 = κ1 • (unitVec p - unitVec q))
    (hA2 : net.val.toZ.A f2 = κ2 • (unitVec r - unitVec s))
    (hA3 : net.val.toZ.A f3 = κ3 • (unitVec p - unitVec r))
    (hzero : ∀ j, net.val.toZ.s j = 0 → j = f1 ∨ j = f2 ∨ j = f3)
    {P1 P2 N1 N2 : Fin 7} (R : Rows4 net.val.toZ P1 P2 N1 N2)
    (hW1 : net.val.toZ.W c P1 ≠ 0)
    (hτ : net.val.toZ.W c P1 * net.val.toZ.s P1 + net.val.toZ.W c P2 * net.val.toZ.s P2 = 0)
    (hl1 : fhat net.val.toZ P1 p = 0 ∧ fhat net.val.toZ P1 r = 0)
    (hl2 : fhat net.val.toZ P2 p = 0 ∧ fhat net.val.toZ P2 r = 0)
    (hΩ1 : Omega net.val.toZ c (fhat net.val.toZ P1) ≠ 0)
    (hΩ2 : Omega net.val.toZ c (fhat net.val.toZ P2) = 0) : False := by
  obtain ⟨N, hN, hNp, hNr, hNpos, hsh, hfib⟩ :=
    partner_qs net hR hnp hz hroot hsurv R hl1 hl2 hΩ1
  set nt := net.val.toZ
  have hU := fhat_ne_P nt hnp R.p12 R.sP1 R.sP2
  have hW2 : nt.W c P2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at hτ
    exact hW1 ((mul_eq_zero.1 hτ).resolve_right R.sP1.ne')
  have hw2 : nt.W c P2 * |nt.s P2| ≠ 0 := mul_ne_zero hW2 (abs_pos.2 R.sP2.ne').ne'
  rw [R.omega, if_neg hU, if_pos rfl, zero_add] at hΩ2
  have hNu2 : fhat nt N ≠ fhat nt P2 := fun e => by
    have : fhat nt N p + fhat nt N r = 0 := by rw [e, hl2.1, hl2.2]; ring
    linarith
  rcases hN with e | e
  · rw [e] at hNu2 hNpos hsh
    rw [if_neg hNu2, add_zero] at hΩ2
    have hb : fhat nt N2 = fhat nt P2 := by
      by_contra hb
      rw [if_neg hb] at hΩ2
      exact hw2 (by linarith)
    rw [if_pos hb] at hΩ2
    have hωN := hfib N2 (Or.inr rfl) (by rw [e]; exact R.n12.symm) hb
    rw [e] at hωN
    exact caseII_core net hR h1 h2 h3 hA1 hA2 hA3 hzero R hW1 hτ hl1 hNpos hsh hb hΩ2 hωN
  · rw [e] at hNu2 hNpos hsh
    rw [if_neg hNu2, add_zero] at hΩ2
    have hb : fhat nt N1 = fhat nt P2 := by
      by_contra hb
      rw [if_neg hb, add_zero] at hΩ2
      exact hw2 hΩ2
    rw [if_pos hb] at hΩ2
    have hωN := hfib N1 (Or.inl rfl) (by rw [e]; exact R.n12) hb
    rw [e] at hωN
    exact caseII_core net hR h1 h2 h3 hA1 hA2 hA3 hzero R.swapN hW1 hτ hl1 hNpos hsh hb hΩ2 hωN

/-! ## The step theorem -/

/-- **One root, survivors with a single negative coordinate** (step `a6d`). At `z = 3` with the
root `(p, r)`, if every class with `Ω_c ≠ 0` is nonnegative at `p` and at `r` and nonnegative at
`q` or at `s`, then `Ω_c` vanishes on every class. -/
theorem z3_rootII (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3) (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s)
    (hsurv : ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 →
      0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r ∧ (0 ≤ fhat net.val.toZ j q ∨ 0 ≤ fhat net.val.toZ j s)) : CorrZero73 net c := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, hTc, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  obtain ⟨f1, f2, f3, κ1, κ2, κ3, h1, h2, h3, hA1, hA2, hA3, hzero⟩ := rows73 net hR hz hroot
  obtain ⟨hc, γ, hn⟩ := coeffs73 net hR h1 h2 h3 hA1 hA2 hA3 hzero
  obtain ⟨P1, P2, N1, N2, hP12, hN12, sP1, sP2, sN1, sN2, hcov, hX⟩ := z3_crossing net hz
  have R : Rows4 net.val.toZ P1 P2 N1 N2 := ⟨hP12, hN12, sP1, sP2, sN1, sN2, hcov⟩
  have hab : (if 0 < κ1 then q else p) ≠ (if 0 < κ2 then s else r) := by
    split_ifs
    exacts [hqs, hqr, hps, hpr]
  obtain ⟨hW1, hτ, hline⟩ := pline73 R hab hc hn hTc
  have hτ' : net.val.toZ.W c P2 * net.val.toZ.s P2 + net.val.toZ.W c P1 * net.val.toZ.s P1 = 0 :=
    by linarith
  have hW2 : net.val.toZ.W c P2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at hτ
    exact hW1 ((mul_eq_zero.1 hτ).resolve_right R.sP1.ne')
  by_cases k1 : 0 < κ1 <;> by_cases k2 : 0 < κ2
  · -- `(a, b) = (q, s)`
    rw [if_pos k1, if_pos k2] at hline
    have hl1 : fhat net.val.toZ P1 p = 0 ∧ fhat net.val.toZ P1 r = 0 :=
      ⟨(hline p hpq hps).1, (hline r hqr.symm hrs).1⟩
    have hl2 : fhat net.val.toZ P2 p = 0 ∧ fhat net.val.toZ P2 r = 0 :=
      ⟨(hline p hpq hps).2, (hline r hqr.symm hrs).2⟩
    by_cases e1 : Omega net.val.toZ c (fhat net.val.toZ P1) = 0 <;>
      by_cases e2 : Omega net.val.toZ c (fhat net.val.toZ P2) = 0
    · exact caseI73 net hnp R hW1 hτ e1 e2
    · exact (caseII_qs net hR hnp hz hroot hsurv h1 h2 h3 hA1 hA2 hA3 hzero R.swapP hW2 hτ' hl2 hl1
        e2 e1).elim
    · exact (caseII_qs net hR hnp hz hroot hsurv h1 h2 h3 hA1 hA2 hA3 hzero R hW1 hτ hl1 hl2
        e1 e2).elim
    · exact (caseIV_qs net hR hnp hz hroot hsurv R hl1 hl2 hX e1 e2).elim
  · -- `(a, b) = (q, r)`
    rw [if_pos k1, if_neg k2] at hline
    have hl1 : fhat net.val.toZ P1 p = 0 ∧ fhat net.val.toZ P1 s = 0 :=
      ⟨(hline p hpq hpr).1, (hline s hqs.symm hrs.symm).1⟩
    have hl2 : fhat net.val.toZ P2 p = 0 ∧ fhat net.val.toZ P2 s = 0 :=
      ⟨(hline p hpq hpr).2, (hline s hqs.symm hrs.symm).2⟩
    exact caseI73 net hnp R hW1 hτ (nosurv_qr net hR hnp hz hroot hsurv R hl1 hl2)
      (nosurv_qr net hR hnp hz hroot hsurv R.swapP hl2 hl1)
  · -- `(a, b) = (p, s)`
    rw [if_neg k1, if_pos k2] at hline
    have hl1 : fhat net.val.toZ P1 q = 0 ∧ fhat net.val.toZ P1 r = 0 :=
      ⟨(hline q hpq.symm hqs).1, (hline r hpr.symm hrs).1⟩
    have hl2 : fhat net.val.toZ P2 q = 0 ∧ fhat net.val.toZ P2 r = 0 :=
      ⟨(hline q hpq.symm hqs).2, (hline r hpr.symm hrs).2⟩
    exact caseI73 net hnp R hW1 hτ (nosurv_ps net hR hnp hz hroot hsurv R hl1 hl2)
      (nosurv_ps net hR hnp hz hroot hsurv R.swapP hl2 hl1)
  · -- `(a, b) = (p, r)`
    rw [if_neg k1, if_neg k2] at hline
    exact caseI73 net hnp R hW1 hτ
      (nosurv_pr net hR hsurv R.sP1.ne' ⟨(hline q hpq.symm hqr).1, (hline s hps.symm hrs.symm).1⟩)
      (nosurv_pr net hR hsurv R.sP2.ne' ⟨(hline q hpq.symm hqr).2, (hline s hps.symm hrs.symm).2⟩)

end MaxCaterpillar.Fiber.WipRelay73

#print axioms MaxCaterpillar.Fiber.WipRelay73.minus_kink
#print axioms MaxCaterpillar.Fiber.WipRelay73.coeffs73
#print axioms MaxCaterpillar.Fiber.WipRelay73.pline73
#print axioms MaxCaterpillar.Fiber.WipRelay73.gm_test
#print axioms MaxCaterpillar.Fiber.WipRelay73.z3_rootII
