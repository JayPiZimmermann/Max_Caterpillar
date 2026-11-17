import research.sN.wip_counts.normal73z2.arch.Roles

/-! # Far-field crease analysis: the positive stationary neuron vanishes on free wedges

For a bias-free network `nt` whose far-field function `nt.rest` (the limit of the network along
`x + t·1`, `t → +∞`, see `Frontier/Asymptotics.lean`) is the maximum of four inputs (possibly
after the reflection `x ↦ -x`, which is the far field at `-∞`), let `{a,b}` be a pair of
coordinates such that no translation-invariant first-hidden-layer row is a nonzero multiple of
`e_a - e_b` (`C73.FreePair`). The maximum has a convex crease on the wedge
`x_a = x_b ≥ x_c, x_d`. If `k0` is the only second-hidden-layer neuron with zero diagonal slope
that may have positive output weight, then its far-field preactivation `nt.Gp k0` vanishes on
the whole closed wedge (`gate_zero_wedge`), and it is not identically zero (`gate_ne_zero`).

The sign `e = ±1` treats both ends: `e = 1` with `nt = net` (`ZNet.max_plus`), `e = -1` with
`nt = net.negIn` (`ZNet.max_minus`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipNormal73z2.R1S73

open BigOperators Filter Topology
open MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipNormal73z2.C73

variable {N h₁ h₂ : ℕ}

lemma continuous_lin (c : Point N) : Continuous (lin c) := by
  show Continuous fun x : Point N => ∑ i, c i * x i
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)

lemma continuous_Gp (nt : ZNet N h₁ h₂) (k : Fin h₂) : Continuous (nt.Gp k) := by
  show Continuous fun x : Point N =>
    ∑ j, nt.W k j * pick (nt.s j) (lin (nt.A j) x) (relu (lin (nt.A j) x))
  refine continuous_finset_sum _ fun j _ => continuous_const.mul ?_
  rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
  · have : (fun x : Point N => pick (nt.s j) (lin (nt.A j) x) (relu (lin (nt.A j) x))) =
        fun _ => 0 := by
      funext x
      simp [pick, hs, not_lt.2 hs.le]
    rw [this]
    exact continuous_const
  · have : (fun x : Point N => pick (nt.s j) (lin (nt.A j) x) (relu (lin (nt.A j) x))) =
        fun x => relu (lin (nt.A j) x) := by
      funext x
      simp [pick, hs]
    rw [this]
    exact continuous_relu.comp (continuous_lin _)
  · have : (fun x : Point N => pick (nt.s j) (lin (nt.A j) x) (relu (lin (nt.A j) x))) =
        fun x => lin (nt.A j) x := by
      funext x
      simp [pick, hs]
    rw [this]
    exact continuous_lin _

/-- If near `q` in direction `v` all translation-invariant rows keep their sign, every far-field
preactivation is affine on the segment `[q - εv, q + εv]`. -/
lemma Gp_midpoint (nt : ZNet N h₁ h₂) (q v : Point N) (ε : ℝ)
    (hloc : ∀ j, nt.s j = 0 → |ε * lin (nt.A j) v| < |lin (nt.A j) q| ∨
      (lin (nt.A j) q = 0 ∧ ε * lin (nt.A j) v = 0)) (k : Fin h₂) :
    nt.Gp k (q + ε • v) + nt.Gp k (q - ε • v) = 2 * nt.Gp k q := by
  unfold ZNet.Gp
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lin_add_right, lin_sub_right, lin_smul_right]
  unfold pick
  split_ifs with h1 h2
  · ring
  · ring
  · have h0 : nt.s j = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    have := relu_second_diff_zero (hloc j h0)
    linear_combination nt.W k j * this

/-- Midpoint concavity of the far-field function when every stationary neuron either has
nonpositive output weight or is affine on the segment. -/
theorem rest_second_diff_le' (nt : ZNet N h₁ h₂) (q v : Point N) (ε : ℝ)
    (hloc : ∀ j, nt.s j = 0 → |ε * lin (nt.A j) v| < |lin (nt.A j) q| ∨
      (lin (nt.A j) q = 0 ∧ ε * lin (nt.A j) v = 0))
    (hk : ∀ k, nt.Tp k = 0 → nt.d k ≤ 0 ∨
      relu (nt.Gp k (q + ε • v)) + relu (nt.Gp k (q - ε • v)) = 2 * relu (nt.Gp k q)) :
    nt.rest (q + ε • v) + nt.rest (q - ε • v) ≤ 2 * nt.rest q := by
  unfold ZNet.rest
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hmid := Gp_midpoint nt q v ε hloc k
  unfold pick
  split_ifs with h1 h2
  · have e : nt.d k * nt.Gp k (q + ε • v) + nt.d k * nt.Gp k (q - ε • v) =
        2 * (nt.d k * nt.Gp k q) := by linear_combination nt.d k * hmid
    exact e.le
  · simp
  · have h0 : nt.Tp k = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    rcases hk k h0 with hd | he
    · have hm := relu_midpoint _ _ _ hmid
      have := mul_le_mul_of_nonpos_left hm hd
      linarith
    · have e : nt.d k * relu (nt.Gp k (q + ε • v)) + nt.d k * relu (nt.Gp k (q - ε • v)) =
          2 * (nt.d k * relu (nt.Gp k q)) := by linear_combination nt.d k * he
      exact e.le

/-- The point with coordinates `0, 0, -lam, -1` at `a, b, c, d`: for `lam ≥ 0` a point of the
wedge `x_a = x_b ≥ x_c, x_d`. -/
noncomputable def wpt (c d : Fin 4) (lam : ℝ) : Point 4 :=
  (-lam) • unitVec c + (-1 : ℝ) • unitVec d

lemma abs_eq_one_of_sq {e : ℝ} (he : e * e = 1) : |e| = 1 := by
  have h1 : |e| * |e| = 1 := by rw [abs_mul_abs_self, he]
  have h2 : (|e| - 1) * (|e| + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h | h
  · linarith
  · have := abs_nonneg e
    linarith

/-- **Core contradiction.** At a generic point of the wedge of a free pair, the stationary
neurons cannot all be concave or affine along `e_a - e_b`. -/
theorem tie_core (nt : ZNet 4 h₁ h₂) (e : ℝ) (he : e * e = 1)
    (hr : ∀ x, nt.rest (e • x) = Maximum 4 x)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (hfree : FreePair nt a b c d) {lam : ℝ} (hlam : 0 < lam)
    (hgen : ∀ j, lam * nt.A j c + nt.A j d = 0 → nt.A j c = 0 ∧ nt.A j d = 0)
    (hP : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k, nt.Tp k = 0 →
      nt.Gp k (e • wpt c d lam + ε • (e • (unitVec a - unitVec b))) +
        nt.Gp k (e • wpt c d lam - ε • (e • (unitVec a - unitVec b))) =
        2 * nt.Gp k (e • wpt c d lam) →
      nt.d k ≤ 0 ∨
      relu (nt.Gp k (e • wpt c d lam + ε • (e • (unitVec a - unitVec b)))) +
        relu (nt.Gp k (e • wpt c d lam - ε • (e • (unitVec a - unitVec b)))) =
        2 * relu (nt.Gp k (e • wpt c d lam))) : False := by
  have habs := abs_eq_one_of_sq he
  set q : Point 4 := wpt c d lam with hq
  set v : Point 4 := unitVec a - unitVec b with hv
  have hlq : ∀ j, lin (nt.A j) q = -(lam * nt.A j c + nt.A j d) := by
    intro j
    rw [hq, wpt, lin_add_right, lin_smul_right, lin_smul_right, lin_unitVec, lin_unitVec]
    ring
  have hlv : ∀ j, lin (nt.A j) v = nt.A j a - nt.A j b := by
    intro j
    rw [hv, lin_sub_right, lin_unitVec, lin_unitVec]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, lin (nt.A j) q ≠ 0 →
      |ε * lin (nt.A j) v| < |lin (nt.A j) q| := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hq0 : lin (nt.A j) q = 0
    · exact Filter.eventually_of_forall fun ε hne => absurd hq0 hne
    · exact (eventually_small (lin (nt.A j) v) (abs_pos.2 hq0)).mono fun ε hε _ => hε
  obtain ⟨ε, ⟨hε, hPε⟩, hεpos⟩ := ((hev.and hP).and self_mem_nhdsWithin).exists
  have hεpos' : (0 : ℝ) < ε := hεpos
  have hloc : ∀ j, nt.s j = 0 → |ε * lin (nt.A j) (e • v)| < |lin (nt.A j) (e • q)| ∨
      (lin (nt.A j) (e • q) = 0 ∧ ε * lin (nt.A j) (e • v) = 0) := by
    intro j hs
    rw [lin_smul_right, lin_smul_right]
    have e1 : |ε * (e * lin (nt.A j) v)| = |ε * lin (nt.A j) v| := by
      rw [abs_mul, abs_mul, abs_mul, habs, one_mul]
    have e2 : |e * lin (nt.A j) q| = |lin (nt.A j) q| := by
      rw [abs_mul, habs, one_mul]
    by_cases hq0 : lin (nt.A j) q = 0
    · right
      have hz : lam * nt.A j c + nt.A j d = 0 := by
        have := hlq j
        linarith
      obtain ⟨h1, h2⟩ := hgen j hz
      refine ⟨by rw [hq0, mul_zero], ?_⟩
      rw [hlv, hfree j hs h1 h2]
      ring
    · left
      rw [e1, e2]
      exact hε j hq0
  have hM0 : Maximum 4 q = 0 := by
    have := Maximum_tiePoint a b c d hab hac had hbc hbd hcd hcov hlam 0
    rw [abs_zero] at this
    rw [← this]
    congr 1
    simp [tiePoint, hq, wpt]
  have hMp : Maximum 4 (q + ε • v) = ε := by
    have := Maximum_tiePoint a b c d hab hac had hbc hbd hcd hcov hlam ε
    rw [abs_of_pos hεpos'] at this
    exact this
  have hMm : Maximum 4 (q - ε • v) = ε := by
    have := Maximum_tiePoint a b c d hab hac had hbc hbd hcd hcov hlam (-ε)
    rw [abs_neg, abs_of_pos hεpos'] at this
    have e' : q - ε • v = tiePoint a b c d lam (-ε) := by
      show q - ε • v = q + (-ε) • v
      rw [neg_smul, sub_eq_add_neg]
    rw [e', this]
  have hk : ∀ k, nt.Tp k = 0 → nt.d k ≤ 0 ∨
      relu (nt.Gp k (e • q + ε • (e • v))) + relu (nt.Gp k (e • q - ε • (e • v))) =
        2 * relu (nt.Gp k (e • q)) := fun k hT =>
    hPε k hT (Gp_midpoint nt (e • q) (e • v) ε hloc k)
  have key := rest_second_diff_le' nt (e • q) (e • v) ε hloc hk
  have E1 : e • q + ε • (e • v) = e • (q + ε • v) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have E2 : e • q - ε • (e • v) = e • (q - ε • v) := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [E1, E2, hr, hr, hr, hMp, hMm, hM0] at key
  linarith

/-- Genericity: all but finitely many `lam` satisfy the hypothesis `hgen` of `tie_core`. -/
lemma generic_of_not_mem (nt : ZNet 4 h₁ h₂) (c d : Fin 4) (lam : ℝ)
    (hlamB : lam ∉ Finset.univ.image (fun j : Fin h₁ => -nt.A j d / nt.A j c)) :
    ∀ j, lam * nt.A j c + nt.A j d = 0 → nt.A j c = 0 ∧ nt.A j d = 0 := by
  intro j hz
  by_cases hc0 : nt.A j c = 0
  · rw [hc0, mul_zero, zero_add] at hz
    exact ⟨hc0, hz⟩
  · exfalso
    apply hlamB
    rw [Finset.mem_image]
    refine ⟨j, Finset.mem_univ j, ?_⟩
    field_simp
    linarith

/-- At a generic point of the wedge of a free pair, the unique possibly positive stationary
neuron has vanishing far-field preactivation. -/
theorem gate_zero_generic (nt : ZNet 4 h₁ h₂) (e : ℝ) (he : e * e = 1)
    (hr : ∀ x, nt.rest (e • x) = Maximum 4 x)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (hfree : FreePair nt a b c d) {lam : ℝ} (hlam : 0 < lam)
    (hgen : ∀ j, lam * nt.A j c + nt.A j d = 0 → nt.A j c = 0 ∧ nt.A j d = 0)
    (k0 : Fin h₂) (hk0 : ∀ k, k ≠ k0 → nt.Tp k = 0 → nt.d k ≤ 0) :
    nt.Gp k0 (e • wpt c d lam) = 0 := by
  by_contra hne
  refine tie_core nt e he hr a b c d hab hac had hbc hbd hcd hcov hfree hlam hgen ?_
  have hc : Continuous fun ε : ℝ =>
      nt.Gp k0 (e • wpt c d lam + ε • (e • (unitVec a - unitVec b))) :=
    (continuous_Gp nt k0).comp (continuous_const.add (continuous_id.smul continuous_const))
  have ht := hc.tendsto 0
  simp only [zero_smul, add_zero] at ht
  have hb := ht (Metric.ball_mem_nhds (nt.Gp k0 (e • wpt c d lam)) (abs_pos.2 hne))
  filter_upwards [nhdsWithin_le_nhds hb] with ε hε k hT hmid
  by_cases hkk : k = k0
  · right
    subst hkk
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hε
    have := relu_second_diff_zero (Or.inl hε)
    have e1 : nt.Gp k (e • wpt c d lam) +
        (nt.Gp k (e • wpt c d lam + ε • (e • (unitVec a - unitVec b))) -
          nt.Gp k (e • wpt c d lam)) =
        nt.Gp k (e • wpt c d lam + ε • (e • (unitVec a - unitVec b))) := by ring
    have e2 : nt.Gp k (e • wpt c d lam) -
        (nt.Gp k (e • wpt c d lam + ε • (e • (unitVec a - unitVec b))) -
          nt.Gp k (e • wpt c d lam)) =
        nt.Gp k (e • wpt c d lam - ε • (e • (unitVec a - unitVec b))) := by linarith
    rw [e1, e2] at this
    exact this
  · exact Or.inl (hk0 k hkk hT)

lemma continuous_wpt (c d : Fin 4) : Continuous (wpt c d) := by
  show Continuous fun lam : ℝ => (-lam) • unitVec c + (-1 : ℝ) • unitVec d
  exact (continuous_neg.smul continuous_const).add continuous_const

/-- **The positive stationary neuron vanishes on the closed wedge of a free pair** (rays
through `wpt c d lam`, `lam ≥ 0`; `lam = 0` is the triple-tie ray `-e_d`). -/
theorem gate_zero_wedge (nt : ZNet 4 h₁ h₂) (e : ℝ) (he : e * e = 1)
    (hr : ∀ x, nt.rest (e • x) = Maximum 4 x)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (hfree : FreePair nt a b c d)
    (k0 : Fin h₂) (hk0 : ∀ k, k ≠ k0 → nt.Tp k = 0 → nt.d k ≤ 0) :
    ∀ lam : ℝ, 0 ≤ lam → nt.Gp k0 (e • wpt c d lam) = 0 := by
  classical
  intro lam0 hlam0
  by_contra hne
  have hc : Continuous fun lam : ℝ => nt.Gp k0 (e • wpt c d lam) :=
    (continuous_Gp nt k0).comp (continuous_const.smul (continuous_wpt c d))
  have hopen : ∀ᶠ lam in 𝓝 lam0, nt.Gp k0 (e • wpt c d lam) ≠ 0 :=
    hc.continuousAt.eventually_ne hne
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hopen
  obtain ⟨lam, hlamI, hlamB⟩ := (Set.Ioo_infinite (show lam0 < lam0 + δ by linarith)).exists_not_mem_finset
    (Finset.univ.image (fun j : Fin h₁ => -nt.A j d / nt.A j c))
  have hpos : 0 < lam := lt_of_le_of_lt hlam0 hlamI.1
  have hz := gate_zero_generic nt e he hr a b c d hab hac had hbc hbd hcd hcov hfree hpos
    (generic_of_not_mem nt c d lam hlamB) k0 hk0
  refine hball ?_ hz
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hlamI.1, hlamI.2]

/-- The positive stationary neuron is not identically zero in the far field. -/
theorem gate_ne_zero (nt : ZNet 4 h₁ h₂) (e : ℝ) (he : e * e = 1)
    (hr : ∀ x, nt.rest (e • x) = Maximum 4 x)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (hfree : FreePair nt a b c d)
    (k0 : Fin h₂) (hk0 : ∀ k, k ≠ k0 → nt.Tp k = 0 → nt.d k ≤ 0) :
    ¬ ∀ x, nt.Gp k0 x = 0 := by
  classical
  intro hzero
  obtain ⟨lam, hlam, hlamB⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_not_mem_finset
    (Finset.univ.image (fun j : Fin h₁ => -nt.A j d / nt.A j c))
  refine tie_core nt e he hr a b c d hab hac had hbc hbd hcd hcov hfree hlam
    (generic_of_not_mem nt c d lam hlamB) (Filter.eventually_of_forall fun ε k hT _ => ?_)
  by_cases hkk : k = k0
  · right
    subst hkk
    rw [hzero, hzero, hzero]
    simp [relu]
  · exact Or.inl (hk0 k hkk hT)

/-! ## The two ends -/

lemma rest_plus (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x) :
    ∀ x, net.rest ((1 : ℝ) • x) = Maximum 4 x := fun x => by
  rw [one_smul]
  exact ((net.max_plus h).2 x).symm

lemma rest_minus (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x) :
    ∀ x, net.negIn.rest ((-1 : ℝ) • x) = Maximum 4 x := fun x => by
  rw [neg_one_smul]
  exact ((net.max_minus h).2 x).symm

lemma freePair_negIn (net : ZNet 4 h₁ h₂) (a b c d : Fin 4) (hf : FreePair net a b c d) :
    FreePair net.negIn a b c d := by
  intro j hs hc hd
  rw [net.negIn_s] at hs
  have hc' : net.A j c = 0 := by
    have : -net.A j c = 0 := hc
    linarith
  have hd' : net.A j d = 0 := by
    have : -net.A j d = 0 := hd
    linarith
  have := hf j (by linarith) hc' hd'
  show -net.A j a = -net.A j b
  rw [this]

end MaxCaterpillar.Fiber.WipNormal73z2.R1S73
