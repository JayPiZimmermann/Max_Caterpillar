import research.sN.wip_counts.twogate73.roots.Far
import research.sN.wip_counts.normal73z2.arch.Roles

/-! # The comparison intercept vanishes on every closed free wedge

Let `net : ZNet 4 h₁ h₂` be exact for `max₄` and `k0` the only second-hidden-layer neuron that
can have zero slope along `+1` together with positive output weight.  For a free pair `{a,b}`
(no translation-invariant first-hidden-layer row is a nonzero multiple of `e_a - e_b`) the
intercept `Gp k0` vanishes on the whole closed wedge `x_a = x_b ≥ x_c, x_d` (`wedge_zero`).

Also: the decomposition `Gp k x = lin (ellp k) x + Σ_j W k j · [s_j = 0] relu (A_j x)`
(`Gp_split`), where `ellp k = Σ_{s_j > 0} W k j A_j` has coordinate sum `Tp k`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73.R1R

open BigOperators Filter Topology
open MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipNormal73z2.C73

variable {N h₁ h₂ : ℕ}

lemma continuous_lin' (c : Point N) : Continuous (lin c) := by
  show Continuous fun x : Point N => ∑ i, c i * x i
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)

lemma continuous_Gp' (nt : ZNet N h₁ h₂) (k : Fin h₂) : Continuous (nt.Gp k) := by
  show Continuous fun x : Point N =>
    ∑ j, nt.W k j * pick (nt.s j) (lin (nt.A j) x) (relu (lin (nt.A j) x))
  refine continuous_finset_sum _ fun j _ => continuous_const.mul ?_
  rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
  · have e : (fun x : Point N => pick (nt.s j) (lin (nt.A j) x) (relu (lin (nt.A j) x))) =
        fun _ => 0 := by
      funext x
      simp [pick, hs, not_lt.2 hs.le]
    rw [e]
    exact continuous_const
  · have e : (fun x : Point N => pick (nt.s j) (lin (nt.A j) x) (relu (lin (nt.A j) x))) =
        fun x => relu (lin (nt.A j) x) := by
      funext x
      simp [pick, hs]
    rw [e]
    exact continuous_relu.comp (continuous_lin' _)
  · have e : (fun x : Point N => pick (nt.s j) (lin (nt.A j) x) (relu (lin (nt.A j) x))) =
        fun x => lin (nt.A j) x := by
      funext x
      simp [pick, hs]
    rw [e]
    exact continuous_lin' _

/-- The linear part of the intercept: `Σ_{s_j > 0} W k j A_j`. -/
noncomputable def ellp (nt : ZNet N h₁ h₂) (k : Fin h₂) : Point N :=
  fun i => ∑ j, nt.W k j * pick (nt.s j) (nt.A j i) 0

lemma sum_ellp (nt : ZNet N h₁ h₂) (k : Fin h₂) : ∑ i, ellp nt k i = nt.Tp k := by
  unfold ellp ZNet.Tp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  unfold pick
  split_ifs
  · rfl
  · simp
  · simp

/-- The hinge part of the intercept: the rows with zero coordinate sum. -/
noncomputable def hinge (nt : ZNet N h₁ h₂) (k : Fin h₂) (x : Point N) : ℝ :=
  ∑ j, nt.W k j * pick (nt.s j) 0 (relu (lin (nt.A j) x))

theorem Gp_split (nt : ZNet N h₁ h₂) (k : Fin h₂) (x : Point N) :
    nt.Gp k x = lin (ellp nt k) x + hinge nt k x := by
  have hl : lin (ellp nt k) x = ∑ j, nt.W k j * pick (nt.s j) (lin (nt.A j) x) 0 := by
    unfold lin ellp
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold pick
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp
    · simp
  rw [hl]
  unfold ZNet.Gp hinge
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold pick
  split_ifs <;> ring

/-- **Vanishing on the closed free wedge.** -/
theorem wedge_zero (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d)
    (hfree : FreePair net a b c d)
    (q : Point 4) (hq : q a = q b) (hmax : ∀ i, q i ≤ q a) :
    net.Gp k0 q = 0 := by
  classical
  let B : Finset ℝ := Finset.univ.image (fun j : Fin h₁ => -net.A j c / net.A j d)
  obtain ⟨lam, hlam, hlamB⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_not_mem_finset B
  have hlam' : (0 : ℝ) < lam := hlam
  set v : Point 4 := (-1 : ℝ) • unitVec c + (-lam) • unitVec d with hv
  have hlv : ∀ j, lin (net.A j) v = -(net.A j c + lam * net.A j d) := by
    intro j
    rw [hv, lin_add_right, lin_smul_right, lin_smul_right, lin_unitVec, lin_unitVec]
    ring
  have hgv : ∀ j, net.s j = 0 → lin (net.A j) v = 0 → net.A j a = net.A j b := by
    intro j hs h0
    rw [hlv] at h0
    by_cases hd0 : net.A j d = 0
    · have hc0 : net.A j c = 0 := by
        rw [hd0, mul_zero, add_zero] at h0
        linarith
      exact hfree j hs hc0 hd0
    · exfalso
      apply hlamB
      rw [Finset.mem_image]
      refine ⟨j, Finset.mem_univ j, ?_⟩
      field_simp
      linarith
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, lin (net.A j) q ≠ 0 →
      |ε * lin (net.A j) v| < |lin (net.A j) q| := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hq0 : lin (net.A j) q = 0
    · exact Filter.eventually_of_forall fun ε hne => absurd hq0 hne
    · exact (eventually_small (lin (net.A j) v) (abs_pos.2 hq0)).mono fun ε hε _ => hε
  have hva : v a = 0 := by
    simp only [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hac,
      if_neg had]
    ring
  have hvb : v b = 0 := by
    simp only [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hbc,
      if_neg hbd]
    ring
  have hvle : ∀ i, v i ≤ 0 := by
    intro i
    simp only [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply]
    split_ifs <;> linarith
  have hzero : ∀ᶠ ε in 𝓝[>] (0 : ℝ), net.Gp k0 (q + ε • v) = 0 := by
    filter_upwards [hev, self_mem_nhdsWithin] with ε hε hεpos
    have hεpos' : (0 : ℝ) < ε := hεpos
    have hgen : ∀ j, net.s j = 0 →
        lin (net.A j) (q + ε • v) ≠ 0 ∨ net.A j a = net.A j b := by
      intro j hs
      rw [lin_add_right, lin_smul_right]
      by_cases hq0 : lin (net.A j) q = 0
      · by_cases hv0 : lin (net.A j) v = 0
        · exact Or.inr (hgv j hs hv0)
        · left
          rw [hq0, zero_add]
          exact mul_ne_zero hεpos'.ne' hv0
      · left
        have hlt := hε j hq0
        intro hsum
        have e : ε * lin (net.A j) v = -lin (net.A j) q := by linarith
        rw [e, abs_neg] at hlt
        exact lt_irrefl _ hlt
    have hqa : (q + ε • v) a = (q + ε • v) b := by
      show q a + ε * v a = q b + ε * v b
      rw [hva, hvb, hq]
    have hmx : ∀ i, (q + ε • v) i ≤ (q + ε • v) a := by
      intro i
      have h1 := hmax i
      have h2 := hvle i
      show q i + ε * v i ≤ q a + ε * v a
      rw [hva]
      nlinarith
    exact (crease_point net h k0 hk0 a b hab (q + ε • v) hqa hmx hgen).2.2.1
  have hcont : Tendsto (fun ε : ℝ => net.Gp k0 (q + ε • v)) (𝓝[>] 0)
      (𝓝 (net.Gp k0 q)) := by
    have hc : Continuous (fun ε : ℝ => net.Gp k0 (q + ε • v)) :=
      (continuous_Gp' net k0).comp (continuous_const.add (continuous_id.smul continuous_const))
    have ht := hc.tendsto 0
    simp only [zero_smul, add_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun ε : ℝ => net.Gp k0 (q + ε • v)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero.mono fun ε hε => hε.symm)
  exact tendsto_nhds_unique hcont h0

end MaxCaterpillar.Fiber.WipTwoGate73.R1R
