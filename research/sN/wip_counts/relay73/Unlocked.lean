import research.sN.wip_counts.relay73.Lock

/-! # relay73 / Unlocked: `Ω_c(u) = 0` at an unlocked wall point (sub-step `a3c` of F3)

Let `u` be a class (coordinate sum `-1`) and `y₀` a point of its open facet on the comparator
wall `A(y₀) = B(y₀)` (`A = max(x_p,x_q)`, `B = max(x_r,x_s)`, from `comparator73`). The
direction `v = e_p + e_q + (u_p + u_q)·1` (`wallDir`) stays in `u·y = 0` and moves `A - B` at
unit speed: `(A - B)(y₀ + ε v) = ε` (`wall_shift`). On the one-parameter family
`y(η) = y₀ - Ω_c(u) η v`, `η → 0+`, every point is a facet point with
`t₀ = (A - B)(y(η)) / (d_c Ω_c(u)) = -η / d_c`, and the zone condition holds for small `η`.

`unlocked73`: if `Ω_c(u) ≠ 0`, `lock73` gives `Gp_m(y(η)) = η (τ_m - Ω_m(u)) / d_c` with
`τ_m ≠ Ω_m(u)`, which is impossible if `Gp_m(y₀) ≠ 0` (the left side tends to `Gp_m(y₀)`, the
right side to `0`) and impossible if `Gp_m` vanishes on the line `y₀ + ε v` near `ε = 0`.
Hence `Ω_c(u) = 0` at every class with such a wall point in its open facet.

Test (`ex4_unlocked_hyp`): for `ex4`, `u = fhat 4 = -e₃` and `y₀ = (1,1,1,0)`, the
hypotheses hold for whatever matching `comparator73` returns (`Gp_m ≡ 0`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipRelay73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2 MaxCaterpillar.Fiber.WipNormal73z2.R1S73

variable {h₁ : ℕ}

/-- The test direction along the facet: `e_p + e_q + (u_p + u_q)·1`. -/
noncomputable def wallDir (u : Point 4) (p q : Fin 4) : Point 4 :=
  unitVec p + unitVec q + diag (u p + u q)

lemma lin_wallDir {u : Point 4} (hu : ∑ i, u i = -1) (p q : Fin 4) :
    lin u (wallDir u p q) = 0 := by
  unfold wallDir
  rw [lin_add_right, lin_add_right, lin_unitVec, lin_unitVec, lin_diag, hu]
  ring

lemma wallDir_apply (u : Point 4) (p q i : Fin 4) :
    wallDir u p q i = (if i = p then 1 else 0) + (if i = q then 1 else 0) + (u p + u q) := rfl

/-- `A - B` moves at unit speed along `wallDir`. -/
lemma wall_shift (u : Point 4) {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (y : Point 4) (ε : ℝ) :
    max ((y + ε • wallDir u p q) p) ((y + ε • wallDir u p q) q) -
        max ((y + ε • wallDir u p q) r) ((y + ε • wallDir u p q) s) =
      max (y p) (y q) - max (y r) (y s) + ε := by
  have hp' : (y + ε • wallDir u p q) p = y p + ε * (1 + (u p + u q)) := by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, wallDir_apply, if_pos rfl, if_neg hpq]
    ring
  have hq' : (y + ε • wallDir u p q) q = y q + ε * (1 + (u p + u q)) := by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, wallDir_apply, if_neg hpq.symm, if_pos rfl]
    ring
  have hr' : (y + ε • wallDir u p q) r = y r + ε * (u p + u q) := by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, wallDir_apply, if_neg hpr.symm,
      if_neg hqr.symm]
    ring
  have hs' : (y + ε • wallDir u p q) s = y s + ε * (u p + u q) := by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, wallDir_apply, if_neg hps.symm,
      if_neg hqs.symm]
    ring
  rw [hp', hq', hr', hs', max_add_add_right, max_add_add_right]
  ring

lemma continuous_Gp (nt : ZNet 4 h₁ 3) (k : Fin 3) : Continuous (nt.Gp k) := by
  have e : nt.Gp k = fun x => lin (linPart nt k) x + WipZ5.hs nt.A (zeroW nt k) x :=
    funext (Gp_split nt k)
  rw [e]
  exact (WipZ5.continuous_lin4 _).add (WipZ5.continuous_hs _ _)

/-- **F3, unlocked wall points (`a3c`).** For an exact `(7,3)` network with `OneGateEnd`, with
the roles and the comparator of `comparator73`: if a class `u` has a point `y₀` of its open
facet on the wall `A(y₀) = B(y₀)` at which `Gp_m(y₀) ≠ 0`, or such that `Gp_m` vanishes on the
line `y₀ + ε·wallDir` near `ε = 0`, then `Ω_c(u) = 0`. -/
theorem unlocked73 (net : ExactFiber 4 7 3) (h1 : OneGateEnd net) :
    ∃ n m c : Fin 3, n ≠ m ∧ n ≠ c ∧ m ≠ c ∧
      0 < net.val.toZ.Tp n ∧ 0 < net.val.w₃ n ∧
      0 < net.val.toZ.negIn.Tp m ∧ net.val.w₃ m < 0 ∧
      net.val.toZ.Tp c = 0 ∧ 0 < net.val.w₃ c ∧ OneGateAt net.val.toZ m ∧
      ∃ p q r s : Fin 4, p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
        (∀ x, net.val.w₃ c * net.val.toZ.Gp c x = max (x p) (x q) - max (x r) (x s)) ∧
        (∀ x, net.val.w₃ n * net.val.toZ.Gp n x + net.val.w₃ m *
          pick (net.val.toZ.Tp m) (net.val.toZ.Gp m x) (relu (net.val.toZ.Gp m x)) =
          max (x r) (x s)) ∧
        ∀ u y0 : Point 4, ∑ i, u i = -1 → OnFacet net.val.toZ u y0 →
          max (y0 p) (y0 q) = max (y0 r) (y0 s) →
          (net.val.toZ.Gp m y0 ≠ 0 ∨
            ∀ᶠ ε in 𝓝 (0 : ℝ), net.val.toZ.Gp m (y0 + ε • wallDir u p q) = 0) →
          Omega net.val.toZ c u = 0 := by
  obtain ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, hog, p, q, r, s, hpq, hpr, hps,
    hqr, hqs, hrs, hcomp, hB, hlock⟩ := lock73 net h1
  refine ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, hog, p, q, r, s, hpq, hpr, hps,
    hqr, hqs, hrs, hcomp, hB, fun u y0 hu hf hwall hm => ?_⟩
  by_contra hΩ
  set nt := net.val.toZ
  set Ω := Omega nt c u
  set dc := net.val.w₃ c
  have hdc' : dc ≠ 0 := hdc.ne'
  set v := wallDir u p q with hv
  have hA : ∀ η : ℝ, max ((y0 + ((-Ω) * η) • v) p) ((y0 + ((-Ω) * η) • v) q) -
      max ((y0 + ((-Ω) * η) • v) r) ((y0 + ((-Ω) * η) • v) s) = -Ω * η := fun η => by
    rw [hv, wall_shift u hpq hpr hps hqr hqs y0, hwall, sub_self, zero_add]
  have ht : ∀ η : ℝ, (-Ω * η) / (dc * Ω) = -η / dc := fun η => by
    field_simp
    ring
  -- the facet and zone conditions along the family, for small `η > 0`
  have hzone : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j, nt.s j ≠ 0 → fhat nt j ≠ u →
      lin (fhat nt j) (y0 + ((-Ω) * η) • v) < -η / dc := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : nt.s j ≠ 0 ∧ fhat nt j ≠ u
    · have hneg : lin (fhat nt j) y0 < 0 := (hf.2 j hj.1).resolve_left hj.2
      have hpos : 0 < -lin (fhat nt j) y0 := by linarith
      filter_upwards [eventually_small (-Ω * lin (fhat nt j) v + 1 / dc) hpos] with η hη
      intro _ _
      rw [lin_add_right, lin_smul_right]
      have h2 := (abs_lt.1 hη).2
      have e : -η / dc = -(η * (1 / dc)) := by ring
      rw [e]
      nlinarith
    · exact Filter.eventually_of_forall fun η h1 h2 => absurd ⟨h1, h2⟩ hj
  have hline : Continuous (fun η : ℝ => y0 + ((-Ω) * η) • v) :=
    continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
  have hlim : Tendsto (fun η : ℝ => nt.Gp m (y0 + ((-Ω) * η) • v)) (𝓝[>] 0)
      (𝓝 (nt.Gp m y0)) := by
    have h0 := ((continuous_Gp nt m).comp hline).tendsto 0
    simp only [Function.comp, mul_zero, zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  -- the lock along the family
  have hlocked : ∀ᶠ η in 𝓝[>] (0 : ℝ), nt.Tp m - Omega nt m u ≠ 0 ∧
      nt.Gp m (y0 + ((-Ω) * η) • v) = η * (nt.Tp m - Omega nt m u) / dc := by
    filter_upwards [hzone, self_mem_nhdsWithin] with η hz hη
    have hη' : (0 : ℝ) < η := hη
    have hneg : -η / dc < 0 := div_neg_of_neg_of_pos (by linarith) hdc
    have hfac : OnFacet nt u (y0 + ((-Ω) * η) • v) := by
      refine ⟨?_, fun j hj => ?_⟩
      · rw [lin_add_right, lin_smul_right, hf.1, hv, lin_wallDir hu, mul_zero, add_zero]
      · by_cases he : fhat nt j = u
        · exact Or.inl he
        · exact Or.inr (lt_trans (hz j hj he) hneg)
    have hz' : ∀ j, nt.s j ≠ 0 → fhat nt j ≠ u →
        lin (fhat nt j) (y0 + ((-Ω) * η) • v) <
          (max ((y0 + ((-Ω) * η) • v) p) ((y0 + ((-Ω) * η) • v) q) -
            max ((y0 + ((-Ω) * η) • v) r) ((y0 + ((-Ω) * η) • v) s)) / (dc * Ω) := by
      rw [hA, ht]
      exact hz
    have ht0 : (max ((y0 + ((-Ω) * η) • v) p) ((y0 + ((-Ω) * η) • v) q) -
        max ((y0 + ((-Ω) * η) • v) r) ((y0 + ((-Ω) * η) • v) s)) / (dc * Ω) < 0 := by
      rw [hA, ht]
      exact hneg
    obtain ⟨hb, heq⟩ := hlock u (y0 + ((-Ω) * η) • v) hfac hΩ ht0 hz'
    rw [hA, ht] at heq
    refine ⟨hb, ?_⟩
    have e : -η / dc * (nt.Tp m - Omega nt m u) = -(η * (nt.Tp m - Omega nt m u) / dc) := by
      ring
    rw [e] at heq
    linarith
  rcases hm with hm0 | hvan
  · -- `Gp_m(y₀) ≠ 0`: the two limits differ
    have hlim2 : Tendsto (fun η : ℝ => η * (nt.Tp m - Omega nt m u) / dc) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Continuous (fun η : ℝ => η * (nt.Tp m - Omega nt m u) / dc) :=
        (continuous_id.mul continuous_const).div_const _
      have h1 := h0.tendsto 0
      simp only [zero_mul, zero_div] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hlim3 : Tendsto (fun η : ℝ => nt.Gp m (y0 + ((-Ω) * η) • v)) (𝓝[>] 0) (𝓝 0) :=
      hlim2.congr' (hlocked.mono fun η h => h.2.symm)
    exact hm0 (tendsto_nhds_unique hlim hlim3)
  · -- `Gp_m` vanishes on the line near `y₀`
    have hmap : Tendsto (fun η : ℝ => (-Ω) * η) (𝓝[>] 0) (𝓝 0) := by
      have h1 := (continuous_const.mul continuous_id : Continuous (fun η : ℝ => (-Ω) * η)).tendsto 0
      simp only [mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hvan' : ∀ᶠ η in 𝓝[>] (0 : ℝ), nt.Gp m (y0 + ((-Ω) * η) • v) = 0 := hmap.eventually hvan
    obtain ⟨η, ⟨hη1, hη2⟩, hη3⟩ := ((hlocked.and hvan').and self_mem_nhdsWithin).exists
    have hη' : (0 : ℝ) < η := hη3
    rw [hη2] at hη1
    have h0 : η * (nt.Tp m - Omega nt m u) = 0 := by
      have := hη1.2
      rw [eq_comm, div_eq_zero_iff] at this
      exact this.resolve_right hdc'
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hη'.ne'
    · exact hη1.1 h

/-! ## Test: `ex4` satisfies the hypotheses of `unlocked73` -/

lemma ex4_y0_pair (i j : Fin 4) (hij : i ≠ j) :
    max ((![1, 1, 1, 0] : Point 4) i) ((![1, 1, 1, 0] : Point 4) j) = 1 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num

/-- **Test.** For `ex4`, whatever roles and matching `unlocked73` returns, the class
`u = fhat 4 = -e₃` and the facet point `y₀ = (1,1,1,0)` satisfy its hypotheses (`Gp_m ≡ 0`). -/
theorem ex4_unlocked_hyp :
    ∃ n m c : Fin 3, ∃ p q r s : Fin 4,
      (∀ u y0 : Point 4, ∑ i, u i = -1 → OnFacet ex4.toZ u y0 →
          max (y0 p) (y0 q) = max (y0 r) (y0 s) →
          (ex4.toZ.Gp m y0 ≠ 0 ∨
            ∀ᶠ ε in 𝓝 (0 : ℝ), ex4.toZ.Gp m (y0 + ε • wallDir u p q) = 0) →
          Omega ex4.toZ c u = 0) ∧
      ∑ i, fhat ex4.toZ 4 i = -1 ∧ OnFacet ex4.toZ (fhat ex4.toZ 4) ![1, 1, 1, 0] ∧
      max ((![1, 1, 1, 0] : Point 4) p) ((![1, 1, 1, 0] : Point 4) q) =
        max ((![1, 1, 1, 0] : Point 4) r) ((![1, 1, 1, 0] : Point 4) s) ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ), ex4.toZ.Gp m (![1, 1, 1, 0] + ε • wallDir (fhat ex4.toZ 4) p q) = 0 := by
  obtain ⟨n, m, c, -, -, -, -, -, -, hdm, -, -, -, p, q, r, s, hpq, -, -, -, -, hrs, -, -,
    hU⟩ := unlocked73 ex4Fiber ex4_oneGateEnd
  have hm1 : m = 1 := by
    fin_cases m
    · exact absurd hdm (by show ¬ (1 : ℝ) < 0; norm_num)
    · rfl
    · exact absurd hdm (by show ¬ (1 : ℝ) < 0; norm_num)
  have hG := (dead_plus ex4.toZ 1 ex4_dead).2
  refine ⟨n, m, c, p, q, r, s, hU, sum_fhat _ 4 (by rw [ex4_s.1]; norm_num), ?_, ?_, ?_⟩
  · rw [ex4_facets.2.1]
    exact ⟨rfl, by norm_num⟩
  · rw [ex4_y0_pair p q hpq, ex4_y0_pair r s hrs]
  · subst hm1
    exact Filter.eventually_of_forall fun ε => hG _

end MaxCaterpillar.Fiber.WipRelay73

#print axioms MaxCaterpillar.Fiber.WipRelay73.wall_shift
#print axioms MaxCaterpillar.Fiber.WipRelay73.unlocked73
#print axioms MaxCaterpillar.Fiber.WipRelay73.ex4_unlocked_hyp
