import research.sN.wip_counts.twogate73.TRoles
import research.sN.wip_counts.relay73.Unlocked
import research.sN.wip_counts.relay73.Lock
import research.sN.wip_counts.twogate73.Wall

/-! # twogate73 / TFacet: the facet unlocked clause for `TRoles` (step `b2g_tfacet` of lane B)

Port of lane A's F3 clause `roles73_unlocked` (relay73/Roles.lean) to the two-gate role package
`TRoles` (TRoles.lean), and its use at generic points of cross walls.

* `t_lock`: the body of `roles73_lock` for `TRoles`. Only `n ≠ m ≠ c`, `d_n > 0 < d_c`,
  `τ_c = 0` and the comparator `d_c Gp_c = A - B` enter (through `facet_lock`); `OneGateAt` and
  the `pick` form of the `+∞` identity are not used.
* `t_unlocked`: the body of `roles73_unlocked` for `TRoles`: a point `y₀` of the open facet of a
  class `u` on the comparator wall `A(y₀) = B(y₀)` with `Gp_m(y₀) ≠ 0`, or with `Gp_m ≡ 0` on the
  line `y₀ + ε·wallDir u p q` near `ε = 0`, forces `Ω_c(u) = 0`.
* `t_facet_kill`: at a point `y₀` of the open facet of `u` on a cross wall
  `x_a' = x_b' > x_c', x_d'` (`CrossTuple p q r s c' d' a' b'`) that avoids the hyperplanes of the
  nonzero zero-sum rows, `Ω_c(u) = 0`. Proof: `wall_locked'` at `y₀` gives a local form
  `Gp_c = k (x_a' - x_b')` near `y₀`; the comparator, which near `y₀` reads `x_a' - x_b'`, gives
  `d_c k = 1` (`kappa_at_wall` with `κ = 1`, `γ = 0`), so `d_c |k| = 1`. In the first branch of
  `wall_locked'`, `Gp_m(y₀) ≠ 0`; in the second, `d_c |k| + d_m |k'| = 1` forces `k' = 0`, so
  `Gp_m ≡ 0` near `y₀` and in particular on the line through `y₀`. The wall condition
  `A(y₀) = B(y₀) = y₀ a'` holds since `y₀ c' < y₀ a'` and `y₀ d' < y₀ a' = y₀ b'`. Then
  `t_unlocked` applies.

Tests in `TFacetTest.lean` (two-gate witness `tg`, class `fhat 6 = -e₂`, wall point
`(1, 0, 0, 1)` on the free cross wall `x₀ = x₃`); receipt `Check_b2g.lean`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber

/-- **The lock below a facet for `TRoles`** (body of `roles73_lock`). If `Ω_c(u) ≠ 0`, then at
every facet point `y` of `u` with `t₀ = (A - B)(y) / (d_c Ω_c(u)) < 0` and every other class
below `t₀` at `y`: `τ_m - Ω_m(u) ≠ 0` and `Gp_m(y) + t₀ (τ_m - Ω_m(u)) = 0`. -/
theorem t_lock {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) :
    ∀ u y : Point 4, WipRelay73.OnFacet net.val.toZ u y → WipRelay73.Omega net.val.toZ c u ≠ 0 →
      (max (y p) (y q) - max (y r) (y s)) / (net.val.w₃ c * WipRelay73.Omega net.val.toZ c u) <
        0 →
      (∀ j, net.val.toZ.s j ≠ 0 → WipNormal73z2.fhat net.val.toZ j ≠ u →
        lin (WipNormal73z2.fhat net.val.toZ j) y <
          (max (y p) (y q) - max (y r) (y s)) /
            (net.val.w₃ c * WipRelay73.Omega net.val.toZ c u)) →
      net.val.toZ.Tp m - WipRelay73.Omega net.val.toZ m u ≠ 0 ∧
        net.val.toZ.Gp m y + (max (y p) (y q) - max (y r) (y s)) /
          (net.val.w₃ c * WipRelay73.Omega net.val.toZ c u) *
          (net.val.toZ.Tp m - WipRelay73.Omega net.val.toZ m u) = 0 := by
  obtain ⟨hnm, hnc, hmc, -, hdn, -, -, -, hTc, hdc, -, -, -, -, -, -, hcomp, -⟩ := hR
  intro u y hf hΩ ht0 hz
  have hz' : ∀ x, net.val.toZ.eval x = Maximum 4 x := net.val.toZ_eval_of_max net.property
  have e : (max (y p) (y q) - max (y r) (y s)) /
      (net.val.w₃ c * WipRelay73.Omega net.val.toZ c u) =
      net.val.toZ.Gp c y / WipRelay73.Omega net.val.toZ c u := by
    rw [← hcomp y, mul_div_mul_left _ _ hdc.ne']
  rw [e] at ht0 hz ⊢
  exact WipRelay73.facet_lock net.val.toZ hz' hnm hnc hmc hdn.le hdc hTc hf hΩ ht0 hz

/-- **Unlocked wall points for `TRoles`** (body of `roles73_unlocked`). -/
theorem t_unlocked {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4} (hR : TRoles net n m c p q r s) : ∀ u y0 : Point 4, ∑ i, u i = -1 → WipRelay73.OnFacet net.val.toZ u y0 → max (y0 p) (y0 q) = max (y0 r) (y0 s) → (net.val.toZ.Gp m y0 ≠ 0 ∨ ∀ᶠ ε in 𝓝 (0 : ℝ), net.val.toZ.Gp m (y0 + ε • WipRelay73.wallDir u p q) = 0) → WipRelay73.Omega net.val.toZ c u = 0 := by
  have hlock := t_lock hR
  obtain ⟨-, -, -, -, -, -, -, -, -, hdc, hpq, hpr, hps, hqr, hqs, -, -, -⟩ := hR
  intro u y0 hu hf hwall hm
  by_contra hΩ
  set nt := net.val.toZ
  set Ω := WipRelay73.Omega nt c u
  set dc := net.val.w₃ c
  have hdc' : dc ≠ 0 := hdc.ne'
  set v := WipRelay73.wallDir u p q with hv
  have hA : ∀ η : ℝ, max ((y0 + ((-Ω) * η) • v) p) ((y0 + ((-Ω) * η) • v) q) -
      max ((y0 + ((-Ω) * η) • v) r) ((y0 + ((-Ω) * η) • v) s) = -Ω * η := fun η => by
    rw [hv, WipRelay73.wall_shift u hpq hpr hps hqr hqs y0, hwall, sub_self, zero_add]
  have ht : ∀ η : ℝ, (-Ω * η) / (dc * Ω) = -η / dc := fun η => by
    field_simp
    ring
  -- the facet and zone conditions along the family, for small `η > 0`
  have hzone : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j, nt.s j ≠ 0 → WipNormal73z2.fhat nt j ≠ u →
      lin (WipNormal73z2.fhat nt j) (y0 + ((-Ω) * η) • v) < -η / dc := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : nt.s j ≠ 0 ∧ WipNormal73z2.fhat nt j ≠ u
    · have hneg : lin (WipNormal73z2.fhat nt j) y0 < 0 := (hf.2 j hj.1).resolve_left hj.2
      have hpos : 0 < -lin (WipNormal73z2.fhat nt j) y0 := by linarith
      filter_upwards [eventually_small (-Ω * lin (WipNormal73z2.fhat nt j) v + 1 / dc) hpos]
        with η hη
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
    have h0 := ((WipRelay73.continuous_Gp nt m).comp hline).tendsto 0
    simp only [Function.comp, mul_zero, zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  -- the lock along the family
  have hlocked : ∀ᶠ η in 𝓝[>] (0 : ℝ), nt.Tp m - WipRelay73.Omega nt m u ≠ 0 ∧
      nt.Gp m (y0 + ((-Ω) * η) • v) = η * (nt.Tp m - WipRelay73.Omega nt m u) / dc := by
    filter_upwards [hzone, self_mem_nhdsWithin] with η hz hη
    have hη' : (0 : ℝ) < η := hη
    have hneg : -η / dc < 0 := div_neg_of_neg_of_pos (by linarith) hdc
    have hfac : WipRelay73.OnFacet nt u (y0 + ((-Ω) * η) • v) := by
      refine ⟨?_, fun j hj => ?_⟩
      · rw [lin_add_right, lin_smul_right, hf.1, hv, WipRelay73.lin_wallDir hu, mul_zero,
          add_zero]
      · by_cases he : WipNormal73z2.fhat nt j = u
        · exact Or.inl he
        · exact Or.inr (lt_trans (hz j hj he) hneg)
    have hz' : ∀ j, nt.s j ≠ 0 → WipNormal73z2.fhat nt j ≠ u →
        lin (WipNormal73z2.fhat nt j) (y0 + ((-Ω) * η) • v) <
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
    have e : -η / dc * (nt.Tp m - WipRelay73.Omega nt m u) =
        -(η * (nt.Tp m - WipRelay73.Omega nt m u) / dc) := by
      ring
    rw [e] at heq
    linarith
  rcases hm with hm0 | hvan
  · -- `Gp_m(y₀) ≠ 0`: the two limits differ
    have hlim2 : Tendsto (fun η : ℝ => η * (nt.Tp m - WipRelay73.Omega nt m u) / dc) (𝓝[>] 0)
        (𝓝 0) := by
      have h0 : Continuous (fun η : ℝ => η * (nt.Tp m - WipRelay73.Omega nt m u) / dc) :=
        (continuous_id.mul continuous_const).div_const _
      have h1 := h0.tendsto 0
      simp only [zero_mul, zero_div] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hlim3 : Tendsto (fun η : ℝ => nt.Gp m (y0 + ((-Ω) * η) • v)) (𝓝[>] 0) (𝓝 0) :=
      hlim2.congr' (hlocked.mono fun η h => h.2.symm)
    exact hm0 (tendsto_nhds_unique hlim hlim3)
  · -- `Gp_m` vanishes on the line near `y₀`
    have hmap : Tendsto (fun η : ℝ => (-Ω) * η) (𝓝[>] 0) (𝓝 0) := by
      have h1 := (continuous_const.mul continuous_id :
        Continuous (fun η : ℝ => (-Ω) * η)).tendsto 0
      simp only [mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hvan' : ∀ᶠ η in 𝓝[>] (0 : ℝ), nt.Gp m (y0 + ((-Ω) * η) • v) = 0 :=
      hmap.eventually hvan
    obtain ⟨η, ⟨hη1, hη2⟩, hη3⟩ := ((hlocked.and hvan').and self_mem_nhdsWithin).exists
    have hη' : (0 : ℝ) < η := hη3
    rw [hη2] at hη1
    have h0 : η * (nt.Tp m - WipRelay73.Omega nt m u) = 0 := by
      have := hη1.2
      rw [eq_comm, div_eq_zero_iff] at this
      exact this.resolve_right hdc'
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hη'.ne'
    · exact hη1.1 h

/-- **Generic cross-wall points of a facet kill its class.** -/
theorem t_facet_kill {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4} (hR : TRoles net n m c p q r s) {u y0 : Point 4} (hu : ∑ i, u i = -1) (hf : WipRelay73.OnFacet net.val.toZ u y0) {c' d' a' b' : Fin 4} (hct : CrossTuple p q r s c' d' a' b') (hy : y0 a' = y0 b') (hyc : y0 c' < y0 a') (hyd : y0 d' < y0 a') (hgen : ∀ j, net.val.toZ.s j = 0 → net.val.toZ.A j ≠ 0 → lin (net.val.toZ.A j) y0 ≠ 0) : WipRelay73.Omega net.val.toZ c u = 0 := by
  have hU := t_unlocked hR
  obtain ⟨hnm, hnc, hmc, hTn, -, -, hdm, hTm, hTc, hdc, hpq, hpr, hps, hqr, hqs, hrs, hcomp, -⟩ :=
    hR
  have hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s :=
    WipNormal73z2.R1S73.cover4 p q r s hpq hpr hps hqr hqs hrs
  obtain ⟨hab, hac, had, hbc, hbd, hcd, -⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
  have hex : ∀ x, net.val.toZ.eval x = Maximum 4 x := net.val.toZ_eval_of_max net.property
  have hdd : net.val.toZ.d c = net.val.w₃ c := rfl
  have hdd' : net.val.toZ.d m = net.val.w₃ m := rfl
  obtain ⟨-, k, hk, hbr⟩ := wall_locked' net.val.toZ hex hnm hnc hmc hTn hTm hTc hdm hdc
    a' b' c' d' hab hac had hbc hbd hcd y0 hy hyc hyd hgen
  -- the slope of `Gp_c` at the wall: `d_c k = 1`
  have hK : ∀ᶠ x in 𝓝 y0, net.val.w₃ c * net.val.toZ.Gp c x =
      (net.val.w₃ c * k) * (x a' - x b') :=
    hk.mono fun x hx => by rw [hx]; ring
  have hΦ : ∀ x : Point 4, net.val.w₃ c * net.val.toZ.Gp c x = Expn p q r s 1 (fun _ => 0) x := by
    intro x
    rw [hcomp x]
    simp only [Expn]
    ring
  have hk1 : net.val.w₃ c * k = 1 :=
    kappa_at_wall hct hab hac had (Φ := fun x => net.val.w₃ c * net.val.toZ.Gp c x)
      (γ := fun _ => 0) rfl rfl hΦ hy hyc hyd hK
  have hka : net.val.w₃ c * |k| = 1 := by
    have h1 : |net.val.w₃ c * k| = 1 := by rw [hk1, abs_one]
    rwa [abs_mul, abs_of_pos hdc] at h1
  -- the gate `m` at the wall point
  have hm : net.val.toZ.Gp m y0 ≠ 0 ∨
      ∀ᶠ ε in 𝓝 (0 : ℝ), net.val.toZ.Gp m (y0 + ε • WipRelay73.wallDir u p q) = 0 := by
    rcases hbr with ⟨hm0, -⟩ | ⟨k', hk', hsum⟩
    · exact Or.inl hm0
    · right
      rw [hdd, hdd', hka] at hsum
      have hm0 : net.val.w₃ m * |k'| = 0 := by linarith
      have hk0 : |k'| = 0 := (mul_eq_zero.1 hm0).resolve_left hdm.ne
      have hk'0 : k' = 0 := abs_eq_zero.1 hk0
      have hc : Continuous (fun ε : ℝ => y0 + ε • WipRelay73.wallDir u p q) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hcont : Tendsto (fun ε : ℝ => y0 + ε • WipRelay73.wallDir u p q) (𝓝 0) (𝓝 y0) := by
        have h0 := hc.tendsto 0
        simp only [zero_smul, add_zero] at h0
        exact h0
      exact (hcont.eventually hk').mono fun ε hε => by rw [hε, hk'0, zero_mul]
  -- the wall condition `A(y₀) = B(y₀)`
  have hwall : max (y0 p) (y0 q) = max (y0 r) (y0 s) := by
    obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hct <;>
      simp only [max_def] <;> split_ifs <;> linarith
  exact hU u y0 hu hf hwall hm

end MaxCaterpillar.Fiber.WipTwoGate73

#print axioms MaxCaterpillar.Fiber.WipTwoGate73.t_lock
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.t_unlocked
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.t_facet_kill
