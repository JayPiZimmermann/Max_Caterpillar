import research.sN.wip_counts.relay73.OneSided

/-! # relay73 / Roles: the role package and the parametric F3 clauses (step `a4a`)

`comparator73`, `lock73`, `unlocked73`, `vertex73_full` and `onesided73_full` each return their
own existential witnesses `n m c p q r s`. This file packages the properties of these witnesses
into a named predicate `Roles73 net n m c p q r s` and proves the F3 clauses for **every** tuple
satisfying it, so later steps can choose the matching freely (e.g. swap `p ↔ q` or `r ↔ s` with
`roles73_swap`).

* `Roles73`: the roles `n, m, c` (`τ_n > 0 < d_n`, `β_m > 0 > d_m`, `τ_c = 0 < d_c`,
  `OneGateAt m`), a matching `p q r s` of `Fin 4`, the comparator `d_c Gp_c = A - B`
  (`A = max(x_p,x_q)`, `B = max(x_r,x_s)`) and `d_n Gp_n + d_m pick(τ_m, Gp_m, σ(Gp_m)) = B`.
* `CorrZero73 net c`: `Ω_c` vanishes on every class of a nonzero-sum row.
* `roles73_exists`: `OneGateEnd` gives a role tuple (`comparator73`).
* `roles73_swap`: the matching can be reordered inside each pair.
* `roles73_lock`: the body of `lock73` for a given role tuple.
* `roles73_clauses`: for a given role tuple, the clause of `unlocked73` (an unlocked wall point
  of the open facet of `u` forces `Ω_c(u) = 0`), the vertex zero clause of `onesided73_full`
  (a vertex point `y* = -eᵢ + (-uᵢ)·1` of the open facet with `Ω_c(u) ≠ 0` has
  `Gp_m(y*) = Gp_n(y*) = 0` and `uᵢ = 0`) and the one-sided lock clause (a vertex point with
  `uᵢ ≠ 0` forces `Ω_c(u) = 0`).

Nothing here is new mathematics: the proofs are those of `Lock.lean`, `Unlocked.lean` and
`OneSided.lean`, with `lock73` replaced by `roles73_lock`.

Test (`ex4_roles_clauses`): for `ex4`, the witnesses of `roles73_exists` and the class
`u = fhat 4 = -e₃` at `i = 3` (hypotheses `ex4_onesided_hyp`), the one-sided clause gives
`Ω_c(u) = 0`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipRelay73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2 MaxCaterpillar.Fiber.WipNormal73z2.R1S73

/-- **The role package.** Roles `n, m, c` of the three second-layer neurons, a matching
`p q r s` of the inputs, and the two comparator identities of `comparator73`. -/
def Roles73 (net : ExactFiber 4 7 3) (n m c : Fin 3) (p q r s : Fin 4) : Prop :=
  n ≠ m ∧ n ≠ c ∧ m ≠ c ∧ 0 < net.val.toZ.Tp n ∧ 0 < net.val.w₃ n ∧
  0 < net.val.toZ.negIn.Tp m ∧ net.val.w₃ m < 0 ∧ net.val.toZ.Tp c = 0 ∧ 0 < net.val.w₃ c ∧
  OneGateAt net.val.toZ m ∧ p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
  (∀ x, net.val.w₃ c * net.val.toZ.Gp c x = max (x p) (x q) - max (x r) (x s)) ∧
  (∀ x, net.val.w₃ n * net.val.toZ.Gp n x + net.val.w₃ m *
    pick (net.val.toZ.Tp m) (net.val.toZ.Gp m x) (relu (net.val.toZ.Gp m x)) = max (x r) (x s))

/-- `Ω_c` vanishes on the class of every nonzero-sum row. -/
def CorrZero73 (net : ExactFiber 4 7 3) (c : Fin 3) : Prop :=
  ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) = 0

/-- **Existence of a role tuple** (`comparator73`). -/
theorem roles73_exists (net : ExactFiber 4 7 3) (h1 : OneGateEnd net) :
    ∃ (n m c : Fin 3) (p q r s : Fin 4), Roles73 net n m c p q r s := by
  obtain ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, hog, p, q, r, s, hpq, hpr, hps,
    hqr, hqs, hrs, hcomp, hB⟩ := comparator73 net h1
  exact ⟨n, m, c, p, q, r, s, hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, hog, hpq, hpr, hps,
    hqr, hqs, hrs, hcomp, hB⟩

/-- **The matching can be reordered inside each pair.** -/
theorem roles73_swap {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) :
    Roles73 net n m c q p r s ∧ Roles73 net n m c p q s r := by
  obtain ⟨hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, hog, hpq, hpr, hps, hqr, hqs, hrs, hcomp,
    hB⟩ := hR
  refine ⟨⟨hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, hog, hpq.symm, hqr, hqs, hpr, hps, hrs,
    fun x => by rw [hcomp x, max_comm (x p)], hB⟩,
    ⟨hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, hog, hpq, hps, hpr, hqs, hqr, hrs.symm,
    fun x => by rw [hcomp x, max_comm (x r)], fun x => by rw [hB x, max_comm (x r)]⟩⟩

/-- **The lock below a facet for a given role tuple** (body of `lock73`). If `Ω_c(u) ≠ 0`, then
at every facet point `y` of `u` with `t₀ = (A - B)(y) / (d_c Ω_c(u)) < 0` and every other class
below `t₀` at `y`: `τ_m - Ω_m(u) ≠ 0` and `Gp_m(y) + t₀ (τ_m - Ω_m(u)) = 0`. -/
theorem roles73_lock {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) :
    ∀ u y : Point 4, OnFacet net.val.toZ u y → Omega net.val.toZ c u ≠ 0 →
      (max (y p) (y q) - max (y r) (y s)) / (net.val.w₃ c * Omega net.val.toZ c u) < 0 →
      (∀ j, net.val.toZ.s j ≠ 0 → fhat net.val.toZ j ≠ u → lin (fhat net.val.toZ j) y <
        (max (y p) (y q) - max (y r) (y s)) / (net.val.w₃ c * Omega net.val.toZ c u)) →
      net.val.toZ.Tp m - Omega net.val.toZ m u ≠ 0 ∧
        net.val.toZ.Gp m y + (max (y p) (y q) - max (y r) (y s)) /
          (net.val.w₃ c * Omega net.val.toZ c u) *
          (net.val.toZ.Tp m - Omega net.val.toZ m u) = 0 := by
  obtain ⟨hnm, hnc, hmc, -, hdn, -, -, hTc, hdc, -, -, -, -, -, -, -, hcomp, -⟩ := hR
  intro u y hf hΩ ht0 hz
  have hz' : ∀ x, net.val.toZ.eval x = Maximum 4 x := net.val.toZ_eval_of_max net.property
  have e : (max (y p) (y q) - max (y r) (y s)) / (net.val.w₃ c * Omega net.val.toZ c u) =
      net.val.toZ.Gp c y / Omega net.val.toZ c u := by
    rw [← hcomp y, mul_div_mul_left _ _ hdc.ne']
  rw [e] at ht0 hz ⊢
  exact facet_lock net.val.toZ hz' hnm hnc hmc hdn.le hdc hTc hf hΩ ht0 hz

/-- **Unlocked wall points for a given role tuple** (body of `unlocked73`). -/
theorem roles73_unlocked {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) :
    ∀ u y0 : Point 4, ∑ i, u i = -1 → OnFacet net.val.toZ u y0 →
      max (y0 p) (y0 q) = max (y0 r) (y0 s) →
      (net.val.toZ.Gp m y0 ≠ 0 ∨
        ∀ᶠ ε in 𝓝 (0 : ℝ), net.val.toZ.Gp m (y0 + ε • wallDir u p q) = 0) →
      Omega net.val.toZ c u = 0 := by
  have hlock := roles73_lock hR
  obtain ⟨-, -, -, -, -, -, -, -, hdc, -, hpq, hpr, hps, hqr, hqs, -, -, -⟩ := hR
  intro u y0 hu hf hwall hm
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
      have h1 := (continuous_const.mul continuous_id :
        Continuous (fun η : ℝ => (-Ω) * η)).tendsto 0
      simp only [mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hvan' : ∀ᶠ η in 𝓝[>] (0 : ℝ), nt.Gp m (y0 + ((-Ω) * η) • v) = 0 :=
      hmap.eventually hvan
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

/-- **The vertex zero clause for a given role tuple** (from `onesided73_full`). A vertex point
`y* = -eᵢ + (-uᵢ)·1` of the open facet of `u` with `Ω_c(u) ≠ 0` has `Gp_m(y*) = Gp_n(y*) = 0`
and `uᵢ = 0`. -/
theorem roles73_vertexZero {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) :
    ∀ (u : Point 4) (i : Fin 4), ∑ k, u k = -1 →
      OnFacet net.val.toZ u (-unitVec i + diag (-(u i))) → Omega net.val.toZ c u ≠ 0 →
      net.val.toZ.Gp m (-unitVec i + diag (-(u i))) = 0 ∧
        net.val.toZ.Gp n (-unitVec i + diag (-(u i))) = 0 ∧ u i = 0 := by
  obtain ⟨hnm, hnc, hmc, -, hdn, -, hdm, hTc, hdc, hog, hpq, hpr, hps, hqr, hqs, hrs, hcomp,
    hB⟩ := hR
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
  intro u i hu hf hΩ
  obtain ⟨hm0, hn0⟩ := hVZ u i hu hf hΩ
  refine ⟨hm0, hn0, ?_⟩
  have e := hB (-unitVec i + diag (-(u i)))
  rw [hm0, hn0, relu_of_nonneg (le_refl (0 : ℝ)), pick_zero_zero, mul_zero, mul_zero,
    zero_add, max_vtx u i hrs] at e
  linarith

/-- **The parametric F3 clauses (`a4a`).** For every role tuple: the clause of `unlocked73`, the
vertex zero clause, and the one-sided lock clause of `onesided73_full`. -/
theorem roles73_clauses {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) :
    (∀ u y0 : Point 4, ∑ i, u i = -1 → OnFacet net.val.toZ u y0 →
      max (y0 p) (y0 q) = max (y0 r) (y0 s) →
      (net.val.toZ.Gp m y0 ≠ 0 ∨
        ∀ᶠ ε in 𝓝 (0 : ℝ), net.val.toZ.Gp m (y0 + ε • wallDir u p q) = 0) →
      Omega net.val.toZ c u = 0) ∧
    (∀ (u : Point 4) (i : Fin 4), ∑ k, u k = -1 →
      OnFacet net.val.toZ u (-unitVec i + diag (-(u i))) → Omega net.val.toZ c u ≠ 0 →
      net.val.toZ.Gp m (-unitVec i + diag (-(u i))) = 0 ∧
        net.val.toZ.Gp n (-unitVec i + diag (-(u i))) = 0 ∧ u i = 0) ∧
    (∀ (u : Point 4) (i : Fin 4), ∑ k, u k = -1 →
      OnFacet net.val.toZ u (-unitVec i + diag (-(u i))) → u i ≠ 0 →
      Omega net.val.toZ c u = 0) := by
  refine ⟨roles73_unlocked hR, roles73_vertexZero hR, fun u i hu hf hui => ?_⟩
  by_contra hΩ
  exact hui (roles73_vertexZero hR u i hu hf hΩ).2.2

/-! ## Test: the one-sided clause on `ex4` -/

/-- **Test.** For `ex4`, the witnesses of `roles73_exists` and the class `u = fhat 4 = -e₃` at
`i = 3` (hypotheses `ex4_onesided_hyp`): the one-sided clause of `roles73_clauses` applies and
gives `Ω_c(u) = 0`; the swapped tuples are role tuples too. -/
theorem ex4_roles_clauses :
    ∃ (n m c : Fin 3) (p q r s : Fin 4), Roles73 ex4Fiber n m c p q r s ∧
      Roles73 ex4Fiber n m c q p r s ∧ Roles73 ex4Fiber n m c p q s r ∧
      Omega ex4.toZ c (fhat ex4.toZ 4) = 0 := by
  obtain ⟨n, m, c, p, q, r, s, hR⟩ := roles73_exists ex4Fiber ex4_oneGateEnd
  exact ⟨n, m, c, p, q, r, s, hR, (roles73_swap hR).1, (roles73_swap hR).2,
    (roles73_clauses hR).2.2 (fhat ex4.toZ 4) 3 ex4_onesided_hyp.1 ex4_onesided_hyp.2.1
      ex4_onesided_hyp.2.2⟩

end MaxCaterpillar.Fiber.WipRelay73

#print axioms MaxCaterpillar.Fiber.WipRelay73.roles73_exists
#print axioms MaxCaterpillar.Fiber.WipRelay73.roles73_swap
#print axioms MaxCaterpillar.Fiber.WipRelay73.roles73_lock
#print axioms MaxCaterpillar.Fiber.WipRelay73.roles73_unlocked
#print axioms MaxCaterpillar.Fiber.WipRelay73.roles73_vertexZero
#print axioms MaxCaterpillar.Fiber.WipRelay73.roles73_clauses
#print axioms MaxCaterpillar.Fiber.WipRelay73.ex4_roles_clauses
