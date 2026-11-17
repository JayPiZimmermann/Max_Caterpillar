import research.sN.wip_counts.twogate73.TVisible
import research.sN.wip_counts.relay73.Z3Root

/-! # twogate73 / Z3Port: lane A's `z = 3` chain for `TRoles` (step `b2l_z3_unpaired`, part 1)

Lane A proved `WipRelay73.z3_corr`: every role tuple `Roles73` with `NoProp` at `z = 3` has
`CorrZero73 net c`. Its proof uses `OneGateAt m` only in `coeffs73` (the linear part of the
`n`-identity on the cone `C₀`), and otherwise only `n ≠ m ≠ c`, `d_n > 0`, `β_m > 0`, `τ_c = 0`,
`d_c > 0`, the matching and the comparator, together with `visible73` (whose `TRoles` version
is `t_visible`, step `b2f`). This file ports the chain to `TRoles`:

* the declarations of lane A that take `Roles73` are copied with the suffix `T`, with `Roles73`
  replaced by `TRoles` (same number of components; the components `τ_c = 0`, `d_c > 0` move one
  place, `OneGateAt m` is replaced by `τ_m = 0`), `visible73T` proved by `t_visible`, and
  `roles73_swap` replaced by `troles_swap`;
* `coeffs73T`: the `n`-part `∃ γ, d_n L_n + γ L_m = e_b` is proved without `OneGateAt`: on the
  cone `K = {κ₁(x_p - x_q) ≤ 0, κ₂(x_r - x_s) ≤ 0, κ₃(x_p - x_r) ≤ 0}` the identity reads
  `d_n L_n·x + d_m σ(L_m·x) = x_b`; if `L_m·x` took both signs on `K`, on the segment between a
  positive and a negative point the linear function `d_n L_n·x - x_b` would vanish at the zero of
  `L_m·x` and at the negative end but not at the positive end (`hsgn`). So `σ(L_m·x)` is `L_m·x`
  or `0` on the test points of lane A, and `lin_det` applies as before.

Every other declaration of lane A's chain (no `Roles73` in its statement) is used as it is,
through `open MaxCaterpillar.Fiber.WipRelay73`.

Main result: `z3_corrT` (`TRoles` + `NoProp` + `z = 3` ⇒ `CorrZero73 net c`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipRelay73 MaxCaterpillar.Fiber.WipNormal73z2
  MaxCaterpillar.Fiber.WipNormal73z2.R1S73

/-- **The matching can be reordered inside each pair** (`TRoles` version of `roles73_swap`). -/
theorem troles_swap {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) :
    TRoles net n m c q p r s ∧ TRoles net n m c p q s r := by
  obtain ⟨hnm, hnc, hmc, hTn, hdn, hβm, hdm, hTm, hTc, hdc, hpq, hpr, hps, hqr, hqs, hrs, hcomp,
    hB⟩ := hR
  refine ⟨⟨hnm, hnc, hmc, hTn, hdn, hβm, hdm, hTm, hTc, hdc, hpq.symm, hqr, hqs, hpr, hps, hrs,
    fun x => by rw [hcomp x, max_comm (x p)], hB⟩,
    ⟨hnm, hnc, hmc, hTn, hdn, hβm, hdm, hTm, hTc, hdc, hpq, hps, hpr, hqs, hqr, hrs.symm,
    fun x => by rw [hcomp x, max_comm (x r)], fun x => by rw [hB x, max_comm (x r)]⟩⟩

/-- **Frame rows** (step `a4b`, first part). The comparator neuron `c` of a role tuple has a
zero-sum row `κ (e_p - e_q)` and a zero-sum row `κ' (e_r - e_s)`, both with nonzero weight. -/
theorem frame73T {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) :
    (∃ j, net.val.toZ.s j = 0 ∧ net.val.toZ.W c j ≠ 0 ∧ ∃ κ : ℝ, κ ≠ 0 ∧
      net.val.toZ.A j = κ • (unitVec p - unitVec q)) ∧
    (∃ j, net.val.toZ.s j = 0 ∧ net.val.toZ.W c j ≠ 0 ∧ ∃ κ : ℝ, κ ≠ 0 ∧
      net.val.toZ.A j = κ • (unitVec r - unitVec s)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, hcomp, -⟩ := hR
  refine ⟨frame_core net.val.toZ c (net.val.w₃ c) hpq hpr hps hqr hqs hrs hcomp, ?_⟩
  refine frame_core net.val.toZ c (-net.val.w₃ c) hrs hpr.symm hqr.symm hps.symm hqs.symm hpq
    (fun x => ?_)
  rw [neg_mul, hcomp x]
  ring

/-- The frame rows of `frame73T` as root rows. -/
lemma frame_rootsT {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) :
    ∃ j1 j2, RootRow net.val.toZ p q j1 ∧ RootRow net.val.toZ r s j2 := by
  obtain ⟨⟨j1, hs1, -, κ1, hκ1, hA1⟩, ⟨j2, hs2, -, κ2, hκ2, hA2⟩⟩ := frame73T hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, -, -, -, -, hrs, -, -⟩ := hR
  exact ⟨j1, j2, rootRow_of_frame hpq hs1 hκ1 hA1, rootRow_of_frame hrs hs2 hκ2 hA2⟩

/-- **Roots at `z = 3`**: if the cross pair `(p, r)` is not free, the other three cross pairs
are free. -/
theorem roots_z3T {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) (_hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3) :
    ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s →
      WipNormal73z2.C73.FreePair net.val.toZ p s q r ∧
        WipNormal73z2.C73.FreePair net.val.toZ q r p s ∧
          WipNormal73z2.C73.FreePair net.val.toZ q s p r := by
  intro h0
  obtain ⟨j1, j2, hj1, hj2⟩ := frame_rootsT hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR
  have hz' : (Finset.univ.filter fun j => net.val.toZ.s j = 0).card = 3 := hz
  have U := fun {a b a' b'} {j j'} => cross_unique_z3 (nt := net.val.toZ) (a := a) (b := b)
    (a' := a') (b' := b') (j := j) (j' := j') hpq hpr hps hqr hqs hrs hz' hj1 hj2
  obtain ⟨j, hj⟩ := rootRow_of_not_freePair hpr hpq hps hqr.symm hrs hqs h0
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    obtain ⟨j', hj'⟩ := rootRow_of_not_freePair hps hpq hpr hqs.symm hrs.symm hqr h
    exact hrs (U (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) hj hj').2
  · by_contra h
    obtain ⟨j', hj'⟩ := rootRow_of_not_freePair hqr hpq.symm hqs hpr.symm hrs hps h
    exact hpq (U (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) hj hj').1
  · by_contra h
    obtain ⟨j', hj'⟩ := rootRow_of_not_freePair hqs hpq.symm hqr hps.symm hrs.symm hpr h
    exact hpq (U (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) hj hj').1

open Classical in
/-- **Visibility** (step `a4c`). On a free cross cone, the fiber sums of the `c`-weights vanish:
for every `v` with `v_c' < 0`, the rows whose classes agree with `v` at `c'` and `d'` have total
weight `Σ W_cj |s_j| = 0`. -/
theorem visible73T {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4} (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    {a b c' d' : Fin 4} (_ha : a = p ∨ a = q) (_hb : b = r ∨ b = s) (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d') (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (hfree : WipNormal73z2.C73.FreePair net.val.toZ a b c' d') (v : Point 4) (hv : v c' < 0) :
    ∑ j in Finset.univ.filter (WipNormal73z2.InFib net.val.toZ v c' d'), net.val.toZ.W c j * |net.val.toZ.s j| = 0 :=
  t_visible net.val.toZ (net.val.toZ_eval_of_max net.property) (roles_of_troles hR) hnp hab hac
    had hbc hbd hcd hfree v hv

/-- **Killing a class** (step `a4c`). If the fiber of `fhat j0` at `(c', d')` is the class of `j0`
alone and `fhat j0` is negative at `c'` or at `d'`, then `Ω_c(fhat j0) = 0`. -/
theorem visible_killT {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4} (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    {a b c' d' : Fin 4} (ha : a = p ∨ a = q) (hb : b = r ∨ b = s) (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d') (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (hfree : WipNormal73z2.C73.FreePair net.val.toZ a b c' d') {j0 : Fin 7} (_hs0 : net.val.toZ.s j0 ≠ 0)
    (hv : fhat net.val.toZ j0 c' < 0 ∨ fhat net.val.toZ j0 d' < 0)
    (hsing : ∀ j, net.val.toZ.s j ≠ 0 → fhat net.val.toZ j c' = fhat net.val.toZ j0 c' → fhat net.val.toZ j d' = fhat net.val.toZ j0 d' → fhat net.val.toZ j = fhat net.val.toZ j0) :
    Omega net.val.toZ c (fhat net.val.toZ j0) = 0 := by
  classical
  have key : ∀ c'' d'' : Fin 4, (∀ j, net.val.toZ.s j ≠ 0 →
      fhat net.val.toZ j c'' = fhat net.val.toZ j0 c'' →
      fhat net.val.toZ j d'' = fhat net.val.toZ j0 d'' → fhat net.val.toZ j = fhat net.val.toZ j0) →
      ∑ j in Finset.univ.filter (WipNormal73z2.InFib net.val.toZ (fhat net.val.toZ j0) c'' d''),
        net.val.toZ.W c j * |net.val.toZ.s j| = Omega net.val.toZ c (fhat net.val.toZ j0) := by
    intro c'' d'' hs'
    rw [Finset.sum_filter]
    unfold Omega
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : WipNormal73z2.InFib net.val.toZ (fhat net.val.toZ j0) c'' d'' j
    · rw [if_pos h, if_pos ⟨h.1, hs' j h.1 h.2.1 h.2.2⟩]
    · have h' : ¬ (net.val.toZ.s j ≠ 0 ∧ fhat net.val.toZ j = fhat net.val.toZ j0) :=
        fun ⟨h1, h2⟩ => h ⟨h1, congrFun h2 c'', congrFun h2 d''⟩
      rw [if_neg h, if_neg h', mul_zero]
  rcases hv with hv | hv
  · rw [← key c' d' hsing]
    exact visible73T hR hnp ha hb hab hac had hbc hbd hcd hfree (fhat net.val.toZ j0) hv
  · rw [← key d' c' (fun j hs h1 h2 => hsing j hs h2 h1)]
    exact visible73T hR hnp ha hb hab had hac hbd hbc hcd.symm (freePair_swap34.1 hfree)
      (fhat net.val.toZ j0) hv
/-- **Grid** (step `a5b`). At `z = 3`, if every class has the same coordinate `κ < 0` at the
index `o` of a frame pair `{o, x}` and the cross pairs `(x, y1)`, `(x, y2)` are free, then
`Ω_c` vanishes on every class. -/
theorem grid73T (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3) {o x y1 y2 : Fin 4}
    (hox : (o = p ∧ x = q) ∨ (o = q ∧ x = p) ∨ (o = r ∧ x = s) ∨ (o = s ∧ x = r)) (hy : y1 ≠ y2 ∧ y1 ≠ o ∧ y1 ≠ x ∧ y2 ≠ o ∧ y2 ≠ x)
    {κ : ℝ} (hκ : κ < 0) (hcom : ∀ j, net.val.toZ.s j ≠ 0 → fhat net.val.toZ j o = κ)
    (hf1 : WipNormal73z2.C73.FreePair net.val.toZ x y1 o y2) (hf2 : WipNormal73z2.C73.FreePair net.val.toZ x y2 o y1) : CorrZero73 net c := by
  obtain ⟨hy12, hy1o, hy1x, hy2o, hy2x⟩ := hy
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, hTc, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  have hox' : o ≠ x := ox_ne hpq hrs hox
  -- the fiber sums along `y'` (classes all have `o`-coordinate `κ`)
  have marg : ∀ y y' : Fin 4, y ≠ y' → y ≠ o → y ≠ x → y' ≠ o → y' ≠ x →
      WipNormal73z2.C73.FreePair net.val.toZ x y o y' → ∀ t : ℝ,
      ∑ j, (if net.val.toZ.s j ≠ 0 ∧ fhat net.val.toZ j y' = t then
        net.val.toZ.W c j * |net.val.toZ.s j| else 0) = 0 := by
    intro y y' hyy hyo hyx hy'o hy'x hf t
    obtain ⟨a, b, ha, hb, hab, hao, hay, hbo, hby, hoy, hfab⟩ :=
      ox_pair hpq hpr hps hqr hqs hrs hox hyy hyo hyx hy'o hy'x hf
    obtain ⟨v, hvo, hvy⟩ : ∃ v : Point 4, v o = κ ∧ v y' = t :=
      ⟨fun i => if i = o then κ else t, if_pos rfl, if_neg hy'o⟩
    have hv := visible73T hR hnp ha hb hab hao hay hbo hby hoy hfab v (by rw [hvo]; exact hκ)
    classical
    rw [Finset.sum_filter] at hv
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hv
    have e : InFib net.val.toZ v o y' j ↔
        (net.val.toZ.s j ≠ 0 ∧ fhat net.val.toZ j y' = t) := by
      unfold InFib
      rw [hvo, hvy]
      constructor
      · rintro ⟨h1, -, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨h1, hcom j h1, h3⟩
    by_cases h : net.val.toZ.s j ≠ 0 ∧ fhat net.val.toZ j y' = t
    · rw [if_pos h, if_pos (e.2 h)]
    · rw [if_neg h, if_neg (fun h' => h (e.1 h'))]
  have mY := marg y1 y2 hy12 hy1o hy1x hy2o hy2x hf1
  have mX := marg y2 y1 hy12.symm hy2o hy2x hy1o hy1x hf2
  have htot := total_of_marg mX
  -- the four nonzero-sum rows
  obtain ⟨P1, P2, N1, N2, hP12, hN12, sP1, sP2, sN1, sN2, hcov, qq, hqp, hqn⟩ :=
    z3_crossing net hz
  have d13 : P1 ≠ N1 := fun e => by rw [e] at sP1; linarith
  have d14 : P1 ≠ N2 := fun e => by rw [e] at sP1; linarith
  have d23 : P2 ≠ N1 := fun e => by rw [e] at sP2; linarith
  have d24 : P2 ≠ N2 := fun e => by rw [e] at sP2; linarith
  have hoff : ∀ j, j ≠ P1 → j ≠ P2 → j ≠ N1 → j ≠ N2 → net.val.toZ.s j = 0 := by
    intro j h1 h2 h3 h4
    by_contra hs
    rcases hcov j hs with e | e | e | e
    · exact h1 e
    · exact h2 e
    · exact h3 e
    · exact h4 e
  -- `τ_c = ω_P1 + ω_P2`
  have hT : net.val.toZ.W c P1 * |net.val.toZ.s P1| + net.val.toZ.W c P2 * |net.val.toZ.s P2| =
      0 := by
    have e : net.val.toZ.Tp c =
        net.val.toZ.W c P1 * pick (net.val.toZ.s P1) (net.val.toZ.s P1) 0 +
        net.val.toZ.W c P2 * pick (net.val.toZ.s P2) (net.val.toZ.s P2) 0 +
        net.val.toZ.W c N1 * pick (net.val.toZ.s N1) (net.val.toZ.s N1) 0 +
        net.val.toZ.W c N2 * pick (net.val.toZ.s N2) (net.val.toZ.s N2) 0 :=
      sum_four73 hP12 d13 d14 d23 d24 hN12 (fun j h1 h2 h3 h4 => by
        show net.val.toZ.W c j * pick (net.val.toZ.s j) (net.val.toZ.s j) 0 = 0
        rw [pick_zero (hoff j h1 h2 h3 h4), mul_zero])
    rw [pick_pos sP1, pick_pos sP2, pick_neg sN1, pick_neg sN2, hTc] at e
    rw [abs_of_pos sP1, abs_of_pos sP2]
    linarith
  -- total weight zero
  have hT2 : net.val.toZ.W c P1 * |net.val.toZ.s P1| + net.val.toZ.W c P2 * |net.val.toZ.s P2| +
      net.val.toZ.W c N1 * |net.val.toZ.s N1| + net.val.toZ.W c N2 * |net.val.toZ.s N2| = 0 := by
    have e : (∑ j, (if net.val.toZ.s j ≠ 0 then net.val.toZ.W c j * |net.val.toZ.s j| else 0)) =
        (if net.val.toZ.s P1 ≠ 0 then net.val.toZ.W c P1 * |net.val.toZ.s P1| else 0) +
        (if net.val.toZ.s P2 ≠ 0 then net.val.toZ.W c P2 * |net.val.toZ.s P2| else 0) +
        (if net.val.toZ.s N1 ≠ 0 then net.val.toZ.W c N1 * |net.val.toZ.s N1| else 0) +
        (if net.val.toZ.s N2 ≠ 0 then net.val.toZ.W c N2 * |net.val.toZ.s N2| else 0) :=
      sum_four73 hP12 d13 d14 d23 d24 hN12 (fun j h1 h2 h3 h4 => by
        show (if net.val.toZ.s j ≠ 0 then net.val.toZ.W c j * |net.val.toZ.s j| else 0) = 0
        rw [if_neg (fun h => h (hoff j h1 h2 h3 h4))])
    rw [if_pos sP1.ne', if_pos sP2.ne', if_pos sN1.ne, if_pos sN2.ne, htot] at e
    linarith
  have hP2 : net.val.toZ.W c P2 * |net.val.toZ.s P2| =
      -(net.val.toZ.W c P1 * |net.val.toZ.s P1|) := by linarith
  have hN2 : net.val.toZ.W c N2 * |net.val.toZ.s N2| =
      -(net.val.toZ.W c N1 * |net.val.toZ.s N1|) := by linarith
  have MF := marg_four (k := c) hP12 d13 d14 d23 d24 hN12 hoff sP1.ne' sP2.ne' sN1.ne sN2.ne
  have hX := fun t => (MF y1 t).symm.trans (mX t)
  have hY := fun t => (MF y2 t).symm.trans (mY t)
  simp only [hP2, hN2] at hX hY
  -- the crossing point
  obtain ⟨A, B, -, -, hAB, hq⟩ := hqp
  obtain ⟨A', B', -, -, hAB', hq'⟩ := hqn
  have hqq := hq.trans hq'.symm
  have hx : A * fhat net.val.toZ P1 y1 + B * fhat net.val.toZ P2 y1 =
      A' * fhat net.val.toZ N1 y1 + B' * fhat net.val.toZ N2 y1 := congrFun hqq y1
  have hyy : A * fhat net.val.toZ P1 y2 + B * fhat net.val.toZ P2 y2 =
      A' * fhat net.val.toZ N1 y2 + B' * fhat net.val.toZ N2 y2 := congrFun hqq y2
  have H := marg2 hX hY hAB hAB' hx hyy
  -- equal coordinates at `y1`, `y2` mean equal classes
  have peq : ∀ j k, net.val.toZ.s j ≠ 0 → net.val.toZ.s k ≠ 0 →
      fhat net.val.toZ j y1 = fhat net.val.toZ k y1 → fhat net.val.toZ j y2 = fhat net.val.toZ k y2 →
      fhat net.val.toZ j = fhat net.val.toZ k := by
    intro j k hj hk e1 e2
    refine pt_eq3 hox' hy1o.symm hy2o.symm hy1x.symm hy2x.symm hy12 ?_ ?_ e1 e2
    · rw [sum_fhat _ j hj, sum_fhat _ k hk]
    · rw [hcom j hj, hcom k hk]
  intro j0 _hs0
  rw [omega_four hP12 d13 d14 d23 d24 hN12 hoff sP1.ne' sP2.ne' sN1.ne sN2.ne, hP2, hN2]
  rcases H with ⟨hPd, hNd⟩ | ⟨e1, e2, e3, e4, e5⟩ | ⟨e1, e2, e3, e4, e5⟩
  · have hP0 : (if fhat net.val.toZ P1 = fhat net.val.toZ j0 then
          net.val.toZ.W c P1 * |net.val.toZ.s P1| else 0) +
        (if fhat net.val.toZ P2 = fhat net.val.toZ j0 then
          -(net.val.toZ.W c P1 * |net.val.toZ.s P1|) else 0) = 0 := by
      rcases hPd with h | ⟨h1, h2⟩
      · rw [h]
        split_ifs <;> ring
      · rw [peq P1 P2 sP1.ne' sP2.ne' h1 h2]
        split_ifs <;> ring
    have hN0 : (if fhat net.val.toZ N1 = fhat net.val.toZ j0 then
          net.val.toZ.W c N1 * |net.val.toZ.s N1| else 0) +
        (if fhat net.val.toZ N2 = fhat net.val.toZ j0 then
          -(net.val.toZ.W c N1 * |net.val.toZ.s N1|) else 0) = 0 := by
      rcases hNd with h | ⟨h1, h2⟩
      · rw [h]
        split_ifs <;> ring
      · rw [peq N1 N2 sN1.ne sN2.ne h1 h2]
        split_ifs <;> ring
    linarith
  · rw [peq N1 P1 sN1.ne sP1.ne' e1 e3, peq N2 P2 sN2.ne sP2.ne' e2 e4, e5]
    split_ifs <;> ring
  · rw [peq N1 P2 sN1.ne sP2.ne' e1 e3, peq N2 P1 sN2.ne sP1.ne' e2 e4, e5]
    split_ifs <;> ring

/-- **Link** (contrapositive of `visible_killT`). -/
lemma link73T {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    {a b c' d' : Fin 4} (ha : a = p ∨ a = q) (hb : b = r ∨ b = s) (hab : a ≠ b) (hac : a ≠ c')
    (had : a ≠ d') (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (hfree : WipNormal73z2.C73.FreePair net.val.toZ a b c' d') {j0 : Fin 7}
    (hs0 : net.val.toZ.s j0 ≠ 0) (hΩ : Omega net.val.toZ c (fhat net.val.toZ j0) ≠ 0)
    (hv : fhat net.val.toZ j0 c' < 0 ∨ fhat net.val.toZ j0 d' < 0) :
    ∃ j, net.val.toZ.s j ≠ 0 ∧ fhat net.val.toZ j c' = fhat net.val.toZ j0 c' ∧
      fhat net.val.toZ j d' = fhat net.val.toZ j0 d' ∧ fhat net.val.toZ j ≠ fhat net.val.toZ j0 := by
  by_contra hno
  push_neg at hno
  exact hΩ (visible_killT hR hnp ha hb hab hac had hbc hbd hcd hfree hs0 hv hno)

/-- **Two links close.** At `z = 3`, if `u_j0` is negative at the index `o` of a frame pair
`{o, x}` and the cross pairs `(x, y1)`, `(x, y2)` are free, then `Ω_c(u_j0) = 0`. -/
theorem corr_of_linksT (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3) {o x y1 y2 : Fin 4}
    (hox : (o = p ∧ x = q) ∨ (o = q ∧ x = p) ∨ (o = r ∧ x = s) ∨ (o = s ∧ x = r))
    (hy : y1 ≠ y2 ∧ y1 ≠ o ∧ y1 ≠ x ∧ y2 ≠ o ∧ y2 ≠ x)
    (hf1 : WipNormal73z2.C73.FreePair net.val.toZ x y1 o y2)
    (hf2 : WipNormal73z2.C73.FreePair net.val.toZ x y2 o y1) {j0 : Fin 7}
    (hs0 : net.val.toZ.s j0 ≠ 0) (hneg : fhat net.val.toZ j0 o < 0) :
    Omega net.val.toZ c (fhat net.val.toZ j0) = 0 := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  have hy' := hy
  obtain ⟨hy12, hy1o, hy1x, hy2o, hy2x⟩ := hy'
  have hox' : o ≠ x := ox_ne hpq hrs hox
  by_contra hΩ
  obtain ⟨a, b, ha, hb, hab, hao, hay, hbo, hby, hoy, hfab⟩ :=
    ox_pair hpq hpr hps hqr hqs hrs hox hy12 hy1o hy1x hy2o hy2x hf1
  obtain ⟨j1, hs1, h1o, h1y, h1⟩ :=
    link73T hR hnp ha hb hab hao hay hbo hby hoy hfab hs0 hΩ (Or.inl hneg)
  obtain ⟨a', b', ha', hb', hab', hao', hay', hbo', hby', hoy', hfab'⟩ :=
    ox_pair hpq hpr hps hqr hqs hrs hox hy12.symm hy2o hy2x hy1o hy1x hf2
  obtain ⟨j2, hs2, h2o, h2y, h2⟩ :=
    link73T hR hnp ha' hb' hab' hao' hay' hbo' hby' hoy' hfab' hs0 hΩ (Or.inl hneg)
  have hshare := share73 (z3_dep net hz) hox' hy1o.symm hy2o.symm hy1x.symm hy2x.symm hy12
    hs0 hs1 hs2 h1o h1y h1 h2o h2y h2
  exact hΩ (grid73T net hR hnp hz hox hy hneg hshare hf1 hf2 j0 hs0)

/-- **No root** (step `a5b`). At `z = 3` with all four cross pairs free, `Ω_c` vanishes on every
class. -/
theorem z3_norootT (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3)
    (hfree : WipNormal73z2.C73.FreePair net.val.toZ p r q s ∧ WipNormal73z2.C73.FreePair net.val.toZ p s q r ∧ WipNormal73z2.C73.FreePair net.val.toZ q r p s ∧ WipNormal73z2.C73.FreePair net.val.toZ q s p r) : CorrZero73 net c := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  obtain ⟨f1, f2, f3, f4⟩ := hfree
  intro j0 hs0
  obtain ⟨i, hi⟩ : ∃ i, fhat net.val.toZ j0 i < 0 := by
    by_contra hno
    push_neg at hno
    have h1 := sum_fhat net.val.toZ j0 hs0
    have h2 : 0 ≤ ∑ i, fhat net.val.toZ j0 i := Finset.sum_nonneg fun i _ => hno i
    linarith
  rcases cover4 p q r s hpq hpr hps hqr hqs hrs i with h | h | h | h <;> rw [h] at hi
  · exact corr_of_linksT net hR hnp hz (Or.inl ⟨rfl, rfl⟩)
      ⟨hrs, hpr.symm, hqr.symm, hps.symm, hqs.symm⟩ f3 f4 hs0 hi
  · exact corr_of_linksT net hR hnp hz (Or.inr (Or.inl ⟨rfl, rfl⟩))
      ⟨hrs, hqr.symm, hpr.symm, hqs.symm, hps.symm⟩ f1 f2 hs0 hi
  · exact corr_of_linksT net hR hnp hz (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      ⟨hpq, hpr, hps, hqr, hqs⟩ (freePair_swap34.1 (freePair_swap12.1 f2))
      (freePair_swap34.1 (freePair_swap12.1 f4)) hs0 hi
  · exact corr_of_linksT net hR hnp hz (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      ⟨hpq, hps, hpr, hqs, hqr⟩ (freePair_swap34.1 (freePair_swap12.1 f1))
      (freePair_swap34.1 (freePair_swap12.1 f3)) hs0 hi

/-- **One root** (step `a5b`). At `z = 3` with the root `(p, r)`, every class with `Ω_c ≠ 0`
is nonnegative at `p` and at `r`. -/
theorem z3_root_reduceT (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3) (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s) :
    ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 → 0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  obtain ⟨f2, f3, f4⟩ := roots_z3T hR hnp hz hroot
  intro j hs hΩ
  by_contra hneg
  rw [not_and_or, not_le, not_le] at hneg
  rcases hneg with h | h
  · exact hΩ (corr_of_linksT net hR hnp hz (Or.inl ⟨rfl, rfl⟩)
      ⟨hrs, hpr.symm, hqr.symm, hps.symm, hqs.symm⟩ f3 f4 hs h)
  · exact hΩ (corr_of_linksT net hR hnp hz (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      ⟨hpq, hpr, hps, hqr, hqs⟩ (freePair_swap34.1 (freePair_swap12.1 f2))
      (freePair_swap34.1 (freePair_swap12.1 f4)) hs h)
/-- **The zero-sum rows.** At `z = 3` with the root `(p, r)` the zero-sum rows are the two frame
rows and the root row. -/
theorem rows73T (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3)
    (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s) :
    ∃ (f1 f2 f3 : Fin 7) (κ1 κ2 κ3 : ℝ), κ1 ≠ 0 ∧ κ2 ≠ 0 ∧ κ3 ≠ 0 ∧
      net.val.toZ.A f1 = κ1 • (unitVec p - unitVec q) ∧
      net.val.toZ.A f2 = κ2 • (unitVec r - unitVec s) ∧
      net.val.toZ.A f3 = κ3 • (unitVec p - unitVec r) ∧
      ∀ j, net.val.toZ.s j = 0 → j = f1 ∨ j = f2 ∨ j = f3 := by
  obtain ⟨⟨f1, hs1, -, κ1, hκ1, hA1⟩, ⟨f2, hs2, -, κ2, hκ2, hA2⟩⟩ := frame73T hR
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

/-- **The linear parts** (coefficient extraction on the cone `C₀`). -/
theorem coeffs73T (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) {f1 f2 f3 : Fin 7} {κ1 κ2 κ3 : ℝ} (h1 : κ1 ≠ 0)
    (h2 : κ2 ≠ 0) (h3 : κ3 ≠ 0)
    (hA1 : net.val.toZ.A f1 = κ1 • (unitVec p - unitVec q))
    (hA2 : net.val.toZ.A f2 = κ2 • (unitVec r - unitVec s))
    (hA3 : net.val.toZ.A f3 = κ3 • (unitVec p - unitVec r))
    (hzero : ∀ j, net.val.toZ.s j = 0 → j = f1 ∨ j = f2 ∨ j = f3) :
    net.val.w₃ c • linPart net.val.toZ c =
        unitVec (if 0 < κ1 then q else p) - unitVec (if 0 < κ2 then s else r) ∧
    ∃ γ : ℝ, net.val.w₃ n • linPart net.val.toZ n + γ • linPart net.val.toZ m =
        unitVec (if 0 < κ2 then s else r) := by
  obtain ⟨-, -, -, -, -, -, hdm, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, hcomp, hB⟩ := hR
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
  · -- the `n`-identity on the cone `K` (two-gate: no `OneGateAt`)
    have hKid : ∀ x : Point 4, κ1 * (x p - x q) ≤ 0 → κ2 * (x r - x s) ≤ 0 →
        κ3 * (x p - x r) ≤ 0 →
        net.val.w₃ n * lin (linPart net.val.toZ n) x +
          net.val.w₃ m * relu (lin (linPart net.val.toZ m) x) = x (if 0 < κ2 then s else r) := by
      intro x c1 c2 c3
      have hx : ∀ j, net.val.toZ.s j = 0 → lin (net.val.toZ.A j) x ≤ 0 := by
        intro j hj
        rcases hzero j hj with e | e | e <;> rw [e]
        · rw [hA1, lin_pair]
          exact c1
        · rw [hA2, lin_pair]
          exact c2
        · rw [hA3, lin_pair]
          exact c3
      have e := hB x
      rw [gp_C0 _ n _ hx, gp_C0 _ m _ hx, max_sel h2 c2] at e
      rw [e]
      split_ifs <;> rfl
    -- `lin L_m` cannot take both signs on `K` (the gate of `m` would put a kink into a linear
    -- function on the segment between the two points)
    have hsgn : ∀ x1 x2 : Point 4,
        (κ1 * (x1 p - x1 q) ≤ 0 ∧ κ2 * (x1 r - x1 s) ≤ 0 ∧ κ3 * (x1 p - x1 r) ≤ 0) →
        (κ1 * (x2 p - x2 q) ≤ 0 ∧ κ2 * (x2 r - x2 s) ≤ 0 ∧ κ3 * (x2 p - x2 r) ≤ 0) →
        0 < lin (linPart net.val.toZ m) x1 → lin (linPart net.val.toZ m) x2 < 0 → False := by
      rintro x1 x2 ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ hg1 hg2
      obtain ⟨G1, hG1⟩ : ∃ g : ℝ, g = lin (linPart net.val.toZ m) x1 := ⟨_, rfl⟩
      obtain ⟨G2, hG2⟩ : ∃ g : ℝ, g = lin (linPart net.val.toZ m) x2 := ⟨_, rfl⟩
      rw [← hG1] at hg1
      rw [← hG2] at hg2
      have hden : 0 < G1 - G2 := by linarith
      obtain ⟨lam, hlam⟩ : ∃ l : ℝ, l = G1 / (G1 - G2) := ⟨_, rfl⟩
      have hl0 : 0 < lam := by rw [hlam]; exact div_pos hg1 hden
      have hl1 : lam < 1 := by rw [hlam]; exact (div_lt_one hden).2 (by linarith)
      have hlm : lam * (G1 - G2) = G1 := by rw [hlam]; exact div_mul_cancel G1 hden.ne'
      obtain ⟨xs, hxs⟩ : ∃ x : Point 4, x = x1 + lam • (x2 - x1) := ⟨_, rfl⟩
      have hxi : ∀ i, xs i = x1 i + lam * (x2 i - x1 i) := fun i => by rw [hxs]; rfl
      have hlinx : ∀ v : Point 4, lin v xs = lin v x1 + lam * (lin v x2 - lin v x1) := by
        intro v
        rw [hxs, lin_add_right, lin_smul_right, lin_sub_right]
      have hl1' : 0 ≤ 1 - lam := by linarith
      have c1 : κ1 * (xs p - xs q) ≤ 0 := by
        rw [hxi, hxi]
        have e : κ1 * (x1 p + lam * (x2 p - x1 p) - (x1 q + lam * (x2 q - x1 q))) =
            (1 - lam) * (κ1 * (x1 p - x1 q)) + lam * (κ1 * (x2 p - x2 q)) := by ring
        rw [e]
        nlinarith [mul_nonneg hl1' (neg_nonneg.2 a1), mul_nonneg hl0.le (neg_nonneg.2 b1)]
      have c2 : κ2 * (xs r - xs s) ≤ 0 := by
        rw [hxi, hxi]
        have e : κ2 * (x1 r + lam * (x2 r - x1 r) - (x1 s + lam * (x2 s - x1 s))) =
            (1 - lam) * (κ2 * (x1 r - x1 s)) + lam * (κ2 * (x2 r - x2 s)) := by ring
        rw [e]
        nlinarith [mul_nonneg hl1' (neg_nonneg.2 a2), mul_nonneg hl0.le (neg_nonneg.2 b2)]
      have c3 : κ3 * (xs p - xs r) ≤ 0 := by
        rw [hxi, hxi]
        have e : κ3 * (x1 p + lam * (x2 p - x1 p) - (x1 r + lam * (x2 r - x1 r))) =
            (1 - lam) * (κ3 * (x1 p - x1 r)) + lam * (κ3 * (x2 p - x2 r)) := by ring
        rw [e]
        nlinarith [mul_nonneg hl1' (neg_nonneg.2 a3), mul_nonneg hl0.le (neg_nonneg.2 b3)]
      have hgs : lin (linPart net.val.toZ m) xs = 0 := by
        rw [hlinx, ← hG1, ← hG2]
        linear_combination -hlm
      have E1 := hKid x1 a1 a2 a3
      have E2 := hKid x2 b1 b2 b3
      have Es := hKid xs c1 c2 c3
      rw [← hG1, relu_of_nonneg hg1.le] at E1
      rw [← hG2, relu_of_nonpos hg2.le, mul_zero, add_zero] at E2
      rw [hgs, relu_of_nonpos (le_refl (0 : ℝ)), mul_zero, add_zero] at Es
      have Ls := hlinx (linPart net.val.toZ n)
      have Xs := hxi (if 0 < κ2 then s else r)
      have key : (1 - lam) * (net.val.w₃ m * G1) = 0 := by
        linear_combination (1 - lam) * E1 - Es + net.val.w₃ n * Ls - Xs + lam * E2
      rcases mul_eq_zero.1 key with h | h
      · linarith
      · rcases mul_eq_zero.1 h with h' | h'
        · linarith
        · linarith
    by_cases hall : ∀ (i : Fin 4) (t : ℝ), 0 ≤ t → t ≤ 1 →
        0 ≤ lin (linPart net.val.toZ m) (xs73 q r s (sg κ1) (sg κ2) (sg κ3) + t • unitVec i)
    · refine ⟨net.val.w₃ m,
        lin_det _ _ (xs73 q r s (sg κ1) (sg κ2) (sg κ3)) fun i t ht0 ht1 => ?_⟩
      obtain ⟨c1, c2, c3⟩ := c0_test hpq hpr hps hqr hqs hrs h1 h2 h3 i ht0 ht1
      have e := hKid _ c1 c2 c3
      rw [relu_of_nonneg (hall i t ht0 ht1)] at e
      rw [lin_add_left, lin_smul_left, lin_smul_left, WipZ5.lin_unitVec_left]
      linarith [e]
    · push_neg at hall
      obtain ⟨i2, t2, ht2a, ht2b, hneg⟩ := hall
      refine ⟨0, lin_det _ _ (xs73 q r s (sg κ1) (sg κ2) (sg κ3)) fun i t ht0 ht1 => ?_⟩
      obtain ⟨c1, c2, c3⟩ := c0_test hpq hpr hps hqr hqs hrs h1 h2 h3 i ht0 ht1
      have hle : lin (linPart net.val.toZ m)
          (xs73 q r s (sg κ1) (sg κ2) (sg κ3) + t • unitVec i) ≤ 0 := by
        by_contra hpos
        push_neg at hpos
        exact hsgn _ _ ⟨c1, c2, c3⟩ (c0_test hpq hpr hps hqr hqs hrs h1 h2 h3 i2 ht2a ht2b)
          hpos hneg
      have e := hKid _ c1 c2 c3
      rw [relu_of_nonpos hle, mul_zero, add_zero] at e
      rw [lin_add_left, lin_smul_left, lin_smul_left, WipZ5.lin_unitVec_left]
      linarith [e]

/-- **The `-∞` test.** If `d_c Gm_c = A - B - θ (x_α - x_β)` with `θ ≠ 0` for a cross pair
`(α, β)` (partners `α'`, `β'`), then `minus_kink` fails at
`x₀ = (x_α, x_β, x_β', x_α') = (0, 1, T, T - θ)` along `e_α'`. -/
theorem gm_testT (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) (hβc : net.val.toZ.negIn.Tp c = 0)
    {f1 f2 f3 : Fin 7} {κ1 κ2 κ3 : ℝ} (h1 : κ1 ≠ 0) (h2 : κ2 ≠ 0) (h3 : κ3 ≠ 0)
    (hA1 : net.val.toZ.A f1 = κ1 • (unitVec p - unitVec q))
    (hA2 : net.val.toZ.A f2 = κ2 • (unitVec r - unitVec s))
    (hA3 : net.val.toZ.A f3 = κ3 • (unitVec p - unitVec r))
    (hzero : ∀ j, net.val.toZ.s j = 0 → j = f1 ∨ j = f2 ∨ j = f3)
    {α α' β β' : Fin 4} (hα : (α = p ∧ α' = q) ∨ (α = q ∧ α' = p))
    (hβ : (β = r ∧ β' = s) ∨ (β = s ∧ β' = r)) {θ : ℝ} (hθ : θ ≠ 0)
    (hG : ∀ x, net.val.w₃ c * Gm net.val.toZ c x =
      max (x p) (x q) - max (x r) (x s) - θ * (x α - x β)) : False := by
  obtain ⟨hnm, hnc, hmc, -, hdn, hβm, -, -, -, hdc, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR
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

/-- **Case II, core** (frame signs `(+, +)`): the class of `P1` survives with the partner `N1`,
the class of `P2` is that of `N2` with cancelling weights. Then `β_c = 0` and
`d_c Gm_c = A - B - θ (x_α - x_β)` with `θ ≠ 0`, contradicting `gm_testT`. -/
theorem caseII_coreT (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) {f1 f2 f3 : Fin 7} {κ1 κ2 κ3 : ℝ} (h1 : κ1 ≠ 0)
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
  obtain ⟨-, -, -, -, -, -, -, -, -, hdc, hpq, hpr, hps, hqr, hqs, hrs, hcomp, -⟩ := hR'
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
    refine gm_testT net hR hβc h1 h2 h3 hA1 hA2 hA3 hzero (α := p) (α' := q) (β := s) (β' := r)
      (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (θ := net.val.w₃ c * (nt.W c P1 * nt.s P1) * fhat nt N1 p) (mul_ne_zero hK hNp.ne') ?_
    intro x
    rw [hGm, WipRelay73.lin4 hpq hpr hps hqr hqs hrs, WipRelay73.lin4 hpq hpr hps hqr hqs hrs, hl1.1, hl1.2, a1, a2, a3]
    ring
  · have hNr : 0 < fhat nt N1 r := by linarith
    refine gm_testT net hR hβc h1 h2 h3 hA1 hA2 hA3 hzero (α := q) (α' := p) (β := r) (β' := s)
      (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (θ := -(net.val.w₃ c * (nt.W c P1 * nt.s P1) * fhat nt N1 r))
      (neg_ne_zero.2 (mul_ne_zero hK hNr.ne')) ?_
    intro x
    rw [hGm, WipRelay73.lin4 hpq hpr hps hqr hqs hrs, WipRelay73.lin4 hpq hpr hps hqr hqs hrs, hl1.1, hl1.2, a1, a2, a3]
    ring
/-- **Frame signs `(+, -)`** (`(a, b) = (q, r)`), weak survivor hypothesis: a positive-sum class
on the line through `-e_q`, `-e_r` does not survive. -/
theorem nosurv_qr_wT (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3)
    (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s)
    (hsurv : ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 →
      0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r)
    {P1 P2 N1 N2 : Fin 7} (R : Rows4 net.val.toZ P1 P2 N1 N2)
    (hX : ∃ X, X ∈ segment ℝ (fhat net.val.toZ P1) (fhat net.val.toZ P2) ∧
      X ∈ segment ℝ (fhat net.val.toZ N1) (fhat net.val.toZ N2))
    (hl1 : fhat net.val.toZ P1 p = 0 ∧ fhat net.val.toZ P1 s = 0)
    (hl2 : fhat net.val.toZ P2 p = 0 ∧ fhat net.val.toZ P2 s = 0) :
    Omega net.val.toZ c (fhat net.val.toZ P1) = 0 := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  obtain ⟨fps, fqr, -⟩ := roots_z3T hR hnp hz hroot
  set nt := net.val.toZ
  have hU := fhat_ne_P nt hnp R.p12 R.sP1 R.sP2
  have hUN := fhat_ne_N nt hnp R.n12 R.sN1 R.sN2
  by_contra hΩ
  obtain ⟨-, hr1⟩ := hsurv P1 R.sP1.ne' hΩ
  have s1 := fsum4 nt R.sP1.ne' hpq hpr hps hqr hqs hrs
  have hq1 : fhat nt P1 q < 0 := by linarith [hl1.1, hl1.2]
  -- first fiber: over `(q, r)`, free pair `(p, s)`
  have hv := visible73T hR hnp (Or.inl rfl) (Or.inr rfl) hps hpq hpr hqs.symm hrs.symm hqr fps
    (fhat nt P1) hq1
  have hout : ¬ (fhat nt P2 q = fhat nt P1 q ∧ fhat nt P2 r = fhat nt P1 r) := by
    rintro ⟨e1, e2⟩
    exact hU (pt_ext4 hpq hpr hps hqr hqs hrs (by rw [hl1.1, hl2.1]) e1.symm e2.symm
      (by rw [hl1.2, hl2.2]))
  obtain ⟨N, hN, hc, hd, hne, hΩN, -⟩ := partner73 R hUN hv hΩ hout
  have hsN := rows4_sN R hN
  obtain ⟨hNp, -⟩ := hsurv N hsN hΩN
  have sN := fsum4 nt hsN hpq hpr hps hqr hqs hrs
  have hNs : fhat nt N s = -fhat nt N p := by linarith [hl1.1, hl1.2]
  have hlam : 0 < fhat nt N p := by
    refine lt_of_le_of_ne hNp (Ne.symm fun h0 => hne ?_)
    exact pt_ext4 hpq hpr hps hqr hqs hrs (by rw [h0, hl1.1]) hc hd
      (by rw [hNs, h0, hl1.2, neg_zero])
  have hNs' : fhat nt N s < 0 := by linarith
  -- second fiber: over `(s, p)`, free pair `(q, r)`
  have hv2 := visible73T hR hnp (Or.inr rfl) (Or.inl rfl) hqr hqs hpq.symm hrs hpr.symm hps.symm
    (freePair_swap34.1 fqr) (fhat nt N) hNs'
  have o1 : ¬ (fhat nt P1 s = fhat nt N s ∧ fhat nt P1 p = fhat nt N p) := fun h => by
    have := h.2; rw [hl1.1] at this; linarith
  have o2 : ¬ (fhat nt P2 s = fhat nt N s ∧ fhat nt P2 p = fhat nt N p) := fun h => by
    have := h.2; rw [hl2.1] at this; linarith
  rcases hN with e | e
  · rw [e] at hv2 hΩN o1 o2 hlam
    obtain ⟨-, k2⟩ := partnerN1 R hUN hv2 hΩN o1 o2
    have := cross_coord hX hl1.1 hl2.1 k2.symm
    linarith
  · rw [e] at hv2 hΩN o1 o2 hlam
    obtain ⟨-, k2⟩ := partnerN1 R.swapN (Ne.symm hUN) hv2 hΩN o1 o2
    have := cross_coord hX hl1.1 hl2.1 k2
    linarith

/-- **Frame signs `(-, +)`** (`(a, b) = (p, s)`), weak survivor hypothesis: a positive-sum class
on the line through `-e_p`, `-e_s` does not survive. -/
theorem nosurv_ps_wT (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3)
    (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s)
    (hsurv : ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 →
      0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r)
    {P1 P2 N1 N2 : Fin 7} (R : Rows4 net.val.toZ P1 P2 N1 N2)
    (hX : ∃ X, X ∈ segment ℝ (fhat net.val.toZ P1) (fhat net.val.toZ P2) ∧
      X ∈ segment ℝ (fhat net.val.toZ N1) (fhat net.val.toZ N2))
    (hl1 : fhat net.val.toZ P1 q = 0 ∧ fhat net.val.toZ P1 r = 0)
    (hl2 : fhat net.val.toZ P2 q = 0 ∧ fhat net.val.toZ P2 r = 0) :
    Omega net.val.toZ c (fhat net.val.toZ P1) = 0 := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  obtain ⟨fps, fqr, -⟩ := roots_z3T hR hnp hz hroot
  set nt := net.val.toZ
  have hU := fhat_ne_P nt hnp R.p12 R.sP1 R.sP2
  have hUN := fhat_ne_N nt hnp R.n12 R.sN1 R.sN2
  by_contra hΩ
  obtain ⟨hp1, -⟩ := hsurv P1 R.sP1.ne' hΩ
  have s1 := fsum4 nt R.sP1.ne' hpq hpr hps hqr hqs hrs
  have hs1 : fhat nt P1 s < 0 := by linarith [hl1.1, hl1.2]
  -- first fiber: over `(s, p)`, free pair `(q, r)`
  have hv := visible73T hR hnp (Or.inr rfl) (Or.inl rfl) hqr hqs hpq.symm hrs hpr.symm hps.symm
    (freePair_swap34.1 fqr) (fhat nt P1) hs1
  have hout : ¬ (fhat nt P2 s = fhat nt P1 s ∧ fhat nt P2 p = fhat nt P1 p) := by
    rintro ⟨e1, e2⟩
    exact hU (pt_ext4 hpq hpr hps hqr hqs hrs e2.symm (by rw [hl1.1, hl2.1])
      (by rw [hl1.2, hl2.2]) e1.symm)
  obtain ⟨N, hN, hc, hd, hne, hΩN, -⟩ := partner73 R hUN hv hΩ hout
  have hsN := rows4_sN R hN
  obtain ⟨-, hNr⟩ := hsurv N hsN hΩN
  have sN := fsum4 nt hsN hpq hpr hps hqr hqs hrs
  have hNq : fhat nt N q = -fhat nt N r := by linarith [hl1.1, hl1.2]
  have hlam : 0 < fhat nt N r := by
    refine lt_of_le_of_ne hNr (Ne.symm fun h0 => hne ?_)
    exact pt_ext4 hpq hpr hps hqr hqs hrs hd (by rw [hNq, h0, hl1.1, neg_zero])
      (by rw [h0, hl1.2]) hc
  have hNq' : fhat nt N q < 0 := by linarith
  -- second fiber: over `(q, r)`, free pair `(p, s)`
  have hv2 := visible73T hR hnp (Or.inl rfl) (Or.inr rfl) hps hpq hpr hqs.symm hrs.symm hqr fps
    (fhat nt N) hNq'
  have o1 : ¬ (fhat nt P1 q = fhat nt N q ∧ fhat nt P1 r = fhat nt N r) := fun h => by
    have := h.2; rw [hl1.2] at this; linarith
  have o2 : ¬ (fhat nt P2 q = fhat nt N q ∧ fhat nt P2 r = fhat nt N r) := fun h => by
    have := h.2; rw [hl2.2] at this; linarith
  rcases hN with e | e
  · rw [e] at hv2 hΩN o1 o2 hlam
    obtain ⟨-, k2⟩ := partnerN1 R hUN hv2 hΩN o1 o2
    have := cross_coord hX hl1.2 hl2.2 k2.symm
    linarith
  · rw [e] at hv2 hΩN o1 o2 hlam
    obtain ⟨-, k2⟩ := partnerN1 R.swapN (Ne.symm hUN) hv2 hΩN o1 o2
    have := cross_coord hX hl1.2 hl2.2 k2
    linarith

/-- **Frame signs `(-, -)`** (`(a, b) = (p, r)`), weak survivor hypothesis. -/
theorem nosurv_pr_wT (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s)
    (hsurv : ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 →
      0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r)
    {P : Fin 7} (hsP : net.val.toZ.s P ≠ 0)
    (hl : fhat net.val.toZ P q = 0 ∧ fhat net.val.toZ P s = 0) :
    Omega net.val.toZ c (fhat net.val.toZ P) = 0 := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  by_contra hΩ
  obtain ⟨hp1, hr1⟩ := hsurv P hsP hΩ
  have s1 := fsum4 net.val.toZ hsP hpq hpr hps hqr hqs hrs
  linarith [hl.1, hl.2]

open Classical in
/-- `partner_qs` of `Z3RootII` with the weak survivor hypothesis (same proof). -/
theorem partner_qs_wT (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3)
    (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s)
    (hsurv : ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 →
      0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r)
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
  obtain ⟨fps, fqr, -⟩ := roots_z3T hR hnp hz hroot
  set nt := net.val.toZ
  have hU := fhat_ne_P nt hnp R.p12 R.sP1 R.sP2
  have hUN := fhat_ne_N nt hnp R.n12 R.sN1 R.sN2
  have s1 := fsum4 nt R.sP1.ne' hpq hpr hps hqr hqs hrs
  have s2 := fsum4 nt R.sP2.ne' hpq hpr hps hqr hqs hrs
  by_cases hq1 : fhat nt P1 q < 0
  · have hv := visible73T hR hnp (Or.inl rfl) (Or.inr rfl) hps hpq hpr hqs.symm hrs.symm hqr fps
      (fhat nt P1) hq1
    have hout : ¬ (fhat nt P2 q = fhat nt P1 q ∧ fhat nt P2 r = fhat nt P1 r) := by
      rintro ⟨e1, e2⟩
      exact hU (pt_ext4 hpq hpr hps hqr hqs hrs (by rw [hl1.1, hl2.1]) e1.symm e2.symm
        (by linarith [hl1.1, hl1.2, hl2.1, hl2.2]))
    obtain ⟨N, hN, hc, hd, hne, hΩN, hfib⟩ := partner73 R hUN hv hΩ hout
    have hsN := rows4_sN R hN
    obtain ⟨hNp, hNr⟩ := hsurv N hsN hΩN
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
    have hv := visible73T hR hnp (Or.inr rfl) (Or.inl rfl) hqr hqs hpq.symm hrs hpr.symm hps.symm
      (freePair_swap34.1 fqr) (fhat nt P1) hs1
    have hout : ¬ (fhat nt P2 s = fhat nt P1 s ∧ fhat nt P2 p = fhat nt P1 p) := by
      rintro ⟨e1, e2⟩
      exact hU (pt_ext4 hpq hpr hps hqr hqs hrs e2.symm (by linarith [hl1.1, hl1.2, hl2.1, hl2.2])
        (by rw [hl1.2, hl2.2]) e1.symm)
    obtain ⟨N, hN, hc, hd, hne, hΩN, hfib⟩ := partner73 R hUN hv hΩ hout
    have hsN := rows4_sN R hN
    obtain ⟨hNp, hNr⟩ := hsurv N hsN hΩN
    have sN := fsum4 nt hsN hpq hpr hps hqr hqs hrs
    have hp0 : fhat nt N p = 0 := by rw [hd, hl1.1]
    have hr0 : fhat nt N r ≠ 0 := by
      intro h0
      exact hne (pt_ext4 hpq hpr hps hqr hqs hrs hd (by linarith [hl1.1, hl1.2])
        (by rw [h0, hl1.2]) hc)
    refine ⟨N, hN, hNp, hNr, ?_, Or.inr ⟨hp0, hc, by linarith [hl1.1, hl1.2]⟩, hfib⟩
    rw [hp0, zero_add]
    exact lt_of_le_of_ne hNr (Ne.symm hr0)

/-- `caseIV_qs` of `Z3RootII` with the weak survivor hypothesis (same proof). -/
theorem caseIV_qs_wT (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3)
    (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s)
    (hsurv : ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 →
      0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r)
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
    partner_qs_wT net hR hnp hz hroot hsurv R hl1 hl2 h1
  obtain ⟨N', hN', hN'p, hN'r, hN'pos, hsh', -⟩ :=
    partner_qs_wT net hR hnp hz hroot hsurv R.swapP hl2 hl1 h2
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

/-- `caseII_qs` of `Z3RootII` with the weak survivor hypothesis (same proof). -/
theorem caseII_qs_wT (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3)
    (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s)
    (hsurv : ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 →
      0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r)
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
    partner_qs_wT net hR hnp hz hroot hsurv R hl1 hl2 hΩ1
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
    exact caseII_coreT net hR h1 h2 h3 hA1 hA2 hA3 hzero R hW1 hτ hl1 hNpos hsh hb hΩ2 hωN
  · rw [e] at hNu2 hNpos hsh
    rw [if_neg hNu2, add_zero] at hΩ2
    have hb : fhat nt N1 = fhat nt P2 := by
      by_contra hb
      rw [if_neg hb, add_zero] at hΩ2
      exact hw2 hΩ2
    rw [if_pos hb] at hΩ2
    have hωN := hfib N1 (Or.inl rfl) (by rw [e]; exact R.n12) hb
    rw [e] at hωN
    exact caseII_coreT net hR h1 h2 h3 hA1 hA2 hA3 hzero R.swapN hW1 hτ hl1 hNpos hsh hb hΩ2 hωN

/-- **One root, the opposite-plane residual** (step `a6e`). At `z = 3` with the root `(p, r)`,
if every class with `Ω_c ≠ 0` is nonnegative at `p` and at `r`, then `Ω_c` vanishes on every
class. -/
theorem z3_rootT (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3) (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s)
    (hsurv : ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 → 0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r) : CorrZero73 net c := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, hTc, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  obtain ⟨f1, f2, f3, κ1, κ2, κ3, h1, h2, h3, hA1, hA2, hA3, hzero⟩ := rows73T net hR hz hroot
  obtain ⟨hc, γ, hn⟩ := coeffs73T net hR h1 h2 h3 hA1 hA2 hA3 hzero
  obtain ⟨P1, P2, N1, N2, hP12, hN12, sP1, sP2, sN1, sN2, hcov, hX⟩ := z3_crossing net hz
  have R : Rows4 net.val.toZ P1 P2 N1 N2 := ⟨hP12, hN12, sP1, sP2, sN1, sN2, hcov⟩
  have hX' : ∃ X, X ∈ segment ℝ (fhat net.val.toZ P2) (fhat net.val.toZ P1) ∧
      X ∈ segment ℝ (fhat net.val.toZ N1) (fhat net.val.toZ N2) := by
    obtain ⟨X, hX1, hX2⟩ := hX
    refine ⟨X, ?_, hX2⟩
    rw [segment_symm]
    exact hX1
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
    · exact (caseII_qs_wT net hR hnp hz hroot hsurv h1 h2 h3 hA1 hA2 hA3 hzero R.swapP hW2 hτ'
        hl2 hl1 e2 e1).elim
    · exact (caseII_qs_wT net hR hnp hz hroot hsurv h1 h2 h3 hA1 hA2 hA3 hzero R hW1 hτ hl1 hl2
        e1 e2).elim
    · exact (caseIV_qs_wT net hR hnp hz hroot hsurv R hl1 hl2 hX e1 e2).elim
  · -- `(a, b) = (q, r)`
    rw [if_pos k1, if_neg k2] at hline
    have hl1 : fhat net.val.toZ P1 p = 0 ∧ fhat net.val.toZ P1 s = 0 :=
      ⟨(hline p hpq hpr).1, (hline s hqs.symm hrs.symm).1⟩
    have hl2 : fhat net.val.toZ P2 p = 0 ∧ fhat net.val.toZ P2 s = 0 :=
      ⟨(hline p hpq hpr).2, (hline s hqs.symm hrs.symm).2⟩
    exact caseI73 net hnp R hW1 hτ (nosurv_qr_wT net hR hnp hz hroot hsurv R hX hl1 hl2)
      (nosurv_qr_wT net hR hnp hz hroot hsurv R.swapP hX' hl2 hl1)
  · -- `(a, b) = (p, s)`
    rw [if_neg k1, if_pos k2] at hline
    have hl1 : fhat net.val.toZ P1 q = 0 ∧ fhat net.val.toZ P1 r = 0 :=
      ⟨(hline q hpq.symm hqs).1, (hline r hpr.symm hrs).1⟩
    have hl2 : fhat net.val.toZ P2 q = 0 ∧ fhat net.val.toZ P2 r = 0 :=
      ⟨(hline q hpq.symm hqs).2, (hline r hpr.symm hrs).2⟩
    exact caseI73 net hnp R hW1 hτ (nosurv_ps_wT net hR hnp hz hroot hsurv R hX hl1 hl2)
      (nosurv_ps_wT net hR hnp hz hroot hsurv R.swapP hX' hl2 hl1)
  · -- `(a, b) = (p, r)`
    rw [if_neg k1, if_neg k2] at hline
    exact caseI73 net hnp R hW1 hτ
      (nosurv_pr_wT net hR hsurv R.sP1.ne' ⟨(hline q hpq.symm hqr).1, (hline s hps.symm hrs.symm).1⟩)
      (nosurv_pr_wT net hR hsurv R.sP2.ne' ⟨(hline q hpq.symm hqr).2, (hline s hps.symm hrs.symm).2⟩)

/-- **One root, no survivor hypothesis.** `z3_rootT` with the output of `z3_root_reduceT`. -/
theorem z3_root_fullT (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3)
    (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s) : CorrZero73 net c :=
  z3_rootT net hR hnp hz hroot (z3_root_reduceT net hR hnp hz hroot)

/-- **`z = 3`.** For every role tuple with `NoProp`, `Ω_c` vanishes on every class: with all
four cross pairs free by `z3_norootT`, otherwise the root is moved to `(p, r)` by
`troles_swap` and `z3_root_fullT` applies. -/
theorem z3_corrT (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3) :
    CorrZero73 net c := by
  by_cases h1 : WipNormal73z2.C73.FreePair net.val.toZ p r q s
  · by_cases h2 : WipNormal73z2.C73.FreePair net.val.toZ p s q r
    · by_cases h3 : WipNormal73z2.C73.FreePair net.val.toZ q r p s
      · by_cases h4 : WipNormal73z2.C73.FreePair net.val.toZ q s p r
        · exact z3_norootT net hR hnp hz ⟨h1, h2, h3, h4⟩
        · exact z3_root_fullT net (troles_swap (troles_swap hR).1).2 hnp hz h4
      · exact z3_root_fullT net (troles_swap hR).1 hnp hz h3
    · exact z3_root_fullT net (troles_swap hR).2 hnp hz h2
  · exact z3_root_fullT net hR hnp hz h1


end MaxCaterpillar.Fiber.WipTwoGate73

#print axioms MaxCaterpillar.Fiber.WipTwoGate73.coeffs73T
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.z3_norootT
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.z3_rootT
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.z3_corrT
