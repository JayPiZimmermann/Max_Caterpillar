import research.sN.wip_counts.twogate73.TRoles
import research.sN.wip_counts.twogate73.Setup
import research.sN.wip_counts.twogate73.C2Slope
import research.sN.wip_counts.relay73.Visible

/-! # twogate73 / TVisible: lane A's visible route without `OneGateAt` (step `b2f_tvisible`)

Port of `relay73/Visible.lean` to the two-gate setting. Lane A's `Roles73` contains
`OneGateAt m` and the comparator form of `c`; here neither is assumed.

* `t_preact_zero_cone`: with `Roles nt n m c` (`τ_n > 0`, `τ_m = τ_c = 0`, `d_m < 0 < d_c`),
  `NoProp` and a free pair `(a, b)`, `preact c = 0` on the open cone
  `{y_a = y_b > y_c', y_d', y_a > 0}` (`WipRelay73.gate_zero_cross'` needs only `d_m < 0`,
  `τ_n > 0`, `τ_c = 0`; the density argument of `preact_zero_cone` is unchanged).
* `t_corr_zero_cone`: `corr c = 0` on that cone. The comparator form is replaced by
  `gate_zero_closed_wedge` (Setup.lean): its hypothesis `hk0` holds since the only other neuron with
  `τ = 0` is `m`, and `d_m < 0`; so `Gp_c = 0` on the closed wedge. No matching is needed: `(a, b)`
  is any free pair.
* `t_visible` (step theorem): `fiber_cancel` with `t_corr_zero_cone`.
* `t_kill`: a class whose fiber at `(c', d')` is a single class and which is negative at `c'` or
  `d'` has `Ω_c = 0` (port of `visible_kill`).
* `t_nolink` (step theorem): with `TRoles`, a free cover and no linked classes, `CorrZero73 net c`
  (port of `nolink73`).
* `t_freeCover` (step theorem): at `z = 3`, or at `z = 4` with `PairZ p q`, the cross roots have one
  support (`z = 3`: `cross_unique_z3`; `z = 4`: the zero-sum rows are the two frame rows and the
  proportional pair `j, j'` of `PairZ`, and two root rows inside a proportional pair have the same
  support), so there is no star and `WipRelay73.cover_of_not_star` gives the free cover.

Test (`TVisibleTest.lean`): `tgFiber` with the role tuple `0 1 2 | 0 1 2 3` (`tg_troles`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)

/-! ## `preact c` and `corr c` vanish on a free open cone -/

/-- **`preact c` vanishes on a free open cone** (with `Roles`, no comparator form). -/
theorem t_preact_zero_cone (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hR : Roles nt n m c) (hnp : WipNormal73z2.NoProp nt)
    {a b c' d' : Fin 4} (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d') (hbc : b ≠ c')
    (hbd : b ≠ d') (hcd : c' ≠ d') (hfree : FreePair nt a b c' d')
    (y : Point 4) (hy : y a = y b) (hc : y c' < y a) (hd : y d' < y a) (hpos : 0 < y a) :
    WipNormal73z2.R1S73.preact nt c y = 0 := by
  obtain ⟨hnm, hnc, hmc, hTn, -, hTc, hdm, -⟩ := hR
  have hcov := WipNormal73z2.R1S73.cover4 a b c' d' hab hac had hbc hbd hcd
  obtain ⟨lam, hlam0, hlam⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_not_mem_finset
    (Finset.univ.image (fun j : Fin 7 => -nt.A j d' / nt.A j c'))
  have hlam0' : (0 : ℝ) < lam := hlam0
  obtain ⟨w, hw⟩ : ∃ w : Point 4, w = WipNormal73z2.R1S73.wpt c' d' lam := ⟨_, rfl⟩
  have hdir : ∀ j, nt.s j = 0 → lin (nt.A j) w ≠ 0 := by
    rw [hw]
    exact WipRelay73.zero_row_dir nt hnp hab hac had hbc hbd hcd hfree hlam
  set E : Finset ℝ := Finset.univ.image
    (fun j : Fin 7 => -lin (nt.A j) y / lin (nt.A j) w) with hE
  have wa : w a = 0 := by rw [hw]; exact WipRelay73.wpt73_other hac had lam
  have wb : w b = 0 := by rw [hw]; exact WipRelay73.wpt73_other hbc hbd lam
  have wc : w c' = -lam := by rw [hw]; exact WipRelay73.wpt73_c c' d' hcd lam
  have wd : w d' = -1 := by rw [hw]; exact WipRelay73.wpt73_d c' d' hcd lam
  have good : ∀ ε : ℝ, 0 < ε → ε ∉ E → WipNormal73z2.R1S73.preact nt c (y + ε • w) = 0 := by
    intro ε hε hεE
    have e : ∀ i, (y + ε • w) i = y i + ε * w i := fun i => rfl
    refine WipRelay73.gate_zero_cross' nt h hnm hnc hmc hdm hTn hTc a b c' d' hab hac had hbc
      hbd hcd hcov (y + ε • w) ?_ ?_ ?_ ?_ ?_
    · rw [e, e, wa, wb, hy]
    · rw [e, e, wa, wc]
      nlinarith [mul_pos hε hlam0']
    · rw [e, e, wa, wd]
      linarith
    · rw [e, wa]
      linarith
    · intro j hs h0
      rw [lin_add_right, lin_smul_right] at h0
      apply hεE
      rw [hE, Finset.mem_image]
      refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [div_eq_iff (hdir j hs)]
      linarith
  by_contra hne
  have hf : Continuous fun ε : ℝ => WipNormal73z2.R1S73.preact nt c (y + ε • w) :=
    (WipNormal73z2.continuous_preact nt c).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : (fun ε : ℝ => WipNormal73z2.R1S73.preact nt c (y + ε • w)) 0 ≠ 0 := by
    simpa using hne
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hf.continuousAt.eventually_ne h0)
  obtain ⟨ε, ⟨hε0, hεδ⟩, hεE⟩ := (Set.Ioo_infinite hδ).exists_not_mem_finset E
  apply hball (show dist ε 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; exact hεδ)
  exact good ε hε0 hεE

lemma fin3_other : ∀ k n m c : Fin 3, n ≠ m → n ≠ c → m ≠ c → k ≠ c → k ≠ n → k = m := by
  decide

/-- **`corr c` vanishes on a free open cone.** `Gp_c = 0` on the closed wedge by
`gate_zero_closed_wedge` (the only other neuron with `τ = 0` is `m`, with `d_m < 0`). -/
theorem t_corr_zero_cone (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hR : Roles nt n m c) (hnp : WipNormal73z2.NoProp nt)
    {a b c' d' : Fin 4} (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d') (hbc : b ≠ c')
    (hbd : b ≠ d') (hcd : c' ≠ d') (hfree : FreePair nt a b c' d') :
    ∀ y : Point 4, y a = y b → y c' < y a → y d' < y a → 0 < y a →
      WipNormal73z2.corr nt c y = 0 := by
  intro y hy hc hd hpos
  have hpre := t_preact_zero_cone nt h hR hnp hab hac had hbc hbd hcd hfree y hy hc hd hpos
  obtain ⟨hnm, hnc, hmc, hTn, -, hTc, hdm, -⟩ := hR
  have hk0 : ∀ k, k ≠ c → nt.Tp k = 0 → nt.d k ≤ 0 := by
    intro k hk hTk
    by_cases hkn : k = n
    · rw [hkn] at hTk
      linarith
    · rw [fin3_other k n m c hnm hnc hmc hk hkn]
      exact hdm.le
  have hG := gate_zero_closed_wedge nt h hTc hk0 a b c' d' hab hac had hbc hbd hcd hfree y hy
    hc.le hd.le
  have h5 := WipNormal73z2.preact_eq_Gp_corr nt c y
  rw [hpre, hG, zero_add] at h5
  exact h5.symm

/-! ## Step theorem `t_visible` -/

open Classical in
/-- **Visibility without `OneGateAt`** (step `b2f`). For every free pair `(a, b)` with complement
`{c', d'}` and every `v` with `v_c' < 0`, the rows whose classes agree with `v` at `c'` and `d'`
have total weight `Σ W_cj |s_j| = 0`. -/
theorem t_visible (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3} (hR : Roles nt n m c) (hnp : WipNormal73z2.NoProp nt) {a b c' d' : Fin 4} (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d') (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d') (hfree : FreePair nt a b c' d') (v : Point 4) (hv : v c' < 0) : ∑ j in Finset.univ.filter (WipNormal73z2.InFib nt v c' d'), nt.W c j * |nt.s j| = 0 :=
  WipNormal73z2.fiber_cancel nt c a b c' d' hab hac had hbc hbd hcd
    (t_corr_zero_cone nt h hR hnp hab hac had hbc hbd hcd hfree) v hv

/-! ## Killing classes and `t_nolink` -/

/-- `TRoles` gives `Roles`. -/
lemma roles_of_troles {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) : Roles net.val.toZ n m c := by
  obtain ⟨hnm, hnc, hmc, hTn, -, -, hdm, hTm, hTc, hdc, -⟩ := hR
  exact ⟨hnm, hnc, hmc, hTn, hTm, hTc, hdm, hdc⟩

/-- **Killing a class** (port of `visible_kill`). If the fiber of `fhat j0` at `(c', d')` is the
class of `j0` alone and `fhat j0` is negative at `c'` or at `d'`, then `Ω_c(fhat j0) = 0`. -/
theorem t_kill (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hR : Roles nt n m c) (hnp : WipNormal73z2.NoProp nt)
    {a b c' d' : Fin 4} (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d') (hbc : b ≠ c')
    (hbd : b ≠ d') (hcd : c' ≠ d') (hfree : FreePair nt a b c' d') {j0 : Fin 7}
    (hv : WipNormal73z2.fhat nt j0 c' < 0 ∨ WipNormal73z2.fhat nt j0 d' < 0)
    (hsing : ∀ j, nt.s j ≠ 0 → WipNormal73z2.fhat nt j c' = WipNormal73z2.fhat nt j0 c' →
      WipNormal73z2.fhat nt j d' = WipNormal73z2.fhat nt j0 d' →
      WipNormal73z2.fhat nt j = WipNormal73z2.fhat nt j0) :
    WipRelay73.Omega nt c (WipNormal73z2.fhat nt j0) = 0 := by
  classical
  have key : ∀ c'' d'' : Fin 4, (∀ j, nt.s j ≠ 0 →
      WipNormal73z2.fhat nt j c'' = WipNormal73z2.fhat nt j0 c'' →
      WipNormal73z2.fhat nt j d'' = WipNormal73z2.fhat nt j0 d'' →
      WipNormal73z2.fhat nt j = WipNormal73z2.fhat nt j0) →
      ∑ j in Finset.univ.filter (WipNormal73z2.InFib nt (WipNormal73z2.fhat nt j0) c'' d''),
        nt.W c j * |nt.s j| = WipRelay73.Omega nt c (WipNormal73z2.fhat nt j0) := by
    intro c'' d'' hs'
    rw [Finset.sum_filter]
    unfold WipRelay73.Omega
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : WipNormal73z2.InFib nt (WipNormal73z2.fhat nt j0) c'' d'' j
    · rw [if_pos hj, if_pos ⟨hj.1, hs' j hj.1 hj.2.1 hj.2.2⟩]
    · have h' : ¬ (nt.s j ≠ 0 ∧ WipNormal73z2.fhat nt j = WipNormal73z2.fhat nt j0) :=
        fun ⟨h1, h2⟩ => hj ⟨h1, congrFun h2 c'', congrFun h2 d''⟩
      rw [if_neg hj, if_neg h', mul_zero]
  rcases hv with hv | hv
  · rw [← key c' d' hsing]
    exact t_visible nt h hR hnp hab hac had hbc hbd hcd hfree (WipNormal73z2.fhat nt j0) hv
  · rw [← key d' c' (fun j hs h1 h2 => hsing j hs h2 h1)]
    exact t_visible nt h hR hnp hab had hac hbd hbc hcd.symm
      (WipRelay73.freePair_swap34.1 hfree) (WipNormal73z2.fhat nt j0) hv

/-- **No linked classes** (step `b2f`, port of `nolink73`). With `TRoles`, a free cover and no
linked classes, `Ω_c` vanishes on every class. -/
theorem t_nolink (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ) (hcov : WipRelay73.FreeCover net.val.toZ p q r s) (hlink : ∀ (a b c' d' : Fin 4) (j k : Fin 7), (a = p ∨ a = q) → (b = r ∨ b = s) → a ≠ b → a ≠ c' → a ≠ d' → b ≠ c' → b ≠ d' → c' ≠ d' → FreePair net.val.toZ a b c' d' → net.val.toZ.s j ≠ 0 → net.val.toZ.s k ≠ 0 → WipNormal73z2.fhat net.val.toZ j c' = WipNormal73z2.fhat net.val.toZ k c' → WipNormal73z2.fhat net.val.toZ j d' = WipNormal73z2.fhat net.val.toZ k d' → WipNormal73z2.fhat net.val.toZ j = WipNormal73z2.fhat net.val.toZ k) : WipRelay73.CorrZero73 net c := by
  have h : ∀ x, net.val.toZ.eval x = Maximum 4 x := net.val.toZ_eval_of_max net.property
  have hR' := roles_of_troles hR
  intro j0 hs0
  obtain ⟨i, hi⟩ : ∃ i, WipNormal73z2.fhat net.val.toZ j0 i < 0 := by
    by_contra hno
    push_neg at hno
    have h1 := WipNormal73z2.sum_fhat net.val.toZ j0 hs0
    have h2 : 0 ≤ ∑ i, WipNormal73z2.fhat net.val.toZ j0 i :=
      Finset.sum_nonneg fun i _ => hno i
    linarith
  obtain ⟨a, b, c', d', ha, hb, hab, hac, had, hbc, hbd, hcd, hfree, hic⟩ := hcov i
  refine t_kill net.val.toZ h hR' hnp hab hac had hbc hbd hcd hfree ?_
    (fun j hs h1 h2 => hlink a b c' d' j j0 ha hb hab hac had hbc hbd hcd hfree hs hs0 h1 h2)
  rcases hic with e | e
  · rw [e] at hi
    exact Or.inl hi
  · rw [e] at hi
    exact Or.inr hi

/-! ## Step theorem `t_freeCover` -/

/-- Two root rows of cross pairs, the second a multiple of the first, have the same support. -/
lemma cross_eq_of_mul {nt : ZNet 4 7 3} {p q r s : Fin 4} (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) {a b a' b' : Fin 4} (ha : a = p ∨ a = q) (hb : b = r ∨ b = s)
    (ha' : a' = p ∨ a' = q) (hb' : b' = r ∨ b' = s) {x y : Fin 7} (hx : WipRelay73.RootRow nt a b x)
    (hy : WipRelay73.RootRow nt a' b' y) {t : ℝ} (ht : ∀ i, nt.A y i = t * nt.A x i) :
    a = a' ∧ b = b' := by
  constructor
  · by_contra hne
    have h0 : nt.A x a' = 0 :=
      hx.2.2.2 a' (Ne.symm hne) (WipRelay73.cross_ne hpr hps hqr hqs ha' hb)
    have h1 := ht a'
    rw [h0, mul_zero] at h1
    exact hy.2.1 h1
  · by_contra hne
    have h0 : nt.A x b' = 0 :=
      hx.2.2.2 b' (WipRelay73.cross_ne hpr hps hqr hqs ha hb').symm (Ne.symm hne)
    have h1 := ht b'
    rw [h0, mul_zero] at h1
    exact hy.2.2.1 h1

/-- Membership in a four-element zero-sum set. -/
lemma mem_four_of_card {nt : ZNet 4 7 3} {j1 j2 j3 j4 : Fin 7} (h1 : nt.s j1 = 0)
    (h2 : nt.s j2 = 0) (h3 : nt.s j3 = 0) (h4 : nt.s j4 = 0) (h12 : j1 ≠ j2) (h13 : j1 ≠ j3)
    (h14 : j1 ≠ j4) (h23 : j2 ≠ j3) (h24 : j2 ≠ j4) (h34 : j3 ≠ j4)
    (hz : (Finset.univ.filter fun j => nt.s j = 0).card = 4) {x : Fin 7} (hx : nt.s x = 0) :
    x = j1 ∨ x = j2 ∨ x = j3 ∨ x = j4 := by
  have hsub : ({j1, j2, j3, j4} : Finset (Fin 7)) ⊆ Finset.univ.filter fun j => nt.s j = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hj with e | e | e | e <;> rw [e] <;> assumption
  have n1 : j1 ∉ ({j2, j3, j4} : Finset (Fin 7)) := by simp [h12, h13, h14]
  have n2 : j2 ∉ ({j3, j4} : Finset (Fin 7)) := by simp [h23, h24]
  have hcard : ({j1, j2, j3, j4} : Finset (Fin 7)).card = 4 := by
    rw [Finset.card_insert_of_not_mem n1, Finset.card_insert_of_not_mem n2,
      Finset.card_doubleton h34]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hz, hcard])
  have hxm : x ∈ Finset.univ.filter fun j => nt.s j = 0 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx
  rw [← heq] at hxm
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hxm

/-- Uniqueness of the cross root support excludes stars. -/
lemma not_star_of_unique {nt : ZNet 4 7 3} {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (U : ∀ {a b a' b' : Fin 4} {j j' : Fin 7}, (a = p ∨ a = q) → (b = r ∨ b = s) →
      (a' = p ∨ a' = q) → (b' = r ∨ b' = s) → WipRelay73.RootRow nt a b j →
      WipRelay73.RootRow nt a' b' j' → a = a' ∧ b = b') :
    ¬ WipRelay73.Star4 nt p q r s := by
  unfold WipRelay73.Star4
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · obtain ⟨j, hj⟩ := WipRelay73.rootRow_of_not_freePair hpr hpq hps hqr.symm hrs hqs h1
    obtain ⟨j', hj'⟩ := WipRelay73.rootRow_of_not_freePair hps hpq hpr hqs.symm hrs.symm hqr h2
    exact hrs (U (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) hj hj').2
  · obtain ⟨j, hj⟩ := WipRelay73.rootRow_of_not_freePair hqr hpq.symm hqs hpr.symm hrs hps h1
    obtain ⟨j', hj'⟩ := WipRelay73.rootRow_of_not_freePair hqs hpq.symm hqr hps.symm hrs.symm hpr h2
    exact hrs (U (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) hj hj').2
  · obtain ⟨j, hj⟩ := WipRelay73.rootRow_of_not_freePair hpr hpq hps hqr.symm hrs hqs h1
    obtain ⟨j', hj'⟩ := WipRelay73.rootRow_of_not_freePair hqr hpq.symm hqs hpr.symm hrs hps h2
    exact hpq (U (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) hj hj').1
  · obtain ⟨j, hj⟩ := WipRelay73.rootRow_of_not_freePair hps hpq hpr hqs.symm hrs.symm hqr h1
    obtain ⟨j', hj'⟩ := WipRelay73.rootRow_of_not_freePair hqs hpq.symm hqr hps.symm hrs.symm hpr h2
    exact hpq (U (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) hj hj').1

/-- **Free cover** (step `b2f`). At `z = 3`, or at `z = 4` with a proportional zero-sum pair of
nonzero `(p+q)`-sum, every index lies off some free cross pair. -/
theorem t_freeCover (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : TRoles net n m c p q r s) (hz : (Finset.univ.filter fun j => net.val.toZ.s j = 0).card = 3 ∨ ((Finset.univ.filter fun j => net.val.toZ.s j = 0).card = 4 ∧ PairZ net p q)) : WipRelay73.FreeCover net.val.toZ p q r s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, hcomp, -⟩ := hR
  obtain ⟨j0, hs0, -, κ0, hκ0, hA0⟩ :=
    WipRelay73.frame_core net.val.toZ c (net.val.w₃ c) hpq hpr hps hqr hqs hrs hcomp
  obtain ⟨k0, hsk0, -, κ1, hκ1, hA1⟩ :=
    WipRelay73.frame_core net.val.toZ c (-net.val.w₃ c) hrs hpr.symm hqr.symm hps.symm
      hqs.symm hpq (fun x => by rw [neg_mul, hcomp x]; ring)
  have hj0 : WipRelay73.RootRow net.val.toZ p q j0 := WipRelay73.rootRow_of_frame hpq hs0 hκ0 hA0
  have hk0 : WipRelay73.RootRow net.val.toZ r s k0 := WipRelay73.rootRow_of_frame hrs hsk0 hκ1 hA1
  refine WipRelay73.cover_of_not_star hpq hpr hps hqr hqs hrs
    (not_star_of_unique hpq hpr hps hqr hqs hrs ?_)
  intro a b a' b' x y ha hb ha' hb' hx hy
  rcases hz with hz | ⟨hz, hP⟩
  · exact WipRelay73.cross_unique_z3 hpq hpr hps hqr hqs hrs hz hj0 hk0 ha hb ha' hb' hx hy
  · obtain ⟨j, j', hne, hsj, hsj', ⟨t, ht⟩, hpqj⟩ := hP
    have v0p : net.val.toZ.A j0 p = κ0 := by
      rw [hA0, WipRelay73.pairVec_apply, if_pos rfl, if_neg hpq]
      ring
    have v0q : net.val.toZ.A j0 q = -κ0 := by
      rw [hA0, WipRelay73.pairVec_apply, if_neg hpq.symm, if_pos rfl]
      ring
    have v1p : net.val.toZ.A k0 p = 0 := by
      rw [hA1, WipRelay73.pairVec_apply, if_neg hpr, if_neg hps]
      ring
    have v1q : net.val.toZ.A k0 q = 0 := by
      rw [hA1, WipRelay73.pairVec_apply, if_neg hqr, if_neg hqs]
      ring
    have v1r : net.val.toZ.A k0 r = κ1 := by
      rw [hA1, WipRelay73.pairVec_apply, if_pos rfl, if_neg hrs]
      ring
    have h01 : j0 ≠ k0 := by
      intro e
      rw [e, v1p] at v0p
      exact hκ0 v0p.symm
    have h0j : j0 ≠ j := by
      intro e
      rw [← e, v0p, v0q] at hpqj
      exact hpqj (by ring)
    have h1j : k0 ≠ j := by
      intro e
      rw [← e, v1p, v1q] at hpqj
      exact hpqj (by ring)
    have h0j' : j0 ≠ j' := by
      intro e
      rw [← e] at ht
      have tp := ht p
      have tq := ht q
      rw [v0p] at tp
      rw [v0q] at tq
      have htne : t ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at tp
        exact hκ0 tp
      apply hpqj
      have : t * (net.val.toZ.A j p + net.val.toZ.A j q) = 0 := by linarith
      rcases mul_eq_zero.1 this with e' | e'
      · exact (htne e').elim
      · exact e'
    have h1j' : k0 ≠ j' := by
      intro e
      rw [← e] at ht
      have tp := ht p
      have tq := ht q
      have tr := ht r
      rw [v1p] at tp
      rw [v1q] at tq
      rw [v1r] at tr
      have htne : t ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at tr
        exact hκ1 tr
      apply hpqj
      have : t * (net.val.toZ.A j p + net.val.toZ.A j q) = 0 := by linarith
      rcases mul_eq_zero.1 this with e' | e'
      · exact (htne e').elim
      · exact e'
    -- a cross root is neither frame row
    have nf0 : ∀ {a b : Fin 4} {z : Fin 7}, (a = p ∨ a = q) → (b = r ∨ b = s) →
        WipRelay73.RootRow net.val.toZ a b z → z ≠ j0 := by
      intro a b z _ha hb hz' e
      rw [e] at hz'
      have hb0 : net.val.toZ.A j0 b = 0 := by
        rw [hA0, WipRelay73.pairVec_apply,
          if_neg (WipRelay73.cross_ne hpr hps hqr hqs (Or.inl rfl) hb).symm,
          if_neg (WipRelay73.cross_ne hpr hps hqr hqs (Or.inr rfl) hb).symm]
        ring
      exact hz'.2.2.1 hb0
    have nf1 : ∀ {a b : Fin 4} {z : Fin 7}, (a = p ∨ a = q) → (b = r ∨ b = s) →
        WipRelay73.RootRow net.val.toZ a b z → z ≠ k0 := by
      intro a b z ha _hb hz' e
      rw [e] at hz'
      have ha0 : net.val.toZ.A k0 a = 0 := by
        rw [hA1, WipRelay73.pairVec_apply,
          if_neg (WipRelay73.cross_ne hpr hps hqr hqs ha (Or.inl rfl)),
          if_neg (WipRelay73.cross_ne hpr hps hqr hqs ha (Or.inr rfl))]
        ring
      exact hz'.2.1 ha0
    have mem : ∀ {a b : Fin 4} {z : Fin 7}, (a = p ∨ a = q) → (b = r ∨ b = s) →
        WipRelay73.RootRow net.val.toZ a b z → z = j ∨ z = j' := by
      intro a b z ha hb hz'
      rcases mem_four_of_card hs0 hsk0 hsj hsj' h01 h0j h0j' h1j h1j' hne hz hz'.1 with
        e | e | e | e
      · exact (nf0 ha hb hz' e).elim
      · exact (nf1 ha hb hz' e).elim
      · exact Or.inl e
      · exact Or.inr e
    rcases mem ha hb hx with ex | ex <;> rcases mem ha' hb' hy with ey | ey
    · rw [ex] at hx
      rw [ey] at hy
      exact cross_eq_of_mul hpr hps hqr hqs ha hb ha' hb' hx hy (t := 1)
        (fun i => (one_mul _).symm)
    · rw [ex] at hx
      rw [ey] at hy
      exact cross_eq_of_mul hpr hps hqr hqs ha hb ha' hb' hx hy ht
    · rw [ex] at hx
      rw [ey] at hy
      obtain ⟨e1, e2⟩ := cross_eq_of_mul hpr hps hqr hqs ha' hb' ha hb hy hx ht
      exact ⟨e1.symm, e2.symm⟩
    · rw [ex] at hx
      rw [ey] at hy
      exact cross_eq_of_mul hpr hps hqr hqs ha hb ha' hb' hx hy (t := 1)
        (fun i => (one_mul _).symm)

end MaxCaterpillar.Fiber.WipTwoGate73

#print axioms MaxCaterpillar.Fiber.WipTwoGate73.t_preact_zero_cone
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.t_corr_zero_cone
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.t_visible
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.t_kill
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.t_nolink
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.t_freeCover
