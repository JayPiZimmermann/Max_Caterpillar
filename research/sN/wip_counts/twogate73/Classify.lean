import research.sN.wip_counts.twogate73.Wall
import research.sN.wip_counts.twogate73.roots.Count4

/-! # twogate73 / Classify: the far fields of a genuine two-gate `+∞` end (step `b1_classify`)

Exact `(7,3)` network with `z ∈ {3,4}` zero-sum first rows and `¬ OneGateEnd`; roles
`n, m, c` and the far-field identity `max = d_n Gp_n + d_m σ(Gp_m) + d_c σ(Gp_c)` from
`twoGate_setup`; a frame `{p,q}, {r,s}` of root rows `j0 = ca (e_p - e_q)`,
`k0 = cb (e_r - e_s)` from the archived matching-roots theorem (ported to `roots/`).
Write `A = max(x_p,x_q)`, `B = max(x_r,x_s)` and
`Expn p q r s κ γ = κ (A - B) + γ_q σ(x_p-x_q) + γ_p σ(x_q-x_p) + γ_s σ(x_r-x_s) + γ_r σ(x_s-x_r)`.

`twoGate_classify`: either the zero-sum rows violate `MainRows` (an explicit row
condition: a zero-sum row that is not proportional to a frame row crosses no free cross wall,
or two non-proportional such rows cross free cross walls only at common zeros), or

* `d_c Gp_c = Expn κ γ` with `γ_y = d_c Gp_c(-e_y)`, `|κ| ≥ 1`, and `γ_y = 0` at both vertices
  of every free cross wall (so `γ ≠ 0` only at a vertex both of whose cross walls are roots);
* either `|κ| = 1`, or `|κ| > 1` and the negative neuron is locked to the same frame:
  `|d_m| Gp_m = Expn κ' γ'` with `|κ'| = |κ| - 1`, `γ'_y = |d_m| Gp_m(-e_y)`, `γ' = 0` at the
  vertices of the free cross walls.

When every cross wall is free (in particular whenever no zero-sum row is a cross root),
`γ = γ' = 0`: `d_c Gp_c = κ (A - B)` and, for `|κ| > 1`, `|d_m| Gp_m = κ' (A - B)`,
`|κ'| = |κ| - 1` (the split comparator family).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (pick_pos pick_zero pick_neg wpt)

variable {h₁ h₂ : ℕ}

lemma pairRow_sum {a : Point 4} {lam : ℝ} {u w : Fin 4}
    (h : ∀ i, a i = lam * (if i = u then 1 else 0) - lam * (if i = w then 1 else 0)) :
    ∑ i, a i = 0 := by
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, sub_self]

lemma pairRow_not_free (nt : ZNet 4 h₁ h₂) {j : Fin h₁} {lam : ℝ} {u w c d : Fin 4}
    (huw : u ≠ w) (hcu : c ≠ u) (hcw : c ≠ w) (hdu : d ≠ u) (hdw : d ≠ w) (hlam : 0 < lam)
    (h : ∀ i, nt.A j i = lam * (if i = u then 1 else 0) - lam * (if i = w then 1 else 0)) :
    ¬ FreePair nt u w c d := by
  intro hf
  have hs : nt.s j = 0 := pairRow_sum h
  have e := hf j hs (pv_other h hcu hcw) (pv_other h hdu hdw)
  rw [h u, h w, if_pos rfl, if_neg huw, if_neg huw.symm, if_pos rfl] at e
  linarith

/-- **Classification of the far fields of a genuine two-gate `+∞` end** (`z ∈ {3,4}`). -/
theorem twoGate_classify (net : ExactFiber 4 7 3)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3 ∨
      (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 4)
    (h2 : ¬ OneGateEnd net) :
    ∃ n m c : Fin 3, n ≠ m ∧ n ≠ c ∧ m ≠ c ∧
      0 < net.val.toZ.Tp n ∧ 0 < net.val.w₃ n ∧ net.val.w₃ m < 0 ∧ 0 < net.val.w₃ c ∧
      net.val.toZ.Tp m = 0 ∧ net.val.toZ.Tp c = 0 ∧
      (∃ x : Point 4, net.val.toZ.Gp m x < 0) ∧ (∃ x : Point 4, 0 < net.val.toZ.Gp m x) ∧
      (∀ x : Point 4, Maximum 4 x = net.val.w₃ n * net.val.toZ.Gp n x +
        net.val.w₃ m * relu (net.val.toZ.Gp m x) + net.val.w₃ c * relu (net.val.toZ.Gp c x)) ∧
      ∃ (p q r s : Fin 4) (j0 k0 : Fin 7) (ca cb : ℝ),
        p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧ j0 ≠ k0 ∧ 0 < ca ∧ 0 < cb ∧
        (∀ i, net.val.W₁ j0 i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0)) ∧
        (∀ i, net.val.W₁ k0 i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0)) ∧
        (¬ MainRows net.val.toZ p q r s ∨
          ∃ κ : ℝ, 1 ≤ |κ| ∧
            (∃ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' ∧
              FreePair net.val.toZ a' b' c' d') ∧
            (∀ x : Point 4, net.val.w₃ c * net.val.toZ.Gp c x =
              Expn p q r s κ (fun y => net.val.w₃ c * net.val.toZ.Gp c (-unitVec y)) x) ∧
            (∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' →
              FreePair net.val.toZ a' b' c' d' →
              net.val.toZ.Gp c (-unitVec c') = 0 ∧ net.val.toZ.Gp c (-unitVec d') = 0) ∧
            (|κ| = 1 ∨ (1 < |κ| ∧ ∃ κ' : ℝ, |κ'| = |κ| - 1 ∧
              (∀ x : Point 4, -net.val.w₃ m * net.val.toZ.Gp m x =
                Expn p q r s κ' (fun y => -net.val.w₃ m * net.val.toZ.Gp m (-unitVec y)) x) ∧
              (∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' →
                FreePair net.val.toZ a' b' c' d' →
                net.val.toZ.Gp m (-unitVec c') = 0 ∧ net.val.toZ.Gp m (-unitVec d') = 0)))) := by
  have hnet := exactFiber_eval net
  have hzZ := net.val.toZ_eval_of_max hnet
  obtain ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, -, hdm, hTc, hdc, hTm, hneg, hpos, hid, hW, -⟩ :=
    twoGate_setup net h2
  have hz4 : (Finset.univ.filter fun j : Fin 7 => (∑ i, net.val.W₁ j i) = 0).card ≤ 4 := by
    rcases hz with h | h <;> rw [h] <;> norm_num
  obtain ⟨j0, k0, p, q, r, s, ca, cb, hjk, hpq, hrs, hpr, hps, hqr, hqs, hca, hcb, hj0, hk0⟩ :=
    R1R.max4_7_3_matching_roots_of_le_four net.val hnet hz4
  refine ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hdm, hdc, hTm, hTc, hneg, hpos, hid,
    p, q, r, s, j0, k0, ca, cb, hpq, hpr, hps, hqr, hqs, hrs, hjk, hca, hcb, hj0, hk0, ?_⟩
  by_cases hmain : MainRows net.val.toZ p q r s
  swap
  · exact Or.inl hmain
  right
  have hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s :=
    WipNormal73z2.R1S73.cover4 p q r s hpq hpr hps hqr hqs hrs
  have hz4' : (Finset.univ.filter fun j => net.val.toZ.s j = 0).card ≤ 4 := hz4
  have hj0' : ∀ i, net.val.toZ.A j0 i =
      ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0) := hj0
  have hk0' : ∀ i, net.val.toZ.A k0 i =
      cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0) := hk0
  have hs0 : net.val.toZ.s j0 = 0 := pairRow_sum hj0'
  have hs1 : net.val.toZ.s k0 = 0 := pairRow_sum hk0'
  have hF0 : FM p q r s (net.val.toZ.A j0) := ⟨ca, Or.inl hj0'⟩
  have hF1 : FM p q r s (net.val.toZ.A k0) := ⟨cb, Or.inr hk0'⟩
  have h01 : ¬ FreePair net.val.toZ p q r s :=
    pairRow_not_free _ hpq hpr.symm hqr.symm hps.symm hqs.symm hca hj0'
  have h23 : ¬ FreePair net.val.toZ r s p q :=
    pairRow_not_free _ hrs hpr hps hqr hqs hcb hk0'
  -- `Gp_c` vanishes on the free cross walls
  have hvanc : ∀ c' d' a' b', CrossTuple p q r s c' d' a' b' → FreePair net.val.toZ a' b' c' d' →
      ∀ t, 0 < t → net.val.toZ.Gp c (wpt c' d' t) = 0 := by
    intro c' d' a' b' hct hf t ht
    obtain ⟨hab, hac, had, hbc, hbd, hcd, -⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
    exact hW a' b' c' d' hab hac had hbc hbd hcd hf _
      (by rw [wpt_at_other hac had, wpt_at_other hbc hbd])
      (by rw [wpt_at_c hcd, wpt_at_other hac had]; linarith)
      (by rw [wpt_at_d hcd, wpt_at_other hac had]; norm_num)
  have hγc : ∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' →
      FreePair net.val.toZ a' b' c' d' →
      net.val.toZ.Gp c (-unitVec c') = 0 ∧ net.val.toZ.Gp c (-unitVec d') = 0 := by
    intro c' d' a' b' hct hf
    obtain ⟨hab, hac, had, hbc, hbd, hcd, -⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
    constructor
    · rw [← wpt_zero d' c']
      exact hW a' b' c' d' hab hac had hbc hbd hcd hf _
        (by rw [wpt_at_other had hac, wpt_at_other hbd hbc])
        (by rw [wpt_at_d hcd.symm, wpt_at_other had hac]; norm_num)
        (by rw [wpt_at_c hcd.symm, wpt_at_other had hac]; norm_num)
    · rw [← wpt_zero c' d']
      exact hW a' b' c' d' hab hac had hbc hbd hcd hf _
        (by rw [wpt_at_other hac had, wpt_at_other hbc hbd])
        (by rw [wpt_at_c hcd, wpt_at_other hac had]; norm_num)
        (by rw [wpt_at_d hcd, wpt_at_other hac had]; norm_num)
  -- frame form of `d_c Gp_c`
  have hFc := frameForm_of_main hpr hps hqr hqs net.val.toZ c hvanc hmain hjk hs0 hs1 hF0 hF1 hz4'
  obtain ⟨κc, hκc⟩ := frame_expansion net.val.toZ c hTc hpq hpr hps hqr hqs hrs hcov hFc
  have hg : ∀ x, net.val.w₃ c * net.val.toZ.Gp c x = Expn p q r s (net.val.w₃ c * κc)
      (fun y => net.val.w₃ c * net.val.toZ.Gp c (-unitVec y)) x := by
    intro x
    unfold Expn
    rw [hκc x]
    ring
  -- slopes at the free cross walls
  have hslope : ∀ c' d' a' b', CrossTuple p q r s c' d' a' b' → FreePair net.val.toZ a' b' c' d' →
      ∀ y : Point 4, y a' = y b' → y c' < y a' → y d' < y a' →
      (∀ j, net.val.toZ.s j = 0 → net.val.toZ.A j ≠ 0 → lin (net.val.toZ.A j) y ≠ 0) →
      ∃ k : ℝ, net.val.w₃ c * k = net.val.w₃ c * κc ∧
        ((net.val.toZ.Gp m y ≠ 0 ∧ net.val.w₃ c * |k| = 1) ∨
          ∃ k' : ℝ, (∀ᶠ x in 𝓝 y, net.val.toZ.Gp m x = k' * (x a' - x b')) ∧
            net.val.w₃ c * |k| + net.val.w₃ m * |k'| = 1) := by
    intro c' d' a' b' hct hf y hy hyc hyd hgy
    obtain ⟨hab, hac, had, hbc, hbd, hcd, -⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
    obtain ⟨-, k, hk, hcase⟩ := wall_locked' net.val.toZ hzZ hnm hnc hmc hTn hTm hTc hdm hdc
      a' b' c' d' hab hac had hbc hbd hcd y hy hyc hyd hgy
    have hγ := hγc c' d' a' b' hct hf
    have hkk : net.val.w₃ c * k = net.val.w₃ c * κc :=
      kappa_at_wall hct hab hac had (Φ := fun x => net.val.w₃ c * net.val.toZ.Gp c x)
        (γ := fun y => net.val.w₃ c * net.val.toZ.Gp c (-unitVec y))
        (by simp only [hγ.1, mul_zero]) (by simp only [hγ.2, mul_zero]) hg hy hyc hyd
        (hk.mono fun x hx => by
          show net.val.w₃ c * net.val.toZ.Gp c x = net.val.w₃ c * k * (x a' - x b')
          rw [hx]
          ring)
    exact ⟨k, hkk, hcase⟩
  obtain ⟨c1, d1, a1, b1, hct1, hfree1⟩ :=
    exists_free_cross net.val.toZ hpq hpr hps hqr hqs hrs hcov hz4' h01 h23
  obtain ⟨hab1, hac1, had1, hbc1, hbd1, hcd1, hcov1⟩ :=
    crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct1
  obtain ⟨lam, hlam, hlamB⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_not_mem_finset
    (Finset.univ.image (fun j : Fin 7 => -net.val.toZ.A j d1 / net.val.toZ.A j c1))
  have hlam' : (0 : ℝ) < lam := hlam
  have hgen1 := generic_wall_point net.val.toZ hab1 hac1 had1 hbc1 hbd1 hcd1 hcov1 hfree1 hlamB
  obtain ⟨k, hkk, hcase⟩ := hslope c1 d1 a1 b1 hct1 hfree1 (wpt c1 d1 lam)
    (by rw [wpt_at_other hac1 had1, wpt_at_other hbc1 hbd1])
    (by rw [wpt_at_c hcd1, wpt_at_other hac1 had1]; linarith)
    (by rw [wpt_at_d hcd1, wpt_at_other hac1 had1]; norm_num) hgen1
  have habsκ : |net.val.w₃ c * κc| = net.val.w₃ c * |k| := by
    rw [← hkk, abs_mul, abs_of_pos hdc]
  have hκ1 : 1 ≤ |net.val.w₃ c * κc| := by
    rcases hcase with ⟨-, h1⟩ | ⟨k', -, h1⟩
    · rw [habsκ]
      exact h1.ge
    · rw [habsκ]
      nlinarith [abs_nonneg k']
  refine ⟨net.val.w₃ c * κc, hκ1, ⟨c1, d1, a1, b1, hct1, hfree1⟩, hg, hγc, ?_⟩
  rcases eq_or_lt_of_le hκ1 with h1 | h1
  · exact Or.inl h1.symm
  right
  refine ⟨h1, ?_⟩
  -- `|κ| > 1`: the negative neuron vanishes at the generic points of the free cross walls
  have hgvm : ∀ c' d' a' b', CrossTuple p q r s c' d' a' b' → FreePair net.val.toZ a' b' c' d' →
      ∀ y : Point 4, y a' = y b' → y c' < y a' → y d' < y a' →
      (∀ j, net.val.toZ.s j = 0 → net.val.toZ.A j ≠ 0 → lin (net.val.toZ.A j) y ≠ 0) →
      net.val.toZ.Gp m y = 0 := by
    intro c' d' a' b' hct hf y hy hyc hyd hgy
    obtain ⟨k2, hkk2, hcase2⟩ := hslope c' d' a' b' hct hf y hy hyc hyd hgy
    rcases hcase2 with ⟨-, h3⟩ | ⟨k3, hk3, -⟩
    · exfalso
      have : |net.val.w₃ c * κc| = 1 := by rw [← hkk2, abs_mul, abs_of_pos hdc]; exact h3
      linarith
    · rw [hk3.self_of_nhds, hy, sub_self, mul_zero]
  have hvm : ∀ c' d' a' b', CrossTuple p q r s c' d' a' b' → FreePair net.val.toZ a' b' c' d' →
      (∀ t, 0 ≤ t → net.val.toZ.Gp m (wpt c' d' t) = 0) ∧
        (∀ t, 0 ≤ t → net.val.toZ.Gp m (wpt d' c' t) = 0) := by
    intro c' d' a' b' hct hf
    obtain ⟨hab, hac, had, hbc, hbd, hcd, hcv⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
    have hf' : FreePair net.val.toZ a' b' d' c' := fun j hs e1 e2 => hf j hs e2 e1
    have hcv' : ∀ i : Fin 4, i = a' ∨ i = b' ∨ i = d' ∨ i = c' := fun i => by
      rcases hcv i with h | h | h | h <;> simp [h]
    constructor
    · exact vanish_closed_of_generic net.val.toZ m hab hac had hbc hbd hcd hcv hf
        fun lam hl hgy => hgvm c' d' a' b' hct hf _
          (by rw [wpt_at_other hac had, wpt_at_other hbc hbd])
          (by rw [wpt_at_c hcd, wpt_at_other hac had]; linarith)
          (by rw [wpt_at_d hcd, wpt_at_other hac had]; norm_num) hgy
    · exact vanish_closed_of_generic net.val.toZ m hab had hac hbd hbc hcd.symm hcv' hf'
        fun lam hl hgy => hgvm c' d' a' b' hct hf _
          (by rw [wpt_at_other had hac, wpt_at_other hbd hbc])
          (by rw [wpt_at_d hcd.symm, wpt_at_other had hac]; norm_num)
          (by rw [wpt_at_c hcd.symm, wpt_at_other had hac]; linarith) hgy
  have hvanm : ∀ c' d' a' b', CrossTuple p q r s c' d' a' b' → FreePair net.val.toZ a' b' c' d' →
      ∀ t, 0 < t → net.val.toZ.Gp m (wpt c' d' t) = 0 :=
    fun c' d' a' b' hct hf t ht => (hvm c' d' a' b' hct hf).1 t ht.le
  have hγm : ∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' →
      FreePair net.val.toZ a' b' c' d' →
      net.val.toZ.Gp m (-unitVec c') = 0 ∧ net.val.toZ.Gp m (-unitVec d') = 0 := by
    intro c' d' a' b' hct hf
    constructor
    · rw [← wpt_zero d' c']
      exact (hvm c' d' a' b' hct hf).2 0 le_rfl
    · rw [← wpt_zero c' d']
      exact (hvm c' d' a' b' hct hf).1 0 le_rfl
  have hFm := frameForm_of_main hpr hps hqr hqs net.val.toZ m hvanm hmain hjk hs0 hs1 hF0 hF1 hz4'
  obtain ⟨κm, hκm⟩ := frame_expansion net.val.toZ m hTm hpq hpr hps hqr hqs hrs hcov hFm
  have hh : ∀ x, -net.val.w₃ m * net.val.toZ.Gp m x = Expn p q r s (-net.val.w₃ m * κm)
      (fun y => -net.val.w₃ m * net.val.toZ.Gp m (-unitVec y)) x := by
    intro x
    unfold Expn
    rw [hκm x]
    ring
  refine ⟨-net.val.w₃ m * κm, ?_, hh, hγm⟩
  rcases hcase with ⟨-, h3⟩ | ⟨k', hk', hsum⟩
  · exfalso
    rw [habsκ, h3] at h1
    exact lt_irrefl 1 h1
  have hγ1 := hγm c1 d1 a1 b1 hct1 hfree1
  have hkm : -net.val.w₃ m * k' = -net.val.w₃ m * κm :=
    kappa_at_wall hct1 hab1 hac1 had1 (Φ := fun x => -net.val.w₃ m * net.val.toZ.Gp m x)
      (γ := fun y => -net.val.w₃ m * net.val.toZ.Gp m (-unitVec y))
      (by simp only [hγ1.1, mul_zero]) (by simp only [hγ1.2, mul_zero]) hh
      (by rw [wpt_at_other hac1 had1, wpt_at_other hbc1 hbd1])
      (by rw [wpt_at_c hcd1, wpt_at_other hac1 had1]; linarith)
      (by rw [wpt_at_d hcd1, wpt_at_other hac1 had1]; norm_num)
      (hk'.mono fun x hx => by
        show -net.val.w₃ m * net.val.toZ.Gp m x = -net.val.w₃ m * k' * (x a1 - x b1)
        rw [hx]
        ring)
  rw [← hkm, abs_mul, abs_of_pos (neg_pos.2 hdm), habsκ]
  linarith

end MaxCaterpillar.Fiber.WipTwoGate73
