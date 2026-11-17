import research.sN.wip_counts.twogate73.C2Slope

/-! # twogate73 / C2Main: the five cases of `twoGate_classify_full` and the main case

Step `b1_classify` (second attempt). Exact `(7,3)` network, `z ∈ {3,4}` zero-sum first rows,
`¬ OneGateEnd`; roles `n, m, c`, far-field identity `max = d_n Gp_n + d_m σ(Gp_m) + d_c σ(Gp_c)`,
frame `j0 = ca (e_p - e_q)`, `k0 = cb (e_r - e_s)`; `A = max(x_p,x_q)`, `B = max(x_r,x_s)`.
Labels `i, i'` for `{p,q}` and `j, j'` for `{r,s}` (`CrossTuple p q r s i j i' j'`); cross walls
`Wa = {x_i' = x_j' ≥ ·}`, `Wc = {x_i = x_j' ≥ ·}`, `Wd = {x_i' = x_j ≥ ·}`.

`twoGate_classify_full` : exactly one of the following row configurations, each with its
far-field data (`WallSlope` records the slope `K` of `d_c Gp_c` across a free cross wall and
the lock alternatives of `m`: `|K| = 1` and `m` unlocked, or `|K| > 1` and `m` locked).

* `MainCase` (`MainRows` or `R0E3`, all of `z = 3`): `d_c Gp_c = Expn κ γ`, `1 ≤ |κ|`,
  `γ = 0` at the vertices of the free cross walls, slope `κ` on every free cross wall; every
  neuron vanishing on the free walls is in this form; and either `|κ| = 1` with
  [`Gp_m ≠ 0` at some generic point of a free wall, or `|d_m| Gp_m = Expn 0 γ'`
  (`m` reads only frame hinges, at root-wall vertices)], or `|κ| > 1` with
  `|d_m| Gp_m = Expn κ' γ'`, `|κ'| = |κ| - 1` (split comparator).
* `E1Case` (rows `x_p-x_q, x_r-x_s, ∝ x_i-x_j, ∝ x_i'-x_j'`, `z = 4`):
  `d_c Gp_c = κ (A-B) + ω₁ hook i j j' + ω₂ hook i' j' j`, slopes `κ+ω₁` on `Wc`, `κ+ω₂` on `Wd`.
* `E2aCase` (`∝ x_i-x_j` and `∝ x_i' + θ x_j - (1+θ) x_j'`, `θ > 0`):
  `d_c Gp_c = κ (A-B) + ω psiA`, slopes `κ, κ, κ+ω` on `Wa, Wc, Wd`.
* `E2bCase` (`∝ x_i-x_j` and `∝ x_i' - θ x_i - (1-θ) x_j'`, `0 < θ < 1`):
  `d_c Gp_c = κ (A-B) + ω psiB`, slopes `κ+(1-θ)ω, κ, κ+(1-θ)ω` on `Wa, Wc, Wd`.
* `E3Case` (`∝ x_i-x_j` and `∝ (x_i-x_j) - ρ (x_i'-x_j')`, `ρ > 0`):
  `d_c Gp_c = κ (A-B) + ω psiC`, slopes on `Wa`: `κ - ρω` where `x_i > x_j`, `κ` where
  `x_i < x_j`; `κ - ρω` on `Wc`, `κ` on `Wd`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (wpt)

variable {h₁ : ℕ}

/-! ## The five cases -/

/-- The main case (`MainRows` or `R0E3`). -/
def MainCase (nt : ZNet 4 h₁ 3) (m c : Fin 3) (p q r s : Fin 4) : Prop :=
  ∃ κ : ℝ, 1 ≤ |κ| ∧
    (∃ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' ∧ FreePair nt a' b' c' d') ∧
    (∀ x, nt.d c * nt.Gp c x = Expn p q r s κ (fun y => nt.d c * nt.Gp c (-unitVec y)) x) ∧
    (∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' → FreePair nt a' b' c' d' →
      nt.Gp c (-unitVec c') = 0 ∧ nt.Gp c (-unitVec d') = 0) ∧
    (∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' → FreePair nt a' b' c' d' →
      WallSlope nt m c a' b' c' d' κ (fun _ => True)) ∧
    (∀ k : Fin 3, nt.Tp k = 0 → HVcl nt p q r s k →
      ∃ κk : ℝ, ∀ x, nt.Gp k x = Expn p q r s κk (fun y => nt.Gp k (-unitVec y)) x) ∧
    ((|κ| = 1 ∧
      ((∃ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' ∧ FreePair nt a' b' c' d' ∧
        ∃ y : Point 4, y a' = y b' ∧ y c' < y a' ∧ y d' < y a' ∧
          (∀ j, nt.s j = 0 → nt.A j ≠ 0 → lin (nt.A j) y ≠ 0) ∧ nt.Gp m y ≠ 0) ∨
       ((∀ x, -nt.d m * nt.Gp m x =
          Expn p q r s 0 (fun y => -nt.d m * nt.Gp m (-unitVec y)) x) ∧
        (∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' → FreePair nt a' b' c' d' →
          nt.Gp m (-unitVec c') = 0 ∧ nt.Gp m (-unitVec d') = 0)))) ∨
     (1 < |κ| ∧ ∃ κ' : ℝ, |κ'| = |κ| - 1 ∧
      (∀ x, -nt.d m * nt.Gp m x =
        Expn p q r s κ' (fun y => -nt.d m * nt.Gp m (-unitVec y)) x) ∧
      (∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' → FreePair nt a' b' c' d' →
        nt.Gp m (-unitVec c') = 0 ∧ nt.Gp m (-unitVec d') = 0)))

/-- Case E1: the four-cycle of root rows. -/
def E1Case (nt : ZNet 4 h₁ 3) (m c : Fin 3) (p q r s : Fin 4) : Prop :=
  ∃ (i j i' j' : Fin 4) (ja jb : Fin h₁), E1Rows nt p q r s i j i' j' ja jb ∧
    (Finset.univ.filter fun u => nt.s u = 0).card = 4 ∧
    (∃ κ ω1 ω2 : ℝ,
      (∀ x, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) +
        ω1 * hook i j j' x + ω2 * hook i' j' j x) ∧
      1 ≤ |κ + ω1| ∧ 1 ≤ |κ + ω2| ∧
      WallSlope nt m c i j' i' j (κ + ω1) (fun _ => True) ∧
      WallSlope nt m c i' j i j' (κ + ω2) (fun _ => True)) ∧
    (∀ k : Fin 3, nt.Tp k = 0 → HVcl nt p q r s k → ∃ κ ω1 ω2 : ℝ, ∀ x,
      nt.Gp k x = κ * (max (x p) (x q) - max (x r) (x s)) +
        ω1 * hook i j j' x + ω2 * hook i' j' j x)

/-- Case E2a: a cross root and a row crossing only the root wall, `θ > 0`. -/
def E2aCase (nt : ZNet 4 h₁ 3) (m c : Fin 3) (p q r s : Fin 4) : Prop :=
  ∃ (i j i' j' : Fin 4) (ja jb : Fin h₁) (θ : ℝ), E2aRows nt p q r s i j i' j' ja jb θ ∧
    (Finset.univ.filter fun u => nt.s u = 0).card = 4 ∧
    (∃ κ ω : ℝ,
      (∀ x, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) +
        ω * psiA i' j j' θ x) ∧
      1 ≤ |κ| ∧ 1 ≤ |κ + ω| ∧
      WallSlope nt m c i' j' i j κ (fun _ => True) ∧
      WallSlope nt m c i j' i' j κ (fun _ => True) ∧
      WallSlope nt m c i' j i j' (κ + ω) (fun _ => True)) ∧
    (∀ k : Fin 3, nt.Tp k = 0 → HVcl nt p q r s k → ∃ κ ω : ℝ, ∀ x,
      nt.Gp k x = κ * (max (x p) (x q) - max (x r) (x s)) + ω * psiA i' j j' θ x)

/-- Case E2b: a cross root and a row crossing only the root wall, `0 < θ < 1`. -/
def E2bCase (nt : ZNet 4 h₁ 3) (m c : Fin 3) (p q r s : Fin 4) : Prop :=
  ∃ (i j i' j' : Fin 4) (ja jb : Fin h₁) (θ : ℝ), E2bRows nt p q r s i j i' j' ja jb θ ∧
    (Finset.univ.filter fun u => nt.s u = 0).card = 4 ∧
    (∃ κ ω : ℝ,
      (∀ x, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) +
        ω * psiB i i' j j' θ x) ∧
      1 ≤ |κ| ∧ 1 ≤ |κ + (1 - θ) * ω| ∧
      WallSlope nt m c i' j' i j (κ + (1 - θ) * ω) (fun _ => True) ∧
      WallSlope nt m c i j' i' j κ (fun _ => True) ∧
      WallSlope nt m c i' j i j' (κ + (1 - θ) * ω) (fun _ => True)) ∧
    (∀ k : Fin 3, nt.Tp k = 0 → HVcl nt p q r s k → ∃ κ ω : ℝ, ∀ x,
      nt.Gp k x = κ * (max (x p) (x q) - max (x r) (x s)) + ω * psiB i i' j j' θ x)

/-- Case E3: a cross root and the row `(e_i - e_j) - ρ (e_i' - e_j')`, `ρ > 0`. -/
def E3Case (nt : ZNet 4 h₁ 3) (m c : Fin 3) (p q r s : Fin 4) : Prop :=
  ∃ (i j i' j' : Fin 4) (ja jb : Fin h₁) (ρ : ℝ), E3Rows nt p q r s i j i' j' ja jb ρ ∧
    (Finset.univ.filter fun u => nt.s u = 0).card = 4 ∧
    (∃ κ ω : ℝ,
      (∀ x, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) +
        ω * psiC i i' j j' ρ x) ∧
      1 ≤ |κ| ∧ 1 ≤ |κ - ρ * ω| ∧
      WallSlope nt m c i' j' i j (κ - ρ * ω) (fun y => y j < y i) ∧
      WallSlope nt m c i' j' i j κ (fun y => y i < y j) ∧
      WallSlope nt m c i j' i' j (κ - ρ * ω) (fun _ => True) ∧
      WallSlope nt m c i' j i j' κ (fun _ => True)) ∧
    (∀ k : Fin 3, nt.Tp k = 0 → HVcl nt p q r s k → ∃ κ ω : ℝ, ∀ x,
      nt.Gp k x = κ * (max (x p) (x q) - max (x r) (x s)) + ω * psiC i i' j j' ρ x)

/-! ## The main case -/

theorem main_case (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hR : Roles nt n m c) {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {j0 k0 : Fin h₁} {ca cb : ℝ} (hjk : j0 ≠ k0)
    (hca : 0 < ca) (hcb : 0 < cb)
    (hj0 : ∀ i, nt.A j0 i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0))
    (hk0 : ∀ i, nt.A k0 i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0))
    (hz : (Finset.univ.filter fun j => nt.s j = 0).card ≤ 4) (hvc : HVcl nt p q r s c)
    (hcase : MainRows nt p q r s ∨ R0E3 nt p q r s) : MainCase nt m c p q r s := by
  obtain ⟨hnm, hnc, hmc, hTn, hTm, hTc, hdm, hdc⟩ := hR
  have hcov := WipNormal73z2.R1S73.cover4 p q r s hpq hpr hps hqr hqs hrs
  have hFF := frameForm_main nt hpq hpr hps hqr hqs hrs hjk hj0 hk0 hz hcase
  have h01 : ¬ FreePair nt p q r s :=
    pairRow_not_free _ hpq hpr.symm hqr.symm hps.symm hqs.symm hca hj0
  have h23 : ¬ FreePair nt r s p q := pairRow_not_free _ hrs hpr hps hqr hqs hcb hk0
  have hγc : ∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' →
      FreePair nt a' b' c' d' → nt.Gp c (-unitVec c') = 0 ∧ nt.Gp c (-unitVec d') = 0 :=
    fun c' d' a' b' hct hf => vertex_zero hpq hpr hps hqr hqs hrs hcov hvc hct hf
  obtain ⟨κc, hκc⟩ := frame_expansion nt c hTc hpq hpr hps hqr hqs hrs hcov
    (hFF c (hvo_of_hvcl hpq hpr hps hqr hqs hrs hcov hvc))
  have hg : ∀ x, nt.d c * nt.Gp c x = Expn p q r s (nt.d c * κc)
      (fun y => nt.d c * nt.Gp c (-unitVec y)) x := by
    intro x
    unfold Expn
    rw [hκc x]
    ring
  have hslope : ∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' →
      FreePair nt a' b' c' d' → WallSlope nt m c a' b' c' d' (nt.d c * κc) (fun _ => True) := by
    intro c' d' a' b' hct hf
    obtain ⟨hab, hac, had, hbc, hbd, hcd, -⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
    have hγ := hγc c' d' a' b' hct hf
    refine wallSlope_of nt h ⟨hnm, hnc, hmc, hTn, hTm, hTc, hdm, hdc⟩ hab hac had hbc hbd hcd
      fun y hy hyc hyd _ => ⟨1, one_pos, fun ε hε _ => ?_⟩
    rw [hg, expn_near_wall hct _ _ (by simp only [hγ.1, mul_zero]) (by simp only [hγ.2, mul_zero]) _
      (by rw [sh_self, sh_ne _ hac.symm]; linarith)
      (by rw [sh_ne _ had.symm, sh_ne _ hab.symm]; linarith), sh_self, sh_ne _ hab.symm, hy]
    ring
  obtain ⟨c1, d1, a1, b1, hct1, hfree1⟩ := exists_free_cross nt hpq hpr hps hqr hqs hrs hcov hz h01 h23
  obtain ⟨hab1, hac1, had1, hbc1, hbd1, hcd1, hcov1⟩ :=
    crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct1
  obtain ⟨lam, hl0, -, hgen1⟩ := exists_generic_wpt nt hab1 hac1 had1 hbc1 hbd1 hcd1 hcov1 hfree1
    (show (0 : ℝ) < 1 by norm_num)
  have hy1 : wpt c1 d1 lam a1 = wpt c1 d1 lam b1 := by
    rw [wpt_at_other hac1 had1, wpt_at_other hbc1 hbd1]
  have hy1c : wpt c1 d1 lam c1 < wpt c1 d1 lam a1 := by
    rw [wpt_at_c hcd1, wpt_at_other hac1 had1]
    linarith
  have hy1d : wpt c1 d1 lam d1 < wpt c1 d1 lam a1 := by
    rw [wpt_at_d hcd1, wpt_at_other hac1 had1]
    norm_num
  have hκ1 : 1 ≤ |nt.d c * κc| :=
    one_le_of_wallSlope (hslope c1 d1 a1 b1 hct1 hfree1) hy1 hy1c hy1d trivial hgen1
  have hall : ∀ k : Fin 3, nt.Tp k = 0 → HVcl nt p q r s k →
      ∃ κk : ℝ, ∀ x, nt.Gp k x = Expn p q r s κk (fun y => nt.Gp k (-unitVec y)) x := by
    intro k hTk hvk
    obtain ⟨κk, hk⟩ := frame_expansion nt k hTk hpq hpr hps hqr hqs hrs hcov
      (hFF k (hvo_of_hvcl hpq hpr hps hqr hqs hrs hcov hvk))
    exact ⟨κk, fun x => by rw [hk x]; rfl⟩
  refine ⟨nt.d c * κc, hκ1, ⟨c1, d1, a1, b1, hct1, hfree1⟩, hg, hγc, hslope, hall, ?_⟩
  have hvm_of : (∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' → FreePair nt a' b' c' d' →
      ∀ y : Point 4, y a' = y b' → y c' < y a' → y d' < y a' →
      (∀ j, nt.s j = 0 → nt.A j ≠ 0 → lin (nt.A j) y ≠ 0) → nt.Gp m y = 0) →
      ∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' → FreePair nt a' b' c' d' →
        (∀ t, 0 ≤ t → nt.Gp m (wpt c' d' t) = 0) ∧ (∀ t, 0 ≤ t → nt.Gp m (wpt d' c' t) = 0) := by
    intro hgvm c' d' a' b' hct hf
    obtain ⟨hab, hac, had, hbc, hbd, hcd, hcv⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
    have hf' : FreePair nt a' b' d' c' := fun j hs e1 e2 => hf j hs e2 e1
    have hcv' : ∀ i : Fin 4, i = a' ∨ i = b' ∨ i = d' ∨ i = c' := fun i => by
      rcases hcv i with h | h | h | h <;> simp [h]
    constructor
    · exact vanish_closed_of_generic nt m hab hac had hbc hbd hcd hcv hf
        fun lam hl hgy => hgvm c' d' a' b' hct hf _
          (by rw [wpt_at_other hac had, wpt_at_other hbc hbd])
          (by rw [wpt_at_c hcd, wpt_at_other hac had]; linarith)
          (by rw [wpt_at_d hcd, wpt_at_other hac had]; norm_num) hgy
    · exact vanish_closed_of_generic nt m hab had hac hbd hbc hcd.symm hcv' hf'
        fun lam hl hgy => hgvm c' d' a' b' hct hf _
          (by rw [wpt_at_other had hac, wpt_at_other hbd hbc])
          (by rw [wpt_at_d hcd.symm, wpt_at_other had hac]; norm_num)
          (by rw [wpt_at_c hcd.symm, wpt_at_other had hac]; linarith) hgy
  have hmform : (∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' →
      FreePair nt a' b' c' d' →
        (∀ t, 0 ≤ t → nt.Gp m (wpt c' d' t) = 0) ∧ (∀ t, 0 ≤ t → nt.Gp m (wpt d' c' t) = 0)) →
      ∃ κm : ℝ, (∀ x, -nt.d m * nt.Gp m x = Expn p q r s (-nt.d m * κm)
          (fun y => -nt.d m * nt.Gp m (-unitVec y)) x) ∧
        (∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' → FreePair nt a' b' c' d' →
          nt.Gp m (-unitVec c') = 0 ∧ nt.Gp m (-unitVec d') = 0) := by
    intro hvm
    have hvanm : HVo nt p q r s m := fun c' d' a' b' hct hf t ht => (hvm c' d' a' b' hct hf).1 t ht.le
    obtain ⟨κm, hκm⟩ := frame_expansion nt m hTm hpq hpr hps hqr hqs hrs hcov (hFF m hvanm)
    refine ⟨κm, fun x => ?_, fun c' d' a' b' hct hf => ⟨?_, ?_⟩⟩
    · unfold Expn
      rw [hκm x]
      ring
    · rw [← wpt_zero d' c']
      exact (hvm c' d' a' b' hct hf).2 0 le_rfl
    · rw [← wpt_zero c' d']
      exact (hvm c' d' a' b' hct hf).1 0 le_rfl
  rcases eq_or_lt_of_le hκ1 with h1 | h1
  · left
    refine ⟨h1.symm, ?_⟩
    by_cases hex : ∃ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' ∧
        FreePair nt a' b' c' d' ∧ ∃ y : Point 4, y a' = y b' ∧ y c' < y a' ∧ y d' < y a' ∧
          (∀ j, nt.s j = 0 → nt.A j ≠ 0 → lin (nt.A j) y ≠ 0) ∧ nt.Gp m y ≠ 0
    · exact Or.inl hex
    · right
      have hgvm : ∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' →
          FreePair nt a' b' c' d' → ∀ y : Point 4, y a' = y b' → y c' < y a' → y d' < y a' →
          (∀ j, nt.s j = 0 → nt.A j ≠ 0 → lin (nt.A j) y ≠ 0) → nt.Gp m y = 0 := by
        intro c' d' a' b' hct hf y hy hyc hyd hgy
        by_contra hne
        exact hex ⟨c', d', a', b', hct, hf, y, hy, hyc, hyd, hgy, hne⟩
      obtain ⟨κm, hh, hγm⟩ := hmform (hvm_of hgvm)
      have hγ1 := hγm c1 d1 a1 b1 hct1 hfree1
      have hz1 : -nt.d m * κm = 0 := by
        rcases ((hslope c1 d1 a1 b1 hct1 hfree1) _ hy1 hy1c hy1d trivial hgen1).2 with
          ⟨-, hm1 | hm1⟩ | ⟨h2, -⟩
        · exact absurd (hgvm c1 d1 a1 b1 hct1 hfree1 _ hy1 hy1c hy1d hgen1) hm1
        · exact (kappa_at_wall hct1 hab1 hac1 had1 (Φ := fun x => -nt.d m * nt.Gp m x)
            (γ := fun y => -nt.d m * nt.Gp m (-unitVec y)) (by simp only [hγ1.1, mul_zero])
            (by simp only [hγ1.2, mul_zero]) hh hy1 hy1c hy1d (K := 0)
            (hm1.mono fun x hx => by
              show -nt.d m * nt.Gp m x = 0 * (x a1 - x b1)
              rw [hx]
              ring)).symm
        · linarith
      exact ⟨fun x => by rw [hh x, hz1], hγm⟩
  · right
    refine ⟨h1, ?_⟩
    have hgvm : ∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' →
        FreePair nt a' b' c' d' → ∀ y : Point 4, y a' = y b' → y c' < y a' → y d' < y a' →
        (∀ j, nt.s j = 0 → nt.A j ≠ 0 → lin (nt.A j) y ≠ 0) → nt.Gp m y = 0 := by
      intro c' d' a' b' hct hf y hy hyc hyd hgy
      rcases ((hslope c' d' a' b' hct hf) y hy hyc hyd trivial hgy).2 with
        ⟨h3, -⟩ | ⟨-, k', -, hk', -⟩
      · linarith
      · rw [hk'.self_of_nhds, hy, sub_self, mul_zero]
    obtain ⟨κm, hh, hγm⟩ := hmform (hvm_of hgvm)
    refine ⟨-nt.d m * κm, ?_, hh, hγm⟩
    have hγ1 := hγm c1 d1 a1 b1 hct1 hfree1
    rcases ((hslope c1 d1 a1 b1 hct1 hfree1) _ hy1 hy1c hy1d trivial hgen1).2 with
      ⟨h3, -⟩ | ⟨-, k', -, hk', hsum⟩
    · linarith
    · have hkm : -nt.d m * k' = -nt.d m * κm :=
        kappa_at_wall hct1 hab1 hac1 had1 (Φ := fun x => -nt.d m * nt.Gp m x)
          (γ := fun y => -nt.d m * nt.Gp m (-unitVec y)) (by simp only [hγ1.1, mul_zero])
          (by simp only [hγ1.2, mul_zero]) hh hy1 hy1c hy1d
          (hk'.mono fun x hx => by
            show -nt.d m * nt.Gp m x = -nt.d m * k' * (x a1 - x b1)
            rw [hx]
            ring)
      rw [← hkm, abs_mul, abs_of_pos (neg_pos.2 hdm)]
      linarith

end MaxCaterpillar.Fiber.WipTwoGate73
