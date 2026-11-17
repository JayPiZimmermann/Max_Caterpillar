import research.sN.wip_counts.twogate73.C2Exc

/-! # twogate73 / C2Slope: slopes of `d_c Gp_c` across the free cross walls and the lock of `m`

* `Roles nt n m c` : `n, m, c` distinct, `Tp n > 0`, `Tp m = Tp c = 0`, `d_m < 0 < d_c`.
* `WallSlope nt m c a' b' c' d' K P` : at every generic point `y` (with `P y`) of the open wall
  `y_a' = y_b' > y_c', y_d'`, near `y` `d_c Gp_c = K (x_a' - x_b')`, and either `|K| = 1`
  and `m` does not lock (`Gp_m(y) ≠ 0`, or `Gp_m ≡ 0` near `y`), or `|K| > 1` and `m` is
  locked: `Gp_m = k' (x_a' - x_b')` near `y`, `k' ≠ 0`, `|K| + d_m |k'| = 1`.
* `wallSlope_of` : `WallSlope` from `wall_locked'` and the value of `d_c Gp_c` at
  `y + ε e_a'` for small `ε > 0`.
* `ws_piece` : the same for `d_c Gp_c = κ (A - B) + Ψ`.
* `one_le_on` : `1 ≤ |K|` once the wall piece contains a generic point.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (wpt)

variable {h₁ : ℕ}

/-- The three roles of the second hidden layer with a two-gate `+∞` end. -/
def Roles (nt : ZNet 4 h₁ 3) (n m c : Fin 3) : Prop :=
  n ≠ m ∧ n ≠ c ∧ m ≠ c ∧ 0 < nt.Tp n ∧ nt.Tp m = 0 ∧ nt.Tp c = 0 ∧ nt.d m < 0 ∧ 0 < nt.d c

/-- Slope `K` of `d_c Gp_c` across a free cross wall, and the lock alternatives of `m`. -/
def WallSlope (nt : ZNet 4 h₁ 3) (m c : Fin 3) (a' b' c' d' : Fin 4) (K : ℝ)
    (P : Point 4 → Prop) : Prop :=
  ∀ y : Point 4, y a' = y b' → y c' < y a' → y d' < y a' → P y →
    (∀ j, nt.s j = 0 → nt.A j ≠ 0 → lin (nt.A j) y ≠ 0) →
    (∀ᶠ x in 𝓝 y, nt.d c * nt.Gp c x = K * (x a' - x b')) ∧
    ((|K| = 1 ∧ (nt.Gp m y ≠ 0 ∨ ∀ᶠ x in 𝓝 y, nt.Gp m x = 0)) ∨
      (1 < |K| ∧ ∃ k' : ℝ, k' ≠ 0 ∧ (∀ᶠ x in 𝓝 y, nt.Gp m x = k' * (x a' - x b')) ∧
        |K| + nt.d m * |k'| = 1))

lemma ev_shift {y : Point 4} {Q : Point 4 → Prop} (h : ∀ᶠ x in 𝓝 y, Q x) (a : Fin 4) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Q (y + ε • unitVec a) := by
  have hc : Continuous fun ε : ℝ => y + ε • (unitVec a : Point 4) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto (fun ε : ℝ => y + ε • (unitVec a : Point 4)) (𝓝[>] 0) (𝓝 y) := by
    have := hc.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ht.eventually h

theorem wallSlope_of (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hR : Roles nt n m c) {a' b' c' d' : Fin 4} (hab : a' ≠ b') (hac : a' ≠ c') (had : a' ≠ d')
    (hbc : b' ≠ c') (hbd : b' ≠ d') (hcd : c' ≠ d') {K : ℝ} {P : Point 4 → Prop}
    (hK : ∀ y : Point 4, y a' = y b' → y c' < y a' → y d' < y a' → P y →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ →
        nt.d c * nt.Gp c (y + ε • unitVec a') = K * ε) :
    WallSlope nt m c a' b' c' d' K P := by
  obtain ⟨hnm, hnc, hmc, hTn, hTm, hTc, hdm, hdc⟩ := hR
  intro y hy hyc hyd hP hgen
  obtain ⟨-, k, hk, hcase⟩ := wall_locked' nt h hnm hnc hmc hTn hTm hTc hdm hdc a' b' c' d'
    hab hac had hbc hbd hcd y hy hyc hyd hgen
  obtain ⟨δ, hδ, hε⟩ := hK y hy hyc hyd hP
  have hδev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ := nhdsWithin_le_nhds (gt_mem_nhds hδ)
  have hKk : K = nt.d c * k := by
    obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := (((ev_shift hk a').and hδev).and self_mem_nhdsWithin).exists
    have h3' : (0 : ℝ) < ε := h3
    have e1 := hε ε h3' h2
    rw [h1, sh_self, sh_ne _ hab.symm, hy] at e1
    have e2 : (nt.d c * k - K) * ε = 0 := by linear_combination e1
    rcases mul_eq_zero.1 e2 with h0 | h0
    · linarith
    · exact absurd h0 h3'.ne'
  have habs : |K| = nt.d c * |k| := by rw [hKk, abs_mul, abs_of_pos hdc]
  refine ⟨hk.mono fun x hx => by rw [hx, hKk]; ring, ?_⟩
  rcases hcase with ⟨hgm, h1⟩ | ⟨k', hk', h1⟩
  · exact Or.inl ⟨by rw [habs]; exact h1, Or.inl hgm⟩
  · by_cases hk0 : k' = 0
    · refine Or.inl ⟨?_, Or.inr (hk'.mono fun x hx => by rw [hx, hk0, zero_mul])⟩
      rw [hk0, abs_zero, mul_zero, add_zero] at h1
      rw [habs]
      exact h1
    · refine Or.inr ⟨?_, k', hk0, hk', by rw [habs]; exact h1⟩
      have h4 : nt.d m * |k'| < 0 := mul_neg_of_neg_of_pos hdm (abs_pos.2 hk0)
      rw [habs]
      linarith

lemma one_le_of_wallSlope {nt : ZNet 4 h₁ 3} {m c : Fin 3} {a' b' c' d' : Fin 4} {K : ℝ}
    {P : Point 4 → Prop} (hW : WallSlope nt m c a' b' c' d' K P) {y : Point 4}
    (hy : y a' = y b') (hyc : y c' < y a') (hyd : y d' < y a') (hP : P y)
    (hgen : ∀ j, nt.s j = 0 → nt.A j ≠ 0 → lin (nt.A j) y ≠ 0) : 1 ≤ |K| := by
  rcases (hW y hy hyc hyd hP hgen).2 with ⟨h, -⟩ | ⟨h, -⟩
  · exact h.ge
  · exact h.le

lemma exists_generic_wpt (nt : ZNet 4 h₁ 3) {a' b' c' d' : Fin 4} (hab : a' ≠ b')
    (hac : a' ≠ c') (had : a' ≠ d') (hbc : b' ≠ c') (hbd : b' ≠ d') (hcd : c' ≠ d')
    (hcov : ∀ i : Fin 4, i = a' ∨ i = b' ∨ i = c' ∨ i = d') (hfree : FreePair nt a' b' c' d')
    {lo hi : ℝ} (hlh : lo < hi) :
    ∃ lam : ℝ, lo < lam ∧ lam < hi ∧
      ∀ j, nt.s j = 0 → nt.A j ≠ 0 → lin (nt.A j) (wpt c' d' lam) ≠ 0 := by
  obtain ⟨lam, ⟨h1, h2⟩, hB⟩ := (Set.Ioo_infinite hlh).exists_not_mem_finset
    (Finset.univ.image (fun j : Fin h₁ => -nt.A j d' / nt.A j c'))
  exact ⟨lam, h1, h2, generic_wall_point nt hab hac had hbc hbd hcd hcov hfree hB⟩

/-- `1 ≤ |K|` once the wall piece `{P}` contains the points `wpt c' d' λ`, `lo < λ < hi`. -/
lemma one_le_on (nt : ZNet 4 h₁ 3) {m c : Fin 3} {a' b' c' d' : Fin 4} (hab : a' ≠ b')
    (hac : a' ≠ c') (had : a' ≠ d') (hbc : b' ≠ c') (hbd : b' ≠ d') (hcd : c' ≠ d')
    (hcov : ∀ i : Fin 4, i = a' ∨ i = b' ∨ i = c' ∨ i = d') (hfree : FreePair nt a' b' c' d')
    {K : ℝ} {P : Point 4 → Prop} (hW : WallSlope nt m c a' b' c' d' K P) {lo hi : ℝ}
    (hlo : 0 ≤ lo) (hlh : lo < hi) (hP : ∀ lam, lo < lam → lam < hi → P (wpt c' d' lam)) :
    1 ≤ |K| := by
  obtain ⟨lam, h1, h2, hg⟩ := exists_generic_wpt nt hab hac had hbc hbd hcd hcov hfree hlh
  have hl : 0 < lam := lt_of_le_of_lt hlo h1
  exact one_le_of_wallSlope hW (by rw [wpt_at_other hac had, wpt_at_other hbc hbd])
    (by rw [wpt_at_c hcd, wpt_at_other hac had]; linarith)
    (by rw [wpt_at_d hcd, wpt_at_other hac had]; norm_num) (hP lam h1 h2) hg

/-- `A - B` grows with slope one across a cross wall. -/
lemma AB_shift {p q r s c' d' a' b' : Fin 4} (hct : CrossTuple p q r s c' d' a' b')
    (hab : a' ≠ b') (hac : a' ≠ c') (had : a' ≠ d') {y : Point 4} (hy : y a' = y b')
    (hyc : y c' ≤ y a') (hyd : y d' ≤ y a') {ε : ℝ} (hε : 0 ≤ ε) :
    max ((y + ε • unitVec a') p) ((y + ε • unitVec a') q) -
      max ((y + ε • unitVec a') r) ((y + ε • unitVec a') s) = ε := by
  have e := expn_near_wall hct 1 (fun _ => 0) rfl rfl (y + ε • unitVec a')
    (by rw [sh_self, sh_ne _ hac.symm]; linarith)
    (by rw [sh_ne _ had.symm, sh_ne _ hab.symm]; linarith)
  simp only [Expn, zero_mul, add_zero, one_mul] at e
  rw [sh_self, sh_ne _ hab.symm, hy] at e
  linarith

/-- `WallSlope` for `d_c Gp_c = κ (A - B) + Ψ` with `Ψ(y + ε e_a') = s ε` for small `ε`. -/
theorem ws_piece (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hR : Roles nt n m c) {p q r s c' d' a' b' : Fin 4} (hct : CrossTuple p q r s c' d' a' b')
    (hab : a' ≠ b') (hac : a' ≠ c') (had : a' ≠ d') (hbc : b' ≠ c') (hbd : b' ≠ d')
    (hcd : c' ≠ d') {κ : ℝ} {Ψ : Point 4 → ℝ}
    (hform : ∀ x, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) + Ψ x)
    {sl : ℝ} {P : Point 4 → Prop}
    (hΨ : ∀ y : Point 4, y a' = y b' → y c' < y a' → y d' < y a' → P y →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → Ψ (y + ε • unitVec a') = sl * ε) :
    WallSlope nt m c a' b' c' d' (κ + sl) P := by
  refine wallSlope_of nt h hR hab hac had hbc hbd hcd fun y hy hyc hyd hP => ?_
  obtain ⟨δ, hδ, hε⟩ := hΨ y hy hyc hyd hP
  refine ⟨δ, hδ, fun ε h1 h2 => ?_⟩
  rw [hform, AB_shift hct hab hac had hy hyc.le hyd.le h1.le, hε ε h1 h2]
  ring

end MaxCaterpillar.Fiber.WipTwoGate73
