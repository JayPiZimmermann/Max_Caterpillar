import research.sN.wip_counts.relay73.Roles
import research.sN.wip_counts.normal73z2.Code
import research.sN.wip_counts.normal73z2.arch.FarField

/-! # relay73 / Frame: frame rows, star roots and free covers (step `a4b`)

Fix a role tuple `Roles73 net n m c p q r s`, so `d_c Gp_c = A - B` with `A = max(x_p,x_q)`,
`B = max(x_r,x_s)`.

* `frame_core` (any first width): if `d_k Gp_k = max(x_a,x_b) - max(x_c',x_d')` for four distinct
  inputs, then `k` has a zero-sum row `κ (e_a - e_b)`, `κ ≠ 0`, with nonzero weight. Proof (crease
  argument): `Gp_k = L_k·x + Σ_{s_j = 0} W_kj σ(A_j·x)` (`Gp_split`). At `y = wpt c' d' λ`
  (`y_a = y_b = 0`) the right side has second difference `2ε` along `e_a - e_b`. If no zero-sum
  row of `k` is a multiple of `e_a - e_b`, then for `λ` outside a finite set every nonzero
  zero-sum row of `k` is nonzero at `y` (`generic_of_not_mem`), so the hinge sum is affine near
  `y` (`relu_second_diff_zero`) and the second difference of `Gp_k` vanishes.
* `frame73` (step theorem, first part): the comparator neuron `c` has frame rows
  `κ (e_p - e_q)` and `κ' (e_r - e_s)` with nonzero weights.
* `freePair_swap12`, `freePair_swap34`: symmetry of `FreePair` in its first two and in its last
  two arguments.
* `RootRow nt a b j`: `j` is a zero-sum row supported exactly on `{a, b}`; `rootRow_of_frame`,
  `rootRow_of_not_freePair` (a non-free pair has a root row), `RootRow.ne` (rows with different
  supports are different), `four_le_card`.
* `cross_unique_z3`: with three zero-sum rows, two of them the frame rows, at most one cross pair
  `(a, b)`, `a ∈ {p,q}`, `b ∈ {r,s}`, has a root row.
* `Star4`, `FreeCover` (verbatim from the step text); `cover_of_not_star`: `¬ Star4` gives a free
  cover (for each index `i` the two cross pairs avoiding `i` share the partner of `i`, so both
  non-free is a star).
* `cover_z3`, `roots_z3`, `cover_z4` (step theorems).

The hypothesis `NoProp` of the step theorems is not used (a non-free pair yields a row with
different entries, which is nonzero); `cover_z4` uses neither `NoProp` nor `z = 4`.

Test (`ex4_frame_test`): for `ex4` and the matching `0 1 | 2 3` (the comparator `c` reads
`σ(x₀-x₁) - σ(x₂-x₃) + σ(x₁-x₃) - σ(x₃-x₁)`), the only non-free cross pair is `(1, 3)`
(rows `±(x₁-x₃)`), `¬ Star4` and `FreeCover` hold, and rows `0`, `1` are the frame rows of `c`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipRelay73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (wpt generic_of_not_mem cover4 sum4)

variable {h₁ h₂ : ℕ}

/-! ## Coordinates on the wall points -/

lemma lin_wpt73 (a : Point 4) (c d : Fin 4) (t : ℝ) : lin a (wpt c d t) = -(t * a c) - a d := by
  unfold wpt
  rw [lin_add_right, lin_smul_right, lin_smul_right, lin_unitVec, lin_unitVec]
  ring

lemma wpt73_other {c d i : Fin 4} (hc : i ≠ c) (hd : i ≠ d) (t : ℝ) : wpt c d t i = 0 := by
  show (-t) * (unitVec c : Point 4) i + (-1) * (unitVec d : Point 4) i = 0
  rw [unitVec_apply, unitVec_apply, if_neg hc, if_neg hd]
  ring

lemma pairVec_add_apply (y : Point 4) (ε : ℝ) (a b i : Fin 4) :
    (y + ε • (unitVec a - unitVec b)) i =
      y i + ε * ((if i = a then 1 else 0) - (if i = b then 1 else 0)) := rfl

lemma pairVec_sub_apply (y : Point 4) (ε : ℝ) (a b i : Fin 4) :
    (y - ε • (unitVec a - unitVec b)) i =
      y i - ε * ((if i = a then 1 else 0) - (if i = b then 1 else 0)) := rfl

lemma pairVec_apply (κ : ℝ) (a b i : Fin 4) :
    (κ • (unitVec a - unitVec b) : Point 4) i =
      κ * ((if i = a then 1 else 0) - (if i = b then 1 else 0)) := rfl

/-! ## The crease argument -/

/-- **Frame row of a comparator neuron.** If `d_k Gp_k = max(x_a,x_b) - max(x_c',x_d')` for four
distinct inputs, then some zero-sum row of `k` with nonzero weight is a nonzero multiple of
`e_a - e_b`. -/
theorem frame_core (nt : ZNet 4 h₁ 3) (k : Fin 3) (dk : ℝ) {a b c' d' : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d') (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (hG : ∀ x, dk * nt.Gp k x = max (x a) (x b) - max (x c') (x d')) :
    ∃ j, nt.s j = 0 ∧ nt.W k j ≠ 0 ∧ ∃ κ : ℝ, κ ≠ 0 ∧ nt.A j = κ • (unitVec a - unitVec b) := by
  by_contra hno
  push_neg at hno
  have hcov := cover4 a b c' d' hab hac had hbc hbd hcd
  obtain ⟨lam, -, hlam⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_not_mem_finset
    (Finset.univ.image (fun j : Fin h₁ => -nt.A j d' / nt.A j c'))
  obtain ⟨y, hy⟩ : ∃ y : Point 4, y = wpt c' d' lam := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Point 4, v = unitVec a - unitVec b := ⟨_, rfl⟩
  -- genericity: every nonzero zero-sum row of `k` is nonzero at `y`
  have hgen : ∀ j, nt.s j = 0 → nt.W k j ≠ 0 → nt.A j ≠ 0 → lin (nt.A j) y ≠ 0 := by
    intro j hs hW hA h0
    rw [hy, lin_wpt73] at h0
    obtain ⟨hc0, hd0⟩ := generic_of_not_mem nt c' d' lam hlam j (by linarith)
    have h4 := sum4 a b c' d' hab hac had hbc hbd hcd (nt.A j)
    have hs' : ∑ i, nt.A j i = 0 := hs
    have hka : nt.A j a ≠ 0 := by
      intro ha0
      apply hA
      funext i
      rcases hcov i with h | h | h | h <;> rw [h]
      · exact ha0
      · show nt.A j b = 0
        linarith
      · exact hc0
      · exact hd0
    apply hno j hs hW (nt.A j a) hka
    funext i
    rw [pairVec_apply]
    rcases hcov i with h | h | h | h <;> rw [h]
    · rw [if_pos rfl, if_neg hab]
      ring
    · rw [if_neg hab.symm, if_pos rfl]
      linarith
    · rw [if_neg hac.symm, if_neg hbc.symm, hc0]
      ring
    · rw [if_neg had.symm, if_neg hbd.symm, hd0]
      ring
  -- near `y` along `v`, every hinge of `k` is affine
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ j, zeroW nt k j = 0 ∨
      |ε * lin (nt.A j) v| < |lin (nt.A j) y| ∨
      (lin (nt.A j) y = 0 ∧ ε * lin (nt.A j) v = 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hz : zeroW nt k j = 0
    · exact Filter.eventually_of_forall fun _ => Or.inl hz
    · have hs : nt.s j = 0 := by
        by_contra h
        apply hz
        unfold zeroW
        rw [if_neg h]
      have hW : nt.W k j ≠ 0 := by
        intro h
        apply hz
        unfold zeroW
        rw [if_pos hs, h]
      by_cases hA : nt.A j = 0
      · refine Filter.eventually_of_forall fun ε => Or.inr (Or.inr ⟨?_, ?_⟩)
        · rw [hA, lin_zero_left]
        · rw [hA, lin_zero_left, mul_zero]
      · have hpos : 0 < |lin (nt.A j) y| := abs_pos.2 (hgen j hs hW hA)
        have hc : Continuous fun ε : ℝ => |ε * lin (nt.A j) v| :=
          (continuous_id.mul continuous_const).abs
        have ht := hc.tendsto 0
        simp only [zero_mul, abs_zero] at ht
        exact (ht.eventually (gt_mem_nhds hpos)).mono fun ε h => Or.inr (Or.inl h)
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hεpos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and hpos).exists
  -- the second difference of `Gp_k` vanishes
  have hsd : nt.Gp k (y + ε • v) + nt.Gp k (y - ε • v) = 2 * nt.Gp k y := by
    have hj : ∀ j, zeroW nt k j * relu (lin (nt.A j) (y + ε • v)) +
        zeroW nt k j * relu (lin (nt.A j) (y - ε • v)) =
        2 * (zeroW nt k j * relu (lin (nt.A j) y)) := by
      intro j
      rw [lin_add_right, lin_sub_right, lin_smul_right]
      rcases hε j with h | h | h
      · rw [h]
        ring
      · rw [← mul_add, WipNormal73z2.C73.relu_second_diff_zero (Or.inl h)]
        ring
      · rw [← mul_add, WipNormal73z2.C73.relu_second_diff_zero (Or.inr h)]
        ring
    have hsum : WipZ5.hs nt.A (zeroW nt k) (y + ε • v) +
        WipZ5.hs nt.A (zeroW nt k) (y - ε • v) = 2 * WipZ5.hs nt.A (zeroW nt k) y := by
      unfold WipZ5.hs
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hj j
    have hlin : lin (linPart nt k) (y + ε • v) + lin (linPart nt k) (y - ε • v) =
        2 * lin (linPart nt k) y := by
      rw [lin_add_right, lin_sub_right]
      ring
    rw [Gp_split nt k (y + ε • v), Gp_split nt k (y - ε • v), Gp_split nt k y]
    linarith
  -- the second difference of the comparator is `2ε`
  have hya : y a = 0 := by
    rw [hy]
    exact wpt73_other hac had lam
  have hyb : y b = 0 := by
    rw [hy]
    exact wpt73_other hbc hbd lam
  have p1a : (y + ε • v) a = ε := by
    rw [hv, pairVec_add_apply, if_pos rfl, if_neg hab, hya]
    ring
  have p1b : (y + ε • v) b = -ε := by
    rw [hv, pairVec_add_apply, if_neg hab.symm, if_pos rfl, hyb]
    ring
  have p1c : (y + ε • v) c' = y c' := by
    rw [hv, pairVec_add_apply, if_neg hac.symm, if_neg hbc.symm]
    ring
  have p1d : (y + ε • v) d' = y d' := by
    rw [hv, pairVec_add_apply, if_neg had.symm, if_neg hbd.symm]
    ring
  have p2a : (y - ε • v) a = -ε := by
    rw [hv, pairVec_sub_apply, if_pos rfl, if_neg hab, hya]
    ring
  have p2b : (y - ε • v) b = ε := by
    rw [hv, pairVec_sub_apply, if_neg hab.symm, if_pos rfl, hyb]
    ring
  have p2c : (y - ε • v) c' = y c' := by
    rw [hv, pairVec_sub_apply, if_neg hac.symm, if_neg hbc.symm]
    ring
  have p2d : (y - ε • v) d' = y d' := by
    rw [hv, pairVec_sub_apply, if_neg had.symm, if_neg hbd.symm]
    ring
  have e1 := hG (y + ε • v)
  have e2 := hG (y - ε • v)
  have e3 := hG y
  rw [p1a, p1b, p1c, p1d, max_eq_left (by linarith : -ε ≤ ε)] at e1
  rw [p2a, p2b, p2c, p2d, max_eq_right (by linarith : -ε ≤ ε)] at e2
  rw [hya, hyb, max_self] at e3
  have e4 : dk * nt.Gp k (y + ε • v) + dk * nt.Gp k (y - ε • v) = 2 * (dk * nt.Gp k y) := by
    rw [← mul_add, hsd]
    ring
  linarith

/-- **Frame rows** (step `a4b`, first part). The comparator neuron `c` of a role tuple has a
zero-sum row `κ (e_p - e_q)` and a zero-sum row `κ' (e_r - e_s)`, both with nonzero weight. -/
theorem frame73 {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) :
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

/-! ## Free pairs and root rows -/

lemma freePair_swap12 {nt : ZNet 4 h₁ h₂} {a b c' d' : Fin 4} :
    WipNormal73z2.C73.FreePair nt a b c' d' ↔ WipNormal73z2.C73.FreePair nt b a c' d' :=
  ⟨fun h j hs hc hd => (h j hs hc hd).symm, fun h j hs hc hd => (h j hs hc hd).symm⟩

lemma freePair_swap34 {nt : ZNet 4 h₁ h₂} {a b c' d' : Fin 4} :
    WipNormal73z2.C73.FreePair nt a b c' d' ↔ WipNormal73z2.C73.FreePair nt a b d' c' :=
  ⟨fun h j hs hc hd => h j hs hd hc, fun h j hs hc hd => h j hs hd hc⟩

/-- `j` is a zero-sum row supported exactly on `{a, b}`. -/
def RootRow (nt : ZNet 4 h₁ h₂) (a b : Fin 4) (j : Fin h₁) : Prop :=
  nt.s j = 0 ∧ nt.A j a ≠ 0 ∧ nt.A j b ≠ 0 ∧ ∀ i, i ≠ a → i ≠ b → nt.A j i = 0

lemma rootRow_of_frame {nt : ZNet 4 h₁ h₂} {a b : Fin 4} (hab : a ≠ b) {j : Fin h₁}
    (hs : nt.s j = 0) {κ : ℝ} (hκ : κ ≠ 0) (hA : nt.A j = κ • (unitVec a - unitVec b)) :
    RootRow nt a b j := by
  refine ⟨hs, ?_, ?_, fun i hia hib => ?_⟩
  · rw [hA, pairVec_apply, if_pos rfl, if_neg hab]
    simpa using hκ
  · rw [hA, pairVec_apply, if_neg hab.symm, if_pos rfl]
    simpa using hκ
  · rw [hA, pairVec_apply, if_neg hia, if_neg hib]
    ring

lemma rootRow_of_not_freePair {nt : ZNet 4 h₁ h₂} {a b c' d' : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d') (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (h : ¬ WipNormal73z2.C73.FreePair nt a b c' d') : ∃ j, RootRow nt a b j := by
  unfold WipNormal73z2.C73.FreePair at h
  push_neg at h
  obtain ⟨j, hs, hc, hd, hne⟩ := h
  have h4 := sum4 a b c' d' hab hac had hbc hbd hcd (nt.A j)
  have hs' : ∑ i, nt.A j i = 0 := hs
  refine ⟨j, hs, fun h0 => hne (by linarith), fun h0 => hne (by linarith), fun i hia hib => ?_⟩
  rcases cover4 a b c' d' hab hac had hbc hbd hcd i with h | h | h | h
  · exact absurd h hia
  · exact absurd h hib
  · rw [h]
    exact hc
  · rw [h]
    exact hd

/-- Root rows with different supports are different rows. -/
lemma RootRow.ne {nt : ZNet 4 h₁ h₂} {a b a' b' : Fin 4} {j j' : Fin h₁}
    (hj : RootRow nt a b j) (hj' : RootRow nt a' b' j') (x : Fin 4) (hxa : x ≠ a) (hxb : x ≠ b)
    (hx : x = a' ∨ x = b') : j ≠ j' := by
  intro hjj
  have h0 := hj.2.2.2 x hxa hxb
  rw [hjj] at h0
  rcases hx with h | h
  · rw [h] at h0
    exact hj'.2.1 h0
  · rw [h] at h0
    exact hj'.2.2.1 h0

lemma four_le_card {nt : ZNet 4 h₁ h₂} {j1 j2 j3 j4 : Fin h₁} (h1 : nt.s j1 = 0)
    (h2 : nt.s j2 = 0) (h3 : nt.s j3 = 0) (h4 : nt.s j4 = 0) (h12 : j1 ≠ j2) (h13 : j1 ≠ j3)
    (h14 : j1 ≠ j4) (h23 : j2 ≠ j3) (h24 : j2 ≠ j4) (h34 : j3 ≠ j4) :
    4 ≤ (Finset.univ.filter fun j => nt.s j = 0).card := by
  have hsub : ({j1, j2, j3, j4} : Finset (Fin h₁)) ⊆ Finset.univ.filter fun j => nt.s j = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hj with h | h | h | h <;> rw [h] <;> assumption
  have n1 : j1 ∉ ({j2, j3, j4} : Finset (Fin h₁)) := by simp [h12, h13, h14]
  have n2 : j2 ∉ ({j3, j4} : Finset (Fin h₁)) := by simp [h23, h24]
  have hcard : ({j1, j2, j3, j4} : Finset (Fin h₁)).card = 4 := by
    rw [Finset.card_insert_of_not_mem n1, Finset.card_insert_of_not_mem n2,
      Finset.card_doubleton h34]
  have hle := Finset.card_le_of_subset hsub
  rw [hcard] at hle
  exact hle

/-! ## At most one cross root when `z = 3` -/

lemma cross_ne {p q r s a b : Fin 4} (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
    (ha : a = p ∨ a = q) (hb : b = r ∨ b = s) : a ≠ b := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> assumption

/-- **At most one cross root** when there are three zero-sum rows, two of them root rows of the
frame pairs `{p,q}` and `{r,s}`. -/
theorem cross_unique_z3 {nt : ZNet 4 h₁ h₂} {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hz : (Finset.univ.filter fun j => nt.s j = 0).card = 3)
    {j1 j2 : Fin h₁} (hj1 : RootRow nt p q j1) (hj2 : RootRow nt r s j2)
    {a b a' b' : Fin 4} (ha : a = p ∨ a = q) (hb : b = r ∨ b = s) (ha' : a' = p ∨ a' = q)
    (hb' : b' = r ∨ b' = s) {j j' : Fin h₁} (hj : RootRow nt a b j) (hj' : RootRow nt a' b' j') :
    a = a' ∧ b = b' := by
  by_contra hne
  have cne := @cross_ne p q r s
  -- a cross root differs from the frame rows
  have hF1 : ∀ {a b : Fin 4} {j : Fin h₁}, (a = p ∨ a = q) → (b = r ∨ b = s) →
      RootRow nt a b j → j ≠ j1 := by
    intro a b j ha hb hj
    rcases ha with ha | ha
    · refine hj.ne hj1 q ?_ (cne hpr hps hqr hqs (Or.inr rfl) hb) (Or.inr rfl)
      rw [ha]
      exact hpq.symm
    · refine hj.ne hj1 p ?_ (cne hpr hps hqr hqs (Or.inl rfl) hb) (Or.inl rfl)
      rw [ha]
      exact hpq
  have hF2 : ∀ {a b : Fin 4} {j : Fin h₁}, (a = p ∨ a = q) → (b = r ∨ b = s) →
      RootRow nt a b j → j ≠ j2 := by
    intro a b j ha hb hj
    rcases hb with hb | hb
    · refine hj.ne hj2 s (cne hpr hps hqr hqs ha (Or.inr rfl)).symm ?_ (Or.inr rfl)
      rw [hb]
      exact hrs.symm
    · refine hj.ne hj2 r (cne hpr hps hqr hqs ha (Or.inl rfl)).symm ?_ (Or.inl rfl)
      rw [hb]
      exact hrs
  have hjj' : j ≠ j' := by
    by_cases haa : a = a'
    · have hbb : b ≠ b' := fun h => hne ⟨haa, h⟩
      exact hj.ne hj' b' (cne hpr hps hqr hqs ha hb').symm hbb.symm (Or.inr rfl)
    · exact hj.ne hj' a' (Ne.symm haa) (cne hpr hps hqr hqs ha' hb) (Or.inl rfl)
  have h12 : j1 ≠ j2 := hj1.ne hj2 r hpr.symm hqr.symm (Or.inl rfl)
  have h4 := four_le_card hj.1 hj'.1 hj1.1 hj2.1 hjj' (hF1 ha hb hj) (hF2 ha hb hj)
    (hF1 ha' hb' hj') (hF2 ha' hb' hj') h12
  rw [hz] at h4
  norm_num at h4

/-! ## Stars and free covers -/

/-- Two non-free cross pairs sharing an endpoint (a "star"). -/
def Star4 (nt : ZNet 4 7 3) (p q r s : Fin 4) : Prop :=
  (¬ WipNormal73z2.C73.FreePair nt p r q s ∧ ¬ WipNormal73z2.C73.FreePair nt p s q r) ∨
  (¬ WipNormal73z2.C73.FreePair nt q r p s ∧ ¬ WipNormal73z2.C73.FreePair nt q s p r) ∨
  (¬ WipNormal73z2.C73.FreePair nt p r q s ∧ ¬ WipNormal73z2.C73.FreePair nt q r p s) ∨
  (¬ WipNormal73z2.C73.FreePair nt p s q r ∧ ¬ WipNormal73z2.C73.FreePair nt q s p r)

/-- Every index lies off some free cross pair. -/
def FreeCover (nt : ZNet 4 7 3) (p q r s : Fin 4) : Prop :=
  ∀ i : Fin 4, ∃ a b c' d' : Fin 4, (a = p ∨ a = q) ∧ (b = r ∨ b = s) ∧ a ≠ b ∧ a ≠ c' ∧ a ≠ d' ∧ b ≠ c' ∧ b ≠ d' ∧ c' ≠ d' ∧
    WipNormal73z2.C73.FreePair nt a b c' d' ∧ (i = c' ∨ i = d')

/-- **No star gives a free cover.** -/
theorem cover_of_not_star {nt : ZNet 4 7 3} {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (h : ¬ Star4 nt p q r s) :
    FreeCover nt p q r s := by
  unfold Star4 at h
  intro i
  rcases cover4 p q r s hpq hpr hps hqr hqs hrs i with hi | hi | hi | hi
  · by_cases h1 : WipNormal73z2.C73.FreePair nt q r p s
    · exact ⟨q, r, p, s, Or.inr rfl, Or.inl rfl, hqr, hpq.symm, hqs, hpr.symm, hrs, hps, h1,
        Or.inl hi⟩
    · by_cases h2 : WipNormal73z2.C73.FreePair nt q s p r
      · exact ⟨q, s, p, r, Or.inr rfl, Or.inr rfl, hqs, hpq.symm, hqr, hps.symm, hrs.symm, hpr,
          h2, Or.inl hi⟩
      · exact (h (Or.inr (Or.inl ⟨h1, h2⟩))).elim
  · by_cases h1 : WipNormal73z2.C73.FreePair nt p r q s
    · exact ⟨p, r, q, s, Or.inl rfl, Or.inl rfl, hpr, hpq, hps, hqr.symm, hrs, hqs, h1,
        Or.inl hi⟩
    · by_cases h2 : WipNormal73z2.C73.FreePair nt p s q r
      · exact ⟨p, s, q, r, Or.inl rfl, Or.inr rfl, hps, hpq, hpr, hqs.symm, hrs.symm, hqr, h2,
          Or.inl hi⟩
      · exact (h (Or.inl ⟨h1, h2⟩)).elim
  · by_cases h1 : WipNormal73z2.C73.FreePair nt p s q r
    · exact ⟨p, s, q, r, Or.inl rfl, Or.inr rfl, hps, hpq, hpr, hqs.symm, hrs.symm, hqr, h1,
        Or.inr hi⟩
    · by_cases h2 : WipNormal73z2.C73.FreePair nt q s p r
      · exact ⟨q, s, p, r, Or.inr rfl, Or.inr rfl, hqs, hpq.symm, hqr, hps.symm, hrs.symm, hpr,
          h2, Or.inr hi⟩
      · exact (h (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))).elim
  · by_cases h1 : WipNormal73z2.C73.FreePair nt p r q s
    · exact ⟨p, r, q, s, Or.inl rfl, Or.inl rfl, hpr, hpq, hps, hqr.symm, hrs, hqs, h1,
        Or.inr hi⟩
    · by_cases h2 : WipNormal73z2.C73.FreePair nt q r p s
      · exact ⟨q, r, p, s, Or.inr rfl, Or.inl rfl, hqr, hpq.symm, hqs, hpr.symm, hrs, hps, h2,
          Or.inr hi⟩
      · exact (h (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))).elim

/-- The frame rows of `frame73` as root rows. -/
lemma frame_roots {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) :
    ∃ j1 j2, RootRow net.val.toZ p q j1 ∧ RootRow net.val.toZ r s j2 := by
  obtain ⟨⟨j1, hs1, -, κ1, hκ1, hA1⟩, ⟨j2, hs2, -, κ2, hκ2, hA2⟩⟩ := frame73 hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, -, -, -, -, hrs, -, -⟩ := hR
  exact ⟨j1, j2, rootRow_of_frame hpq hs1 hκ1 hA1, rootRow_of_frame hrs hs2 hκ2 hA2⟩

/-- With three zero-sum rows there is no star. -/
lemma not_star_z3 {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3) :
    ¬ Star4 net.val.toZ p q r s := by
  obtain ⟨j1, j2, hj1, hj2⟩ := frame_roots hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR
  have hz' : (Finset.univ.filter fun j => net.val.toZ.s j = 0).card = 3 := hz
  have U := fun {a b a' b'} {j j'} => cross_unique_z3 (nt := net.val.toZ) (a := a) (b := b)
    (a' := a') (b' := b') (j := j) (j' := j') hpq hpr hps hqr hqs hrs hz' hj1 hj2
  unfold Star4
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · obtain ⟨j, hj⟩ := rootRow_of_not_freePair hpr hpq hps hqr.symm hrs hqs h1
    obtain ⟨j', hj'⟩ := rootRow_of_not_freePair hps hpq hpr hqs.symm hrs.symm hqr h2
    exact hrs (U (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) hj hj').2
  · obtain ⟨j, hj⟩ := rootRow_of_not_freePair hqr hpq.symm hqs hpr.symm hrs hps h1
    obtain ⟨j', hj'⟩ := rootRow_of_not_freePair hqs hpq.symm hqr hps.symm hrs.symm hpr h2
    exact hrs (U (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) hj hj').2
  · obtain ⟨j, hj⟩ := rootRow_of_not_freePair hpr hpq hps hqr.symm hrs hqs h1
    obtain ⟨j', hj'⟩ := rootRow_of_not_freePair hqr hpq.symm hqs hpr.symm hrs hps h2
    exact hpq (U (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) hj hj').1
  · obtain ⟨j, hj⟩ := rootRow_of_not_freePair hps hpq hpr hqs.symm hrs.symm hqr h1
    obtain ⟨j', hj'⟩ := rootRow_of_not_freePair hqs hpq.symm hqr hps.symm hrs.symm hpr h2
    exact hpq (U (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) hj hj').1

/-! ## The step theorems -/

/-- **Free cover at `z = 3`.** -/
theorem cover_z3 {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (_hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3) :
    FreeCover net.val.toZ p q r s := by
  have hns := not_star_z3 hR hz
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR
  exact cover_of_not_star hpq hpr hps hqr hqs hrs hns

/-- **Roots at `z = 3`**: if the cross pair `(p, r)` is not free, the other three cross pairs
are free. -/
theorem roots_z3 {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (_hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3) :
    ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s →
      WipNormal73z2.C73.FreePair net.val.toZ p s q r ∧
        WipNormal73z2.C73.FreePair net.val.toZ q r p s ∧
          WipNormal73z2.C73.FreePair net.val.toZ q s p r := by
  intro h0
  obtain ⟨j1, j2, hj1, hj2⟩ := frame_roots hR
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

/-- **Free cover at `z = 4` without a star.** -/
theorem cover_z4 {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (_hnp : WipNormal73z2.NoProp net.val.toZ)
    (_hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 4)
    (hns : ¬ Star4 net.val.toZ p q r s) : FreeCover net.val.toZ p q r s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR
  exact cover_of_not_star hpq hpr hps hqr hqs hrs hns

/-! ## Test: `ex4` with the matching `0 1 | 2 3` -/

lemma ex4_free_0213 : WipNormal73z2.C73.FreePair ex4.toZ 0 2 1 3 := by
  obtain ⟨-, -, -, -, -, -, s6⟩ := ex4_sums
  intro j hs hc hd
  fin_cases j
  · change (-1 : ℝ) = 0 at hc
    norm_num at hc
  · change (-1 : ℝ) = 0 at hd
    norm_num at hd
  · change (1 : ℝ) = 0 at hc
    norm_num at hc
  · change (-1 : ℝ) = 0 at hc
    norm_num at hc
  · change (1 : ℝ) = 0 at hd
    norm_num at hd
  · change (-1 : ℝ) = 0 at hd
    norm_num at hd
  · exact absurd (show (∑ i, ex4.W₁ 6 i) = 0 from hs) (by rw [s6]; norm_num)

lemma ex4_free_0312 : WipNormal73z2.C73.FreePair ex4.toZ 0 3 1 2 := by
  obtain ⟨-, -, -, -, s4, s5, s6⟩ := ex4_sums
  intro j hs hc hd
  fin_cases j
  · change (-1 : ℝ) = 0 at hc
    norm_num at hc
  · change (1 : ℝ) = 0 at hd
    norm_num at hd
  · change (1 : ℝ) = 0 at hc
    norm_num at hc
  · change (-1 : ℝ) = 0 at hc
    norm_num at hc
  · exact absurd (show (∑ i, ex4.W₁ 4 i) = 0 from hs) (by rw [s4]; norm_num)
  · exact absurd (show (∑ i, ex4.W₁ 5 i) = 0 from hs) (by rw [s5]; norm_num)
  · exact absurd (show (∑ i, ex4.W₁ 6 i) = 0 from hs) (by rw [s6]; norm_num)

lemma ex4_free_1203 : WipNormal73z2.C73.FreePair ex4.toZ 1 2 0 3 := by
  intro j _ hc hd
  fin_cases j
  · change (1 : ℝ) = 0 at hc
    norm_num at hc
  · change (-1 : ℝ) = 0 at hd
    norm_num at hd
  · change (-1 : ℝ) = 0 at hd
    norm_num at hd
  · change (1 : ℝ) = 0 at hd
    norm_num at hd
  · change (1 : ℝ) = 0 at hd
    norm_num at hd
  · change (-1 : ℝ) = 0 at hd
    norm_num at hd
  · change (1 : ℝ) = 0 at hc
    norm_num at hc

lemma ex4_root_13 : ¬ WipNormal73z2.C73.FreePair ex4.toZ 1 3 0 2 := by
  intro h
  have e := h 2 ex4_sums.2.2.1 rfl rfl
  change (1 : ℝ) = -1 at e
  norm_num at e

/-- **Test.** For `ex4` and the matching `0 1 | 2 3` of its comparator neuron `c = 2`
(`σ(x₀-x₁) - σ(x₂-x₃) + σ(x₁-x₃) - σ(x₃-x₁) = A - B`): the only non-free cross pair is `(q, s) =
(1, 3)` (rows `±(x₁-x₃)`), `¬ Star4` and `FreeCover` hold, and rows `0`, `1` (`x₀-x₁`, `x₂-x₃`,
weights `1`, `-1`) are the frame rows of `frame73`. -/
theorem ex4_frame_test :
    WipNormal73z2.C73.FreePair ex4.toZ 0 2 1 3 ∧ WipNormal73z2.C73.FreePair ex4.toZ 0 3 1 2 ∧
    WipNormal73z2.C73.FreePair ex4.toZ 1 2 0 3 ∧ ¬ WipNormal73z2.C73.FreePair ex4.toZ 1 3 0 2 ∧
    ¬ Star4 ex4.toZ 0 1 2 3 ∧ FreeCover ex4.toZ 0 1 2 3 ∧
    RootRow ex4.toZ 0 1 0 ∧ ex4.toZ.W 2 0 ≠ 0 ∧ RootRow ex4.toZ 2 3 1 ∧ ex4.toZ.W 2 1 ≠ 0 := by
  have hns : ¬ Star4 ex4.toZ 0 1 2 3 := by
    unfold Star4
    rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact h ex4_free_0213
    · exact h ex4_free_1203
    · exact h ex4_free_0213
    · exact h ex4_free_0312
  refine ⟨ex4_free_0213, ex4_free_0312, ex4_free_1203, ex4_root_13, hns,
    cover_of_not_star (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hns,
    ⟨ex4_sums.1, ?_, ?_, fun i h0 h1 => ?_⟩, ?_, ⟨ex4_sums.2.1, ?_, ?_, fun i h2 h3 => ?_⟩, ?_⟩
  · change (1 : ℝ) ≠ 0
    norm_num
  · change (-1 : ℝ) ≠ 0
    norm_num
  · fin_cases i
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rfl
    · rfl
  · change (1 : ℝ) ≠ 0
    norm_num
  · change (1 : ℝ) ≠ 0
    norm_num
  · change (-1 : ℝ) ≠ 0
    norm_num
  · fin_cases i
    · rfl
    · rfl
    · exact absurd rfl h2
    · exact absurd rfl h3
  · change (-1 : ℝ) ≠ 0
    norm_num

end MaxCaterpillar.Fiber.WipRelay73

#print axioms MaxCaterpillar.Fiber.WipRelay73.frame_core
#print axioms MaxCaterpillar.Fiber.WipRelay73.frame73
#print axioms MaxCaterpillar.Fiber.WipRelay73.cross_unique_z3
#print axioms MaxCaterpillar.Fiber.WipRelay73.cover_of_not_star
#print axioms MaxCaterpillar.Fiber.WipRelay73.cover_z3
#print axioms MaxCaterpillar.Fiber.WipRelay73.roots_z3
#print axioms MaxCaterpillar.Fiber.WipRelay73.cover_z4
#print axioms MaxCaterpillar.Fiber.WipRelay73.ex4_frame_test
