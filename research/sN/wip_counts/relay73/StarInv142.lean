import research.sN.wip_counts.relay73.StarRed

/-! # relay73 / StarInv142: star roots in the stratum `(1,4,2)` do not occur (step `a6a`)

Fix a role tuple `Roles73 net n m c p q r s` of an exact `(7,3)` network with `z = 4` zero-sum
rows, star roots `(z, z', w1, w2) = (p, q, r, s)` or `(r, s, p, q)` (the cross pairs `(z, w1)`,
`(z, w2)` are not free) and exactly one positive-sum row `P` (stratum `(1,4,2)`).

The hand route of the step text (one-sided clause, `crease_row73`, local germs) is not needed:
the hypotheses are inconsistent.

* `τ_c = W_cP s_P = 0` gives `W_cP = 0`, so `Gp_c` has no linear part: it is the hinge sum
  `Σ W_cj σ(A_j·x)` over the four zero-sum rows.
* With star roots these rows are the two frame rows (supports `{z, z'}`, `{w1, w2}`) and the two
  root rows (supports `{z, w1}`, `{z, w2}`) (`five_le_card`, as in `star_free`).
* `d_c Gp_c = ε (max(x_z, x_z') - max(x_w1, x_w2))`, `ε = ±1` (the comparator of `Roles73`).
  At the six points `±(e_z + e_z')`, `±e_w1`, `±e_w2` the frame row of `{z, z'}` vanishes, and the
  even parts give `W_c,j3 |α| = W_c,j4 |β| = 0` for the root rows `α (e_z - e_w1)`,
  `β (e_z - e_w2)`; then the value `ε ≠ 0` at `e_z + e_z'` is `0` (`star_hinge_core`).

* `lin_rootRow`, `sum_four142`, `star_hinge_core`, `star_gp_false`;
  `star142_false` (Roles73 + `z = 4` + star roots + one positive row ⇒ `False`; neither `NoProp`
  nor `StarInv` is used); step theorem `star_inv142`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipRelay73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2 MaxCaterpillar.Fiber.WipNormal73z2.R1S73

/-- A root row of `{a, b}` evaluates as `A_a (x_a - x_b)`. -/
lemma lin_rootRow {nt : ZNet 4 7 3} {a b : Fin 4} {j : Fin 7} (hab : a ≠ b)
    (hj : RootRow nt a b j) (x : Point 4) : lin (nt.A j) x = nt.A j a * (x a - x b) := by
  obtain ⟨hs, -, -, h0⟩ := hj
  have hsum : ∀ f : Fin 4 → ℝ, (∀ i, i ≠ a → i ≠ b → f i = 0) → ∑ i, f i = f a + f b := by
    intro f hf
    exact Finset.sum_eq_add a b hab (fun i _ hi => hf i hi.1 hi.2)
      (fun h => absurd (Finset.mem_univ a) h) (fun h => absurd (Finset.mem_univ b) h)
  have hs' : nt.A j a + nt.A j b = 0 := by
    have e := hsum (nt.A j) h0
    have hs2 : ∑ i, nt.A j i = 0 := hs
    linarith
  have hb : nt.A j b = -nt.A j a := by linarith
  unfold lin
  rw [hsum (fun i => nt.A j i * x i) (fun i hia hib => by simp only [h0 i hia hib, zero_mul]),
    hb]
  ring

/-- A sum over `Fin 7` supported on four rows. -/
lemma sum_four142 {f : Fin 7 → ℝ} {a b c d : Fin 7} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hf : ∀ j, j ≠ a → j ≠ b → j ≠ c → j ≠ d → f j = 0) :
    ∑ j, f j = f a + f b + f c + f d := by
  have h := Finset.sum_subset (Finset.subset_univ ({a, b, c, d} : Finset (Fin 7))) (f := f)
    (fun j _ hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hf j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2)
  rw [← h, Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_pair hcd]
  ring

/-- **The real core.** Six evaluations of `d (W2 σ(κ ·) + W3 σ(α ·) + W4 σ(β ·))` against
`ε (max(x_z,x_z') - max(x_w1,x_w2))`, `ε ≠ 0`, are inconsistent. -/
lemma star_hinge_core {d W2 W3 W4 κ α β ε : ℝ} (hε : ε ≠ 0)
    (h2 : d * (W3 * relu α + W4 * relu β) = ε)
    (h2' : d * (W3 * relu (-α) + W4 * relu (-β)) = -ε)
    (h3 : d * (W2 * relu κ + W3 * relu (-α)) = -ε)
    (h3' : d * (W2 * relu (-κ) + W3 * relu α) = 0)
    (h4 : d * (W2 * relu (-κ) + W4 * relu (-β)) = -ε)
    (h4' : d * (W2 * relu κ + W4 * relu β) = 0) : False := by
  have hd : d ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h2
    exact hε h2.symm
  have e3 : d * (W3 * (relu α + relu (-α))) = 0 := by
    linear_combination (h3 + h3' - h4 - h4' + h2 + h2') / 2
  have e4 : d * (W4 * (relu β + relu (-β))) = 0 := by
    linear_combination (h2 + h2' - h3 - h3' + h4 + h4') / 2
  have z3 : W3 * relu α = 0 := by
    rcases mul_eq_zero.1 ((mul_eq_zero.1 e3).resolve_left hd) with h | h
    · rw [h, zero_mul]
    · have n1 := relu_nonneg α
      have n2 := relu_nonneg (-α)
      have h0 : relu α = 0 := by linarith
      rw [h0, mul_zero]
  have z4 : W4 * relu β = 0 := by
    rcases mul_eq_zero.1 ((mul_eq_zero.1 e4).resolve_left hd) with h | h
    · rw [h, zero_mul]
    · have n1 := relu_nonneg β
      have n2 := relu_nonneg (-β)
      have h0 : relu β = 0 := by linarith
      rw [h0, mul_zero]
  rw [z3, z4, add_zero, mul_zero] at h2
  exact hε h2.symm

/-- **No comparator from four star hinges.** If `Gp_c` is the hinge sum of the frame row of
`{z, z'}`, the frame row of `{w1, w2}` and the root rows of `{z, w1}`, `{z, w2}`, then
`d Gp_c = ε (max(x_z,x_z') - max(x_w1,x_w2))` with `ε ≠ 0` is impossible. -/
lemma star_gp_false {nt : ZNet 4 7 3} {c : Fin 3} {z z' w1 w2 : Fin 4} (hzz' : z ≠ z')
    (hzw1 : z ≠ w1) (hzw2 : z ≠ w2) (hz'w1 : z' ≠ w1) (hz'w2 : z' ≠ w2) (hw12 : w1 ≠ w2)
    {j1 j2 j3 j4 : Fin 7} (hj1 : RootRow nt z z' j1) (hj2 : RootRow nt w1 w2 j2)
    (hj3 : RootRow nt z w1 j3) (hj4 : RootRow nt z w2 j4) {d ε : ℝ} (hε : ε ≠ 0)
    (hG : ∀ x, nt.Gp c x = nt.W c j1 * relu (lin (nt.A j1) x) + nt.W c j2 * relu (lin (nt.A j2) x) +
      nt.W c j3 * relu (lin (nt.A j3) x) + nt.W c j4 * relu (lin (nt.A j4) x))
    (hcomp : ∀ x : Point 4, d * nt.Gp c x = ε * (max (x z) (x z') - max (x w1) (x w2))) :
    False := by
  have key : ∀ a b c' e : ℝ, d * (nt.W c j1 * relu (nt.A j1 z * (a - b)) +
      nt.W c j2 * relu (nt.A j2 w1 * (c' - e)) + nt.W c j3 * relu (nt.A j3 z * (a - c')) +
      nt.W c j4 * relu (nt.A j4 z * (a - e))) = ε * (max a b - max c' e) := by
    intro a b c' e
    let x : Point 4 := fun i => if i = z then a else if i = z' then b else if i = w1 then c'
      else e
    have xz : x z = a := by
      show (if z = z then a else if z = z' then b else if z = w1 then c' else e) = a
      rw [if_pos rfl]
    have xz' : x z' = b := by
      show (if z' = z then a else if z' = z' then b else if z' = w1 then c' else e) = b
      rw [if_neg hzz'.symm, if_pos rfl]
    have xw1 : x w1 = c' := by
      show (if w1 = z then a else if w1 = z' then b else if w1 = w1 then c' else e) = c'
      rw [if_neg hzw1.symm, if_neg hz'w1.symm, if_pos rfl]
    have xw2 : x w2 = e := by
      show (if w2 = z then a else if w2 = z' then b else if w2 = w1 then c' else e) = e
      rw [if_neg hzw2.symm, if_neg hz'w2.symm, if_neg hw12.symm]
    have h := hcomp x
    rw [hG x, lin_rootRow hzz' hj1, lin_rootRow hw12 hj2, lin_rootRow hzw1 hj3,
      lin_rootRow hzw2 hj4, xz, xz', xw1, xw2] at h
    exact h
  have r0 : ∀ k : ℝ, relu (k * (0 - 0)) = 0 := fun k => by rw [sub_self, mul_zero]; exact relu_zero'
  have r00 : ∀ k : ℝ, relu (k * (1 - 1)) = 0 := fun k => by rw [sub_self, mul_zero]; exact relu_zero'
  have r01 : ∀ k : ℝ, relu (k * (-1 - -1)) = 0 := fun k => by
    rw [sub_self, mul_zero]; exact relu_zero'
  -- the point `e_z + e_z'`
  have h2 : d * (nt.W c j3 * relu (nt.A j3 z) + nt.W c j4 * relu (nt.A j4 z)) = ε := by
    have e := key 1 1 0 0
    rw [r00, r0, show nt.A j3 z * ((1 : ℝ) - 0) = nt.A j3 z by ring,
      show nt.A j4 z * ((1 : ℝ) - 0) = nt.A j4 z by ring,
      show max (1 : ℝ) 1 - max 0 0 = 1 by norm_num [max_def]] at e
    linear_combination e
  -- the point `-(e_z + e_z')`
  have h2' : d * (nt.W c j3 * relu (-nt.A j3 z) + nt.W c j4 * relu (-nt.A j4 z)) = -ε := by
    have e := key (-1) (-1) 0 0
    rw [r01, r0, show nt.A j3 z * ((-1 : ℝ) - 0) = -nt.A j3 z by ring,
      show nt.A j4 z * ((-1 : ℝ) - 0) = -nt.A j4 z by ring,
      show max (-1 : ℝ) (-1) - max 0 0 = -1 by norm_num [max_def]] at e
    linear_combination e
  -- the point `e_w1`
  have h3 : d * (nt.W c j2 * relu (nt.A j2 w1) + nt.W c j3 * relu (-nt.A j3 z)) = -ε := by
    have e := key 0 0 1 0
    rw [r0, show nt.A j2 w1 * ((1 : ℝ) - 0) = nt.A j2 w1 by ring,
      show nt.A j3 z * ((0 : ℝ) - 1) = -nt.A j3 z by ring, r0,
      show max (0 : ℝ) 0 - max 1 0 = -1 by norm_num [max_def]] at e
    linear_combination e
  -- the point `-e_w1`
  have h3' : d * (nt.W c j2 * relu (-nt.A j2 w1) + nt.W c j3 * relu (nt.A j3 z)) = 0 := by
    have e := key 0 0 (-1) 0
    rw [r0, show nt.A j2 w1 * ((-1 : ℝ) - 0) = -nt.A j2 w1 by ring,
      show nt.A j3 z * ((0 : ℝ) - -1) = nt.A j3 z by ring, r0,
      show max (0 : ℝ) 0 - max (-1) 0 = 0 by norm_num [max_def]] at e
    linear_combination e
  -- the point `e_w2`
  have h4 : d * (nt.W c j2 * relu (-nt.A j2 w1) + nt.W c j4 * relu (-nt.A j4 z)) = -ε := by
    have e := key 0 0 0 1
    rw [r0, show nt.A j2 w1 * ((0 : ℝ) - 1) = -nt.A j2 w1 by ring, r0,
      show nt.A j4 z * ((0 : ℝ) - 1) = -nt.A j4 z by ring,
      show max (0 : ℝ) 0 - max 0 1 = -1 by norm_num [max_def]] at e
    linear_combination e
  -- the point `-e_w2`
  have h4' : d * (nt.W c j2 * relu (nt.A j2 w1) + nt.W c j4 * relu (nt.A j4 z)) = 0 := by
    have e := key 0 0 0 (-1)
    rw [r0, show nt.A j2 w1 * ((0 : ℝ) - -1) = nt.A j2 w1 by ring, r0,
      show nt.A j4 z * ((0 : ℝ) - -1) = nt.A j4 z by ring,
      show max (0 : ℝ) 0 - max 0 (-1) = 0 by norm_num [max_def]] at e
    linear_combination e
  exact star_hinge_core hε h2 h2' h3 h3' h4 h4'

/-- **Star roots do not occur in the stratum `(1,4,2)`.** A role tuple with four zero-sum rows,
star roots at `z` and exactly one positive-sum row is impossible. -/
theorem star142_false (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 4) {z z' w1 w2 : Fin 4}
    (hzz : (z = p ∧ z' = q ∧ w1 = r ∧ w2 = s) ∨ (z = r ∧ z' = s ∧ w1 = p ∧ w2 = q))
    (hst : ¬ WipNormal73z2.C73.FreePair net.val.toZ z w1 z' w2 ∧
      ¬ WipNormal73z2.C73.FreePair net.val.toZ z w2 z' w1)
    (hP : (Finset.univ.filter fun j => 0 < net.val.toZ.s j).card = 1) : False := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, hTc, -, -, hpq, hpr, hps, hqr, hqs, hrs, hcomp, -⟩ := hR'
  have hd : z ≠ z' ∧ z ≠ w1 ∧ z ≠ w2 ∧ z' ≠ w1 ∧ z' ≠ w2 ∧ w1 ≠ w2 := by
    rcases hzz with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> rw [h1, h2, h3, h4]
    · exact ⟨hpq, hpr, hps, hqr, hqs, hrs⟩
    · exact ⟨hrs, hpr.symm, hqr.symm, hps.symm, hqs.symm, hpq⟩
  obtain ⟨hzz', hzw1, hzw2, hz'w1, hz'w2, hw12⟩ := hd
  -- the four zero-sum rows
  obtain ⟨j1, j2, hj1, hj2⟩ : ∃ j1 j2, RootRow net.val.toZ z z' j1 ∧
      RootRow net.val.toZ w1 w2 j2 := by
    obtain ⟨j1, j2, hj1, hj2⟩ := frame_roots hR
    rcases hzz with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> rw [h1, h2, h3, h4]
    · exact ⟨j1, j2, hj1, hj2⟩
    · exact ⟨j2, j1, hj2, hj1⟩
  obtain ⟨j3, hj3⟩ := rootRow_of_not_freePair hzw1 hzz' hzw2 hz'w1.symm hw12 hz'w2 hst.1
  obtain ⟨j4, hj4⟩ := rootRow_of_not_freePair hzw2 hzz' hzw1 hz'w2.symm hw12.symm hz'w1 hst.2
  have hz' : (Finset.univ.filter fun j => net.val.toZ.s j = 0).card = 4 := hz
  have h12 : j1 ≠ j2 := hj1.ne hj2 w1 hzw1.symm hz'w1.symm (Or.inl rfl)
  have h13 : j1 ≠ j3 := hj1.ne hj3 w1 hzw1.symm hz'w1.symm (Or.inr rfl)
  have h14 : j1 ≠ j4 := hj1.ne hj4 w2 hzw2.symm hz'w2.symm (Or.inr rfl)
  have h23 : j2 ≠ j3 := hj2.ne hj3 z hzw1 hzw2 (Or.inl rfl)
  have h24 : j2 ≠ j4 := hj2.ne hj4 z hzw1 hzw2 (Or.inl rfl)
  have h34 : j3 ≠ j4 := hj3.ne hj4 w2 hzw2.symm hw12.symm (Or.inr rfl)
  have hzero : ∀ j, net.val.toZ.s j = 0 → j = j1 ∨ j = j2 ∨ j = j3 ∨ j = j4 := by
    intro j hj
    by_contra hne
    push_neg at hne
    have h5 := five_le_card hj1.1 hj2.1 hj3.1 hj4.1 hj h12 h13 h14 hne.1.symm h23 h24
      hne.2.1.symm h34 hne.2.2.1.symm hne.2.2.2.symm
    rw [hz'] at h5
    norm_num at h5
  -- the positive row carries no weight of `c`
  obtain ⟨P, hPset⟩ := Finset.card_eq_one.1 hP
  have hPpos : 0 < net.val.toZ.s P := by
    have hmem : P ∈ Finset.univ.filter fun j => 0 < net.val.toZ.s j := by
      rw [hPset]
      exact Finset.mem_singleton_self P
    exact (Finset.mem_filter.1 hmem).2
  have honly : ∀ j, 0 < net.val.toZ.s j → j = P := by
    intro j hj
    have hmem : j ∈ Finset.univ.filter fun j => 0 < net.val.toZ.s j :=
      Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
    rw [hPset] at hmem
    exact Finset.mem_singleton.1 hmem
  have hWP : net.val.toZ.W c P = 0 := by
    have hT : net.val.toZ.Tp c = net.val.toZ.W c P * net.val.toZ.s P := by
      unfold ZNet.Tp
      rw [Finset.sum_eq_single P]
      · simp only [pick, if_pos hPpos]
      · intro j _ hjP
        simp only [pick, if_neg (show ¬ (0 < net.val.toZ.s j) from fun h => hjP (honly j h)),
          ite_self, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ P) h
    rw [hTc] at hT
    exact (mul_eq_zero.1 hT.symm).resolve_right hPpos.ne'
  -- `Gp_c` is the hinge sum of the four zero-sum rows
  have hG : ∀ x, net.val.toZ.Gp c x =
      net.val.toZ.W c j1 * relu (lin (net.val.toZ.A j1) x) +
      net.val.toZ.W c j2 * relu (lin (net.val.toZ.A j2) x) +
      net.val.toZ.W c j3 * relu (lin (net.val.toZ.A j3) x) +
      net.val.toZ.W c j4 * relu (lin (net.val.toZ.A j4) x) := by
    intro x
    unfold ZNet.Gp
    rw [sum_four142 h12 h13 h14 h23 h24 h34]
    · simp only [pick, hj1.1, hj2.1, hj3.1, hj4.1, lt_irrefl, if_false]
    · intro j hj1' hj2' hj3' hj4'
      have hs : net.val.toZ.s j ≠ 0 := by
        intro h
        rcases hzero j h with h | h | h | h
        · exact hj1' h
        · exact hj2' h
        · exact hj3' h
        · exact hj4' h
      rcases lt_or_gt_of_ne hs with h | h
      · simp only [pick, if_neg (not_lt.2 h.le), if_pos h, mul_zero]
      · obtain rfl := honly j h
        simp only [hWP, zero_mul]
  -- the comparator in star coordinates
  obtain ⟨ε, hε, hcomp'⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ ∀ x : Point 4,
      net.val.w₃ c * net.val.toZ.Gp c x = ε * (max (x z) (x z') - max (x w1) (x w2)) := by
    rcases hzz with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · refine ⟨1, one_ne_zero, fun x => ?_⟩
      rw [hcomp x, h1, h2, h3, h4, one_mul]
    · refine ⟨-1, by norm_num, fun x => ?_⟩
      rw [hcomp x, h1, h2, h3, h4]
      ring
  exact star_gp_false hzz' hzw1 hzw2 hz'w1 hz'w2 hw12 hj1 hj2 hj3 hj4 hε hG hcomp'

/-- **Step theorem `a6a`** (statement as in the step text). The hypotheses are inconsistent
(`star142_false`); `hnp` and `hinv` are not used. -/
theorem star_inv142 (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 4) {z z' w1 w2 : Fin 4}
    (hzz : (z = p ∧ z' = q ∧ w1 = r ∧ w2 = s) ∨ (z = r ∧ z' = s ∧ w1 = p ∧ w2 = q))
    (hst : ¬ WipNormal73z2.C73.FreePair net.val.toZ z w1 z' w2 ∧ ¬ WipNormal73z2.C73.FreePair net.val.toZ z w2 z' w1)
    (hP : (Finset.univ.filter fun j => 0 < net.val.toZ.s j).card = 1) (hinv : StarInv net c z') : CorrZero73 net c :=
  (star142_false net hR hz hzz hst hP).elim

end MaxCaterpillar.Fiber.WipRelay73

#print axioms MaxCaterpillar.Fiber.WipRelay73.star142_false
#print axioms MaxCaterpillar.Fiber.WipRelay73.star_inv142
