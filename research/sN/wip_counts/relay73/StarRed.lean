import research.sN.wip_counts.relay73.Z4

/-! # relay73 / StarRed: `z = 4` star roots reduce to `StarInv` or `StarS1` (step `a5c`)

Fix a role tuple `Roles73 net n m c p q r s` of an exact `(7,3)` network with `z = 4` zero-sum
rows and `NoProp`, and a star: `(z, z', w1, w2) = (p, q, r, s)` or `(r, s, p, q)` with the roots
`(z, w1)`, `(z, w2)` (the cross pairs `(z, w1)`, `(z, w2)` are not free). The four zero-sum rows
are then the two frame rows and the two root rows (`star_free`), so the cross pairs `(z', w1)`,
`(z', w2)` are free. A class is visible through them exactly when it is negative off `z'`.

* `CrossPos`: an unordered cross pair; `visible_kill'`, `visible_total'`, `crease_row73'` are
  `visible_kill`, `visible73`, `crease_row73` for unordered cross pairs.
* No link (no two distinct classes agree at `(z, w2)` or at `(z, w1)`): every visible class is
  killed by `visible_kill`, so `StarInv`.
* A link at `(z, v2)` (`{v1, v2} = {w1, w2}`): the classes are collinear, so
  `u_b - u_a = λ (e_z' - e_v1)`; `star_link` swaps `a`, `b` to get `λ > 0` and calls
  `star_link_core`. All classes share `Z` (coordinate `z`) and `W` (coordinate `v2`).
  - `Z < 0`: every class is killed through `(z', v2)` (its fiber at `(z, v1)` is a singleton).
  - `Z ≥ 0 ≤ W`: classes negative at `v1` are killed through `(z', v2)`, the rest are invisible:
    `StarInv`.
  - `Z ≥ 0 > W`: `visible73` on `(z', v1)` and `τ_c = 0` give `ω_k = 0`, `ω_a = -ω_b`. If
    `ω_a ≠ 0`, the one-sided clause gives `(u_a)_{z'} = (u_b)_{v1} = 0`; `crease_row73` on the
    pieces `(z, v1)`, `(z, v2)` of the facet of `u_a` gives the two rows of `m`, and on the free
    piece `(z', v2)` of the facet of `u_b` it forces `Z = 0`. Hence `StarS1`.
* `star_reduce` (step theorem).

Not exercised by a test network: no known exact `z = 4` network has star roots (`ex4` has the
single root support `{1, 3}`, `¬ Star4`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipRelay73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2 MaxCaterpillar.Fiber.WipNormal73z2.R1S73

/-! ## The step definitions (verbatim) -/

def StarInv (net : ExactFiber 4 7 3) (c : Fin 3) (z' : Fin 4) : Prop :=
  ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 → ∀ i, i ≠ z' → 0 ≤ fhat net.val.toZ j i

def StarS1 (net : ExactFiber 4 7 3) (m : Fin 3) (z' w1 w2 : Fin 4) : Prop :=
  ∃ (lam : ℝ) (v1 v2 : Fin 4), 0 < lam ∧ ((v1 = w1 ∧ v2 = w2) ∨ (v1 = w2 ∧ v2 = w1)) ∧
    (∀ j, net.val.toZ.s j ≠ 0 → fhat net.val.toZ j ∈ segment ℝ (lam • unitVec v1 - (1 + lam) • unitVec v2) (lam • unitVec z' - (1 + lam) • unitVec v2)) ∧
    (∃ j, net.val.toZ.s j ≠ 0 ∧ fhat net.val.toZ j = lam • unitVec v1 - (1 + lam) • unitVec v2) ∧
    (∃ j, net.val.toZ.s j ≠ 0 ∧ fhat net.val.toZ j = lam • unitVec z' - (1 + lam) • unitVec v2) ∧
    (∃ j, net.val.toZ.s j = 0 ∧ net.val.toZ.W m j ≠ 0 ∧ net.val.toZ.A j ≠ 0 ∧ net.val.toZ.A j z' = 0 ∧ net.val.toZ.A j v2 = 0) ∧
    (∃ j, net.val.toZ.s j = 0 ∧ net.val.toZ.W m j ≠ 0 ∧ net.val.toZ.A j ≠ 0 ∧ net.val.toZ.A j z' = 0 ∧ net.val.toZ.A j v1 = 0)

lemma starS1_swap {net : ExactFiber 4 7 3} {m : Fin 3} {z' w1 w2 : Fin 4}
    (h : StarS1 net m z' w1 w2) : StarS1 net m z' w2 w1 := by
  obtain ⟨lam, v1, v2, h0, hv, rest⟩ := h
  exact ⟨lam, v1, v2, h0, hv.symm, rest⟩

/-! ## Unordered cross pairs -/

/-- `{x, y}` is a cross pair of the matching `{p,q} | {r,s}`, in either order. -/
def CrossPos (p q r s x y : Fin 4) : Prop :=
  ((x = p ∨ x = q) ∧ (y = r ∨ y = s)) ∨ ((y = p ∨ y = q) ∧ (x = r ∨ x = s))

/-- `visible_kill` for an unordered cross pair. -/
theorem visible_kill' {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    {x y c' d' : Fin 4} (hxy : CrossPos p q r s x y) (hxy' : x ≠ y) (hxc : x ≠ c') (hxd : x ≠ d')
    (hyc : y ≠ c') (hyd : y ≠ d') (hcd : c' ≠ d')
    (hfree : WipNormal73z2.C73.FreePair net.val.toZ x y c' d') {j0 : Fin 7}
    (hs0 : net.val.toZ.s j0 ≠ 0) (hv : fhat net.val.toZ j0 c' < 0 ∨ fhat net.val.toZ j0 d' < 0)
    (hsing : ∀ j, net.val.toZ.s j ≠ 0 → fhat net.val.toZ j c' = fhat net.val.toZ j0 c' →
      fhat net.val.toZ j d' = fhat net.val.toZ j0 d' → fhat net.val.toZ j = fhat net.val.toZ j0) :
    Omega net.val.toZ c (fhat net.val.toZ j0) = 0 := by
  rcases hxy with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact visible_kill hR hnp hx hy hxy' hxc hxd hyc hyd hcd hfree hs0 hv hsing
  · exact visible_kill hR hnp hy hx hxy'.symm hyc hyd hxc hxd hcd (freePair_swap12.1 hfree) hs0
      hv hsing

/-- `visible73` for an unordered cross pair whose fiber contains every class. -/
theorem visible_total' {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    {x y c' d' : Fin 4} (hxy : CrossPos p q r s x y) (hxy' : x ≠ y) (hxc : x ≠ c') (hxd : x ≠ d')
    (hyc : y ≠ c') (hyd : y ≠ d') (hcd : c' ≠ d')
    (hfree : WipNormal73z2.C73.FreePair net.val.toZ x y c' d') (v : Point 4) (hv : v c' < 0)
    (hsh : ∀ j, net.val.toZ.s j ≠ 0 → fhat net.val.toZ j c' = v c' ∧ fhat net.val.toZ j d' = v d') :
    ∑ j, net.val.toZ.W c j * |net.val.toZ.s j| = 0 := by
  classical
  obtain ⟨a, b, ha, hb, hab, hac, had, hbc, hbd, hfr⟩ : ∃ a b : Fin 4, (a = p ∨ a = q) ∧
      (b = r ∨ b = s) ∧ a ≠ b ∧ a ≠ c' ∧ a ≠ d' ∧ b ≠ c' ∧ b ≠ d' ∧
      WipNormal73z2.C73.FreePair net.val.toZ a b c' d' := by
    rcases hxy with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact ⟨x, y, hx, hy, hxy', hxc, hxd, hyc, hyd, hfree⟩
    · exact ⟨y, x, hy, hx, hxy'.symm, hyc, hyd, hxc, hxd, freePair_swap12.1 hfree⟩
  have hv' := visible73 hR hnp ha hb hab hac had hbc hbd hcd hfr v hv
  rw [Finset.sum_filter] at hv'
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hv'
  by_cases hj : net.val.toZ.s j = 0
  · rw [hj, abs_zero, mul_zero]
    split_ifs <;> rfl
  · rw [if_pos ⟨hj, (hsh j hj).1, (hsh j hj).2⟩]

/-- `crease_row73` for an unordered cross pair, with the non-exceptional hypothesis given by one
nonzero coordinate off the pair. -/
theorem crease_row73' {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) {u : Point 4} (hu : ∑ i, u i = -1)
    (hΩ : Omega net.val.toZ c u ≠ 0)
    {x y c' d' : Fin 4} (hxy : CrossPos p q r s x y) (hxy' : x ≠ y) (hxc : x ≠ c') (hxd : x ≠ d')
    (hyc : y ≠ c') (hyd : y ≠ d') (hcd : c' ≠ d')
    (hpt : ∃ y0, OnFacet net.val.toZ u y0 ∧ y0 x = y0 y ∧ y0 c' < y0 x ∧ y0 d' < y0 x)
    {i : Fin 4} (hix : i ≠ x) (hiy : i ≠ y) (hui : u i ≠ 0) :
    ∃ j, net.val.toZ.s j = 0 ∧ net.val.toZ.W m j ≠ 0 ∧ net.val.toZ.A j ≠ 0 ∧
      net.val.toZ.A j c' = 0 ∧ net.val.toZ.A j d' = 0 := by
  rcases hxy with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact crease_row73 hR hu hΩ hx hy hxy' hxc hxd hyc hyd hcd hpt (exc_of_coord hix hiy hui)
  · obtain ⟨y0, hf, he, hc, hd⟩ := hpt
    refine crease_row73 hR hu hΩ hy hx hxy'.symm hyc hyd hxc hxd hcd
      ⟨y0, hf, he.symm, ?_, ?_⟩ (exc_of_coord hiy hix hui)
    · rw [← he]
      exact hc
    · rw [← he]
      exact hd

/-! ## The four zero-sum rows of a star -/

lemma rootRow_swap {nt : ZNet 4 7 3} {a b : Fin 4} {j : Fin 7} (h : RootRow nt a b j) :
    RootRow nt b a j :=
  ⟨h.1, h.2.2.1, h.2.1, fun i hib hia => h.2.2.2 i hia hib⟩

lemma five_le_card {nt : ZNet 4 7 3} {j1 j2 j3 j4 j5 : Fin 7} (h1 : nt.s j1 = 0)
    (h2 : nt.s j2 = 0) (h3 : nt.s j3 = 0) (h4 : nt.s j4 = 0) (h5 : nt.s j5 = 0)
    (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h14 : j1 ≠ j4) (h15 : j1 ≠ j5) (h23 : j2 ≠ j3)
    (h24 : j2 ≠ j4) (h25 : j2 ≠ j5) (h34 : j3 ≠ j4) (h35 : j3 ≠ j5) (h45 : j4 ≠ j5) :
    5 ≤ (Finset.univ.filter fun j => nt.s j = 0).card := by
  have hsub : ({j1, j2, j3, j4, j5} : Finset (Fin 7)) ⊆
      Finset.univ.filter fun j => nt.s j = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hj with h | h | h | h | h <;> rw [h] <;> assumption
  have n1 : j1 ∉ ({j2, j3, j4, j5} : Finset (Fin 7)) := by simp [h12, h13, h14, h15]
  have n2 : j2 ∉ ({j3, j4, j5} : Finset (Fin 7)) := by simp [h23, h24, h25]
  have n3 : j3 ∉ ({j4, j5} : Finset (Fin 7)) := by simp [h34, h35]
  have hcard : ({j1, j2, j3, j4, j5} : Finset (Fin 7)).card = 5 := by
    rw [Finset.card_insert_of_not_mem n1, Finset.card_insert_of_not_mem n2,
      Finset.card_insert_of_not_mem n3, Finset.card_doubleton h45]
  have hle := Finset.card_le_of_subset hsub
  rw [hcard] at hle
  exact hle

/-- **The cross pair `(z', w1)` of a star is free**: with four zero-sum rows, the frame rows of
`{z, z'}`, `{w1, w2}` and the root rows of `{z, w1}`, `{z, w2}` are all of them. -/
lemma star_free {nt : ZNet 4 7 3} {z z' w1 w2 : Fin 4} (hzz' : z ≠ z') (hzw1 : z ≠ w1)
    (hzw2 : z ≠ w2) (hz'w1 : z' ≠ w1) (hz'w2 : z' ≠ w2) (hw12 : w1 ≠ w2)
    (hz : (Finset.univ.filter fun j => nt.s j = 0).card = 4) {j1 j2 j3 j4 : Fin 7}
    (hj1 : RootRow nt z z' j1) (hj2 : RootRow nt w1 w2 j2) (hj3 : RootRow nt z w1 j3)
    (hj4 : RootRow nt z w2 j4) : WipNormal73z2.C73.FreePair nt z' w1 z w2 := by
  by_contra h
  obtain ⟨j5, hj5⟩ := rootRow_of_not_freePair hz'w1 hzz'.symm hz'w2 hzw1.symm hw12 hzw2 h
  have h5 := five_le_card hj1.1 hj2.1 hj3.1 hj4.1 hj5.1
    (hj1.ne hj2 w1 hzw1.symm hz'w1.symm (Or.inl rfl))
    (hj1.ne hj3 w1 hzw1.symm hz'w1.symm (Or.inr rfl))
    (hj1.ne hj4 w2 hzw2.symm hz'w2.symm (Or.inr rfl))
    (hj1.ne hj5 w1 hzw1.symm hz'w1.symm (Or.inr rfl))
    (hj2.ne hj3 z hzw1 hzw2 (Or.inl rfl))
    (hj2.ne hj4 z hzw1 hzw2 (Or.inl rfl))
    (hj2.ne hj5 z' hz'w1 hz'w2 (Or.inl rfl))
    (hj3.ne hj4 w2 hzw2.symm hw12.symm (Or.inr rfl))
    (hj3.ne hj5 z' hzz'.symm hz'w1 (Or.inl rfl))
    (hj4.ne hj5 z' hzz'.symm hz'w2 (Or.inl rfl))
  rw [hz] at h5
  norm_num at h5

/-- Coordinates of the exceptional form `λ e_a - (1 + λ) e_b`. -/
lemma excv_apply (lam : ℝ) (a b i : Fin 4) :
    (lam • unitVec a - (1 + lam) • unitVec b : Point 4) i =
      lam * (if i = a then 1 else 0) - (1 + lam) * (if i = b then 1 else 0) := rfl

/-! ## The linked case -/

/-- **The linked star case with `λ > 0`**: `u_b - u_a = λ (e_z' - e_v1)`. -/
theorem star_link_core {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    {a b k : Fin 7} (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k)
    (hsg : (0 < net.val.toZ.s a ∧ 0 < net.val.toZ.s b ∧ net.val.toZ.s k < 0) ∨
      (net.val.toZ.s a < 0 ∧ net.val.toZ.s b < 0 ∧ 0 < net.val.toZ.s k))
    (hcov : ∀ j, net.val.toZ.s j ≠ 0 → j = a ∨ j = b ∨ j = k)
    (hk : fhat net.val.toZ k ∈ segment ℝ (fhat net.val.toZ a) (fhat net.val.toZ b))
    (hSeg : SegFacets net.val.toZ (fhat net.val.toZ a) (fhat net.val.toZ b))
    {z z' v1 v2 : Fin 4} (hzz' : z ≠ z') (hzv1 : z ≠ v1) (hzv2 : z ≠ v2) (hz'v1 : z' ≠ v1)
    (hz'v2 : z' ≠ v2) (hv12 : v1 ≠ v2)
    (hX1 : CrossPos p q r s z v1) (hX2 : CrossPos p q r s z v2) (hX3 : CrossPos p q r s z' v1)
    (hX4 : CrossPos p q r s z' v2)
    (hf1 : WipNormal73z2.C73.FreePair net.val.toZ z' v1 z v2)
    (hf2 : WipNormal73z2.C73.FreePair net.val.toZ z' v2 z v1)
    {lam : ℝ} (hlam : 0 < lam)
    (hdiff : fhat net.val.toZ b = fhat net.val.toZ a + lam • (unitVec z' - unitVec v1)) :
    CorrZero73 net c ∨ StarInv net c z' ∨ StarS1 net m z' v1 v2 := by
  classical
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, hTc, -, -, -, -, -, -, -, -, -, -⟩ := hR'
  have hsa : net.val.toZ.s a ≠ 0 := by
    rcases hsg with ⟨h, -, -⟩ | ⟨h, -, -⟩
    · exact h.ne'
    · exact h.ne
  have hsb : net.val.toZ.s b ≠ 0 := by
    rcases hsg with ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact h.ne'
    · exact h.ne
  have hoff : ∀ j, j ≠ a → j ≠ b → j ≠ k → net.val.toZ.s j = 0 := by
    intro j h1 h2 h3
    by_contra hj
    rcases hcov j hj with h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
  have hsumf : ∀ j, net.val.toZ.s j ≠ 0 → fhat net.val.toZ j z + fhat net.val.toZ j z' +
      fhat net.val.toZ j v1 + fhat net.val.toZ j v2 = -1 := by
    intro j hj
    have h := sum_fhat net.val.toZ j hj
    rwa [sum4 z z' v1 v2 hzz' hzv1 hzv2 hz'v1 hz'v2 hv12] at h
  -- every class is `u_a + t (e_z' - e_v1)`
  have hrep : ∀ j, net.val.toZ.s j ≠ 0 → ∃ t : ℝ,
      fhat net.val.toZ j = fhat net.val.toZ a + t • (unitVec z' - unitVec v1) := by
    intro j hj
    rcases hcov j hj with h | h | h <;> rw [h]
    · exact ⟨0, by rw [zero_smul, add_zero]⟩
    · exact ⟨lam, hdiff⟩
    · obtain ⟨θ1, θ2, -, -, hθ, he⟩ := hk
      refine ⟨θ2 * lam, ?_⟩
      rw [← he, hdiff]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [show θ1 = 1 - θ2 by linarith]
      ring
  have hshz : ∀ j, net.val.toZ.s j ≠ 0 → fhat net.val.toZ j z = fhat net.val.toZ a z := by
    intro j hj
    obtain ⟨t, ht⟩ := hrep j hj
    rw [ht, dvec_apply, if_neg hzz', if_neg hzv1]
    ring
  have hshv2 : ∀ j, net.val.toZ.s j ≠ 0 → fhat net.val.toZ j v2 = fhat net.val.toZ a v2 := by
    intro j hj
    obtain ⟨t, ht⟩ := hrep j hj
    rw [ht, dvec_apply, if_neg hz'v2.symm, if_neg hv12.symm]
    ring
  have hsv1 : ∀ j j', net.val.toZ.s j ≠ 0 → net.val.toZ.s j' ≠ 0 →
      fhat net.val.toZ j v1 = fhat net.val.toZ j' v1 →
      fhat net.val.toZ j = fhat net.val.toZ j' := by
    intro j j' hj hj' he
    obtain ⟨t, ht⟩ := hrep j hj
    obtain ⟨t', ht'⟩ := hrep j' hj'
    rw [ht, ht'] at he ⊢
    rw [dvec_apply, dvec_apply, if_neg hz'v1.symm, if_pos rfl] at he
    have : t = t' := by linarith
    rw [this]
  -- a class negative at `z` or at `v1` is killed through `(z', v2)`
  have kill : ∀ j0, net.val.toZ.s j0 ≠ 0 →
      (fhat net.val.toZ j0 z < 0 ∨ fhat net.val.toZ j0 v1 < 0) →
      Omega net.val.toZ c (fhat net.val.toZ j0) = 0 := by
    intro j0 hs0 hneg
    exact visible_kill' hR hnp hX4 hz'v2 hzz'.symm hz'v1 hzv2.symm hv12.symm hzv1 hf2 hs0 hneg
      (fun j hj _ h2 => hsv1 j j0 hj hs0 h2)
  -- `Z < 0`
  by_cases hZ : fhat net.val.toZ a z < 0
  · left
    intro j0 hs0
    exact kill j0 hs0 (Or.inl (by rw [hshz j0 hs0]; exact hZ))
  push_neg at hZ
  -- `Z ≥ 0` and `W ≥ 0`
  by_cases hW : 0 ≤ fhat net.val.toZ a v2
  · right
    left
    intro j hj hΩ i hi
    rcases cover4 z z' v1 v2 hzz' hzv1 hzv2 hz'v1 hz'v2 hv12 i with h | h | h | h <;> rw [h]
    · rw [hshz j hj]
      exact hZ
    · exact absurd h hi
    · by_contra hneg
      push_neg at hneg
      exact hΩ (kill j hj (Or.inr hneg))
    · rw [hshv2 j hj]
      exact hW
  push_neg at hW
  -- `Z ≥ 0 > W`: the visible sum over all classes vanishes
  have hvis : ∑ j, net.val.toZ.W c j * |net.val.toZ.s j| = 0 :=
    visible_total' hR hnp hX3 hz'v1 hz'v2 hzz'.symm hv12 hzv1.symm hzv2.symm
      (freePair_swap34.1 hf1) (fhat net.val.toZ a) hW (fun j hj => ⟨hshv2 j hj, hshz j hj⟩)
  have hvis3 : net.val.toZ.W c a * |net.val.toZ.s a| + net.val.toZ.W c b * |net.val.toZ.s b| +
      net.val.toZ.W c k * |net.val.toZ.s k| = 0 := by
    have h3 := sum_three73 (f := fun j => net.val.toZ.W c j * |net.val.toZ.s j|) hab hak hbk
      (fun j h1 h2 h3 => by
        show net.val.toZ.W c j * |net.val.toZ.s j| = 0
        rw [hoff j h1 h2 h3, abs_zero, mul_zero])
    exact h3.symm.trans hvis
  have hT3 : net.val.toZ.W c a * pick (net.val.toZ.s a) (net.val.toZ.s a) 0 +
      net.val.toZ.W c b * pick (net.val.toZ.s b) (net.val.toZ.s b) 0 +
      net.val.toZ.W c k * pick (net.val.toZ.s k) (net.val.toZ.s k) 0 = 0 := by
    have h3 := sum_three73
      (f := fun j => net.val.toZ.W c j * pick (net.val.toZ.s j) (net.val.toZ.s j) 0) hab hak hbk
      (fun j h1 h2 h3 => by
        show net.val.toZ.W c j * pick (net.val.toZ.s j) (net.val.toZ.s j) 0 = 0
        rw [pick_zero (hoff j h1 h2 h3), mul_zero])
    exact h3.symm.trans hTc
  have hω : net.val.toZ.W c k * |net.val.toZ.s k| = 0 ∧
      net.val.toZ.W c a * |net.val.toZ.s a| + net.val.toZ.W c b * |net.val.toZ.s b| = 0 := by
    rcases hsg with ⟨ha, hb, hk'⟩ | ⟨ha, hb, hk'⟩
    · rw [pick_pos ha, pick_pos hb, pick_neg hk'] at hT3
      rw [abs_of_pos ha, abs_of_pos hb] at hvis3 ⊢
      constructor <;> linarith
    · rw [pick_neg ha, pick_neg hb, pick_pos hk'] at hT3
      rw [abs_of_pos hk'] at hvis3 ⊢
      constructor <;> linarith
  have hΩform : ∀ u, Omega net.val.toZ c u =
      net.val.toZ.W c a * (if net.val.toZ.s a ≠ 0 ∧ fhat net.val.toZ a = u then
        |net.val.toZ.s a| else 0) +
      net.val.toZ.W c b * (if net.val.toZ.s b ≠ 0 ∧ fhat net.val.toZ b = u then
        |net.val.toZ.s b| else 0) +
      net.val.toZ.W c k * (if net.val.toZ.s k ≠ 0 ∧ fhat net.val.toZ k = u then
        |net.val.toZ.s k| else 0) := by
    intro u
    unfold Omega
    exact sum_three73 hab hak hbk (fun j h1 h2 h3 => by
      rw [if_neg (fun h => h.1 (hoff j h1 h2 h3)), mul_zero])
  have hfab : fhat net.val.toZ b ≠ fhat net.val.toZ a := by
    intro h
    have h' := congrFun h z'
    rw [hdiff, dvec_apply, if_pos rfl, if_neg hz'v1] at h'
    linarith
  have hkz : ∀ u, net.val.toZ.W c k * (if net.val.toZ.s k ≠ 0 ∧ fhat net.val.toZ k = u then
      |net.val.toZ.s k| else 0) = 0 := by
    intro u
    split_ifs
    · exact hω.1
    · exact mul_zero _
  have hΩa : Omega net.val.toZ c (fhat net.val.toZ a) = net.val.toZ.W c a * |net.val.toZ.s a| := by
    rw [hΩform, if_pos ⟨hsa, rfl⟩, if_neg (fun h => hfab h.2), hkz]
    ring
  have hΩb : Omega net.val.toZ c (fhat net.val.toZ b) = net.val.toZ.W c b * |net.val.toZ.s b| := by
    rw [hΩform, if_neg (fun h => hfab h.2.symm), if_pos ⟨hsb, rfl⟩, hkz]
    ring
  -- `ω_a = 0`: all weights vanish
  by_cases hωa : net.val.toZ.W c a * |net.val.toZ.s a| = 0
  · left
    have hall : ∀ j, net.val.toZ.W c j * |net.val.toZ.s j| = 0 := by
      intro j
      by_cases hj : net.val.toZ.s j = 0
      · rw [hj, abs_zero, mul_zero]
      rcases hcov j hj with h | h | h <;> rw [h]
      · exact hωa
      · linarith [hω.2]
      · exact hω.1
    intro j0 _
    unfold Omega
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs
    · exact hall j
    · exact mul_zero _
  -- `ω_a ≠ 0`: `StarS1`
  right
  right
  have hΩa0 : Omega net.val.toZ c (fhat net.val.toZ a) ≠ 0 := by
    rw [hΩa]
    exact hωa
  have hΩb0 : Omega net.val.toZ c (fhat net.val.toZ b) ≠ 0 := by
    rw [hΩb]
    intro h
    apply hωa
    linarith [hω.2]
  have hcl := (roles73_clauses hR).2.2
  obtain ⟨-, -, -, hS4, hS5, -, -, -⟩ := hSeg
  have hfa : ∀ x : Point 4, x z' < x v1 →
      OnFacet net.val.toZ (fhat net.val.toZ a) (x + diag (lin (fhat net.val.toZ a) x)) := by
    intro x hx
    refine (hS4 x).2 (Or.inr ?_)
    rw [hdiff, lin_dvec]
    have := mul_neg_of_pos_of_neg hlam (sub_neg.2 hx)
    linarith
  have hfb : ∀ x : Point 4, x v1 < x z' →
      OnFacet net.val.toZ (fhat net.val.toZ b) (x + diag (lin (fhat net.val.toZ b) x)) := by
    intro x hx
    refine (hS5 x).2 (Or.inr ?_)
    rw [hdiff, lin_dvec]
    have := mul_pos hlam (sub_pos.2 hx)
    linarith
  -- the one-sided clause at the vertex points
  have hva : fhat net.val.toZ a z' = 0 := by
    by_contra h0
    apply hΩa0
    refine hcl (fhat net.val.toZ a) z' (sum_fhat _ a hsa) ?_ h0
    have h := hfa (-unitVec z') (by
      show -(unitVec z' z' : ℝ) < -(unitVec z' v1)
      rw [uv_apply, uv_apply, if_pos rfl, if_neg hz'v1.symm]
      norm_num)
    rwa [lin_neg_right, lin_unitVec] at h
  have hvb : fhat net.val.toZ b v1 = 0 := by
    by_contra h0
    apply hΩb0
    refine hcl (fhat net.val.toZ b) v1 (sum_fhat _ b hsb) ?_ h0
    have h := hfb (-unitVec v1) (by
      show -(unitVec v1 v1 : ℝ) < -(unitVec v1 z')
      rw [uv_apply, uv_apply, if_pos rfl, if_neg hz'v1]
      norm_num)
    rwa [lin_neg_right, lin_unitVec] at h
  have hbv1 : fhat net.val.toZ b v1 = fhat net.val.toZ a v1 - lam := by
    rw [hdiff, dvec_apply, if_neg hz'v1.symm, if_pos rfl]
    ring
  have hav1 : fhat net.val.toZ a v1 = lam := by linarith
  -- the row of `m` on the piece `(z, v1)` of the facet of `u_a`
  obtain ⟨j5, hs5, hW5, hA5, hc5, hd5⟩ := crease_row73' hR (sum_fhat _ a hsa) hΩa0 hX1 hzv1 hzz'
    hzv2 hz'v1.symm hv12 hz'v2
    (hpt_of (pt2 z' v2 (-1) (-1)) (hfa _ (by rw [pt2_i, pt2_o hz'v1.symm hv12]; norm_num))
      (by rw [pt2_o hzz' hzv2, pt2_o hz'v1.symm hv12])
      (by rw [pt2_i, pt2_o hzz' hzv2]; norm_num)
      (by rw [pt2_j hz'v2.symm, pt2_o hzz' hzv2]; norm_num))
    (i := v2) hzv2.symm hv12.symm hW.ne
  -- the row of `m` on the piece `(z, v2)` of the facet of `u_a`
  obtain ⟨j6, hs6, hW6, hA6, hc6, hd6⟩ := crease_row73' hR (sum_fhat _ a hsa) hΩa0 hX2 hzv2 hzz'
    hzv1 hz'v2.symm hv12.symm hz'v1
    (hpt_of (pt2 z' v1 (-2) (-1)) (hfa _ (by rw [pt2_i, pt2_j hz'v1.symm]; norm_num))
      (by rw [pt2_o hzz' hzv1, pt2_o hz'v2.symm hv12.symm])
      (by rw [pt2_i, pt2_o hzz' hzv1]; norm_num)
      (by rw [pt2_j hz'v1.symm, pt2_o hzz' hzv1]; norm_num))
    (i := v1) hzv1.symm hv12 (by rw [hav1]; exact hlam.ne')
  -- the free piece `(z', v2)` of the facet of `u_b` forces `Z = 0`
  have hZ0 : fhat net.val.toZ a z = 0 := by
    by_contra hZ0
    have hbz : fhat net.val.toZ b z = fhat net.val.toZ a z := hshz b hsb
    obtain ⟨j, hs, -, hA, hc, hd⟩ := crease_row73' hR (sum_fhat _ b hsb) hΩb0 hX4 hz'v2
      hzz'.symm hz'v1 hzv2.symm hv12.symm hzv1
      (hpt_of (pt2 z v1 (-1) (-1))
        (hfb _ (by rw [pt2_j hzv1.symm, pt2_o hzz'.symm hz'v1]; norm_num))
        (by rw [pt2_o hzz'.symm hz'v1, pt2_o hzv2.symm hv12.symm])
        (by rw [pt2_i, pt2_o hzz'.symm hz'v1]; norm_num)
        (by rw [pt2_j hzv1.symm, pt2_o hzz'.symm hz'v1]; norm_num))
      (i := z) hzz' hzv2 (by rw [hbz]; exact hZ0)
    exact not_free_of_row hz'v2 hzz'.symm hz'v1 hzv2.symm hv12.symm hzv1 hs hA hc hd hf2
  -- the two extreme classes
  have hav2 : fhat net.val.toZ a v2 = -1 - lam := by
    have := hsumf a hsa
    linarith
  have hua : fhat net.val.toZ a = lam • unitVec v1 - (1 + lam) • unitVec v2 := by
    funext i
    rw [excv_apply]
    rcases cover4 z z' v1 v2 hzz' hzv1 hzv2 hz'v1 hz'v2 hv12 i with h | h | h | h <;> rw [h]
    · rw [if_neg hzv1, if_neg hzv2, hZ0]
      ring
    · rw [if_neg hz'v1, if_neg hz'v2, hva]
      ring
    · rw [if_pos rfl, if_neg hv12, hav1]
      ring
    · rw [if_neg hv12.symm, if_pos rfl, hav2]
      ring
  have hub : fhat net.val.toZ b = lam • unitVec z' - (1 + lam) • unitVec v2 := by
    rw [hdiff, hua]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hk' := hk
  rw [hua, hub] at hk'
  refine ⟨lam, v1, v2, hlam, Or.inl ⟨rfl, rfl⟩, ?_, ⟨a, hsa, hua⟩, ⟨b, hsb, hub⟩,
    ⟨j5, hs5, hW5, hA5, hc5, hd5⟩, ⟨j6, hs6, hW6, hA6, hc6, hd6⟩⟩
  intro j hj
  rcases hcov j hj with h | h | h <;> rw [h]
  · rw [hua]
    exact left_mem_segment ℝ _ _
  · rw [hub]
    exact right_mem_segment ℝ _ _
  · exact hk'

/-- **The linked star case.** Two distinct classes agree at `(z, v2)`. -/
theorem star_link {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    {a b k : Fin 7} (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k)
    (hsg : (0 < net.val.toZ.s a ∧ 0 < net.val.toZ.s b ∧ net.val.toZ.s k < 0) ∨
      (net.val.toZ.s a < 0 ∧ net.val.toZ.s b < 0 ∧ 0 < net.val.toZ.s k))
    (hcov : ∀ j, net.val.toZ.s j ≠ 0 → j = a ∨ j = b ∨ j = k)
    (hk : fhat net.val.toZ k ∈ segment ℝ (fhat net.val.toZ a) (fhat net.val.toZ b))
    (hSeg : SegFacets net.val.toZ (fhat net.val.toZ a) (fhat net.val.toZ b))
    {z z' v1 v2 : Fin 4} (hzz' : z ≠ z') (hzv1 : z ≠ v1) (hzv2 : z ≠ v2) (hz'v1 : z' ≠ v1)
    (hz'v2 : z' ≠ v2) (hv12 : v1 ≠ v2)
    (hX1 : CrossPos p q r s z v1) (hX2 : CrossPos p q r s z v2) (hX3 : CrossPos p q r s z' v1)
    (hX4 : CrossPos p q r s z' v2)
    (hf1 : WipNormal73z2.C73.FreePair net.val.toZ z' v1 z v2)
    (hf2 : WipNormal73z2.C73.FreePair net.val.toZ z' v2 z v1)
    {j1 j2 : Fin 7} (hs1 : net.val.toZ.s j1 ≠ 0) (hs2 : net.val.toZ.s j2 ≠ 0)
    (he1 : fhat net.val.toZ j1 z = fhat net.val.toZ j2 z)
    (he2 : fhat net.val.toZ j1 v2 = fhat net.val.toZ j2 v2)
    (hne : fhat net.val.toZ j1 ≠ fhat net.val.toZ j2) :
    CorrZero73 net c ∨ StarInv net c z' ∨ StarS1 net m z' v1 v2 := by
  have hsa : net.val.toZ.s a ≠ 0 := by
    rcases hsg with ⟨h, -, -⟩ | ⟨h, -, -⟩
    · exact h.ne'
    · exact h.ne
  have hsb : net.val.toZ.s b ≠ 0 := by
    rcases hsg with ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact h.ne'
    · exact h.ne
  have hrep : ∀ j, net.val.toZ.s j ≠ 0 → ∃ t : ℝ,
      fhat net.val.toZ j = fhat net.val.toZ a + t • (fhat net.val.toZ b - fhat net.val.toZ a) := by
    intro j hj
    rcases hcov j hj with h | h | h <;> rw [h]
    · exact ⟨0, by rw [zero_smul, add_zero]⟩
    · exact ⟨1, by rw [one_smul, add_sub_cancel'_right]⟩
    · obtain ⟨θ1, θ2, -, -, hθ, he⟩ := hk
      refine ⟨θ2, ?_⟩
      rw [← he]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [show θ1 = 1 - θ2 by linarith]
      ring
  obtain ⟨t1, ht1⟩ := hrep j1 hs1
  obtain ⟨t2, ht2⟩ := hrep j2 hs2
  have ht : t1 ≠ t2 := fun h => hne (by rw [ht1, ht2, h])
  have hw : ∀ i, fhat net.val.toZ j1 i - fhat net.val.toZ j2 i =
      (t1 - t2) * (fhat net.val.toZ b i - fhat net.val.toZ a i) := by
    intro i
    rw [ht1, ht2]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hzero : ∀ i, fhat net.val.toZ j1 i = fhat net.val.toZ j2 i →
      fhat net.val.toZ b i - fhat net.val.toZ a i = 0 := by
    intro i he
    have h := hw i
    rw [he, sub_self] at h
    rcases mul_eq_zero.1 h.symm with h' | h'
    · exact absurd (sub_eq_zero.1 h') ht
    · exact h'
  have hwz := hzero z he1
  have hwv2 := hzero v2 he2
  have hsum0 : (fhat net.val.toZ b z' - fhat net.val.toZ a z') +
      (fhat net.val.toZ b v1 - fhat net.val.toZ a v1) = 0 := by
    have h1 := sum_fhat net.val.toZ a hsa
    have h2 := sum_fhat net.val.toZ b hsb
    rw [sum4 z z' v1 v2 hzz' hzv1 hzv2 hz'v1 hz'v2 hv12] at h1 h2
    linarith
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = fhat net.val.toZ b z' - fhat net.val.toZ a z' :=
    ⟨_, rfl⟩
  have hlam0 : lam ≠ 0 := by
    intro h0
    apply hne
    have hw0 : fhat net.val.toZ b - fhat net.val.toZ a = 0 := by
      funext i
      show fhat net.val.toZ b i - fhat net.val.toZ a i = 0
      rcases cover4 z z' v1 v2 hzz' hzv1 hzv2 hz'v1 hz'v2 hv12 i with h | h | h | h <;> rw [h]
      · exact hwz
      · linarith
      · linarith
      · exact hwv2
    rw [ht1, ht2, hw0, smul_zero, smul_zero]
  have hdiff : fhat net.val.toZ b = fhat net.val.toZ a + lam • (unitVec z' - unitVec v1) := by
    funext i
    rw [dvec_apply]
    rcases cover4 z z' v1 v2 hzz' hzv1 hzv2 hz'v1 hz'v2 hv12 i with h | h | h | h <;> rw [h]
    · rw [if_neg hzz', if_neg hzv1]
      linarith
    · rw [if_pos rfl, if_neg hz'v1]
      linarith
    · rw [if_neg hz'v1.symm, if_pos rfl]
      linarith
    · rw [if_neg hz'v2.symm, if_neg hv12.symm]
      linarith
  rcases lt_or_gt_of_ne hlam0 with hneg | hpos
  · -- swap `a` and `b`
    refine star_link_core hR hnp hab.symm hbk hak ?_ ?_ ?_ (segFacets_symm hSeg) hzz' hzv1 hzv2
      hz'v1 hz'v2 hv12 hX1 hX2 hX3 hX4 hf1 hf2 (lam := -lam) (by linarith) ?_
    · rcases hsg with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h2, h1, h3⟩
      · exact Or.inr ⟨h2, h1, h3⟩
    · intro j hj
      rcases hcov j hj with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rw [segment_symm]
      exact hk
    · funext i
      have h := congrFun hdiff i
      rw [dvec_apply] at h ⊢
      linear_combination (-1 : ℝ) * h
  · exact star_link_core hR hnp hab hak hbk hsg hcov hk hSeg hzz' hzv1 hzv2 hz'v1 hz'v2 hv12
      hX1 hX2 hX3 hX4 hf1 hf2 hpos hdiff

/-! ## The step theorem -/

/-- **`z = 4` star roots** (step `a5c`): `Ω_c ≡ 0`, or every class with `Ω_c ≠ 0` is invisible
(nonnegative off `z'`), or the classes form the segment `StarS1` and `m` reads both junk rows. -/
theorem star_reduce (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 4) {z z' w1 w2 : Fin 4}
    (hzz : (z = p ∧ z' = q ∧ w1 = r ∧ w2 = s) ∨ (z = r ∧ z' = s ∧ w1 = p ∧ w2 = q))
    (hst : ¬ WipNormal73z2.C73.FreePair net.val.toZ z w1 z' w2 ∧ ¬ WipNormal73z2.C73.FreePair net.val.toZ z w2 z' w1) :
    CorrZero73 net c ∨ StarInv net c z' ∨ StarS1 net m z' w1 w2 := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  have hd : z ≠ z' ∧ z ≠ w1 ∧ z ≠ w2 ∧ z' ≠ w1 ∧ z' ≠ w2 ∧ w1 ≠ w2 := by
    rcases hzz with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> rw [h1, h2, h3, h4]
    · exact ⟨hpq, hpr, hps, hqr, hqs, hrs⟩
    · exact ⟨hrs, hpr.symm, hqr.symm, hps.symm, hqs.symm, hpq⟩
  obtain ⟨hzz', hzw1, hzw2, hz'w1, hz'w2, hw12⟩ := hd
  have hX : CrossPos p q r s z w1 ∧ CrossPos p q r s z w2 ∧ CrossPos p q r s z' w1 ∧
      CrossPos p q r s z' w2 := by
    unfold CrossPos
    rcases hzz with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> rw [h1, h2, h3, h4] <;> simp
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
  have hf1 : WipNormal73z2.C73.FreePair net.val.toZ z' w1 z w2 :=
    star_free hzz' hzw1 hzw2 hz'w1 hz'w2 hw12 hz' hj1 hj2 hj3 hj4
  have hf2 : WipNormal73z2.C73.FreePair net.val.toZ z' w2 z w1 :=
    star_free hzz' hzw2 hzw1 hz'w2 hz'w1 hw12.symm hz' hj1 (rootRow_swap hj2) hj4 hj3
  obtain ⟨a, b, k, hab, hak, hbk, hsg, hcov, hk, hSeg⟩ := z4_facets net hz
  -- a link at `(z, w2)`
  by_cases hl1 : ∃ j1 j2 : Fin 7, net.val.toZ.s j1 ≠ 0 ∧ net.val.toZ.s j2 ≠ 0 ∧
      fhat net.val.toZ j1 z = fhat net.val.toZ j2 z ∧
      fhat net.val.toZ j1 w2 = fhat net.val.toZ j2 w2 ∧ fhat net.val.toZ j1 ≠ fhat net.val.toZ j2
  · obtain ⟨i1, i2, hs1, hs2, he1, he2, hne⟩ := hl1
    exact star_link hR hnp hab hak hbk hsg hcov hk hSeg hzz' hzw1 hzw2 hz'w1 hz'w2 hw12
      hX.1 hX.2.1 hX.2.2.1 hX.2.2.2 hf1 hf2 hs1 hs2 he1 he2 hne
  -- a link at `(z, w1)`
  by_cases hl2 : ∃ j1 j2 : Fin 7, net.val.toZ.s j1 ≠ 0 ∧ net.val.toZ.s j2 ≠ 0 ∧
      fhat net.val.toZ j1 z = fhat net.val.toZ j2 z ∧
      fhat net.val.toZ j1 w1 = fhat net.val.toZ j2 w1 ∧ fhat net.val.toZ j1 ≠ fhat net.val.toZ j2
  · obtain ⟨i1, i2, hs1, hs2, he1, he2, hne⟩ := hl2
    rcases star_link hR hnp hab hak hbk hsg hcov hk hSeg hzz' hzw2 hzw1 hz'w2 hz'w1 hw12.symm
      hX.2.1 hX.1 hX.2.2.2 hX.2.2.1 hf2 hf1 hs1 hs2 he1 he2 hne with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (starS1_swap h))
  -- no link: every visible class is killed
  right
  left
  intro j0 hs0 hΩ i hi
  by_contra hneg
  push_neg at hneg
  apply hΩ
  have hsing1 : ∀ j, net.val.toZ.s j ≠ 0 → fhat net.val.toZ j z = fhat net.val.toZ j0 z →
      fhat net.val.toZ j w2 = fhat net.val.toZ j0 w2 →
      fhat net.val.toZ j = fhat net.val.toZ j0 := by
    intro j hj h1 h2
    by_contra hne
    exact hl1 ⟨j, j0, hj, hs0, h1, h2, hne⟩
  have hsing2 : ∀ j, net.val.toZ.s j ≠ 0 → fhat net.val.toZ j z = fhat net.val.toZ j0 z →
      fhat net.val.toZ j w1 = fhat net.val.toZ j0 w1 →
      fhat net.val.toZ j = fhat net.val.toZ j0 := by
    intro j hj h1 h2
    by_contra hne
    exact hl2 ⟨j, j0, hj, hs0, h1, h2, hne⟩
  rcases cover4 z z' w1 w2 hzz' hzw1 hzw2 hz'w1 hz'w2 hw12 i with h | h | h | h
  · rw [h] at hneg
    exact visible_kill' hR hnp hX.2.2.1 hz'w1 hzz'.symm hz'w2 hzw1.symm hw12 hzw2 hf1 hs0
      (Or.inl hneg) hsing1
  · exact absurd h hi
  · rw [h] at hneg
    exact visible_kill' hR hnp hX.2.2.2 hz'w2 hzz'.symm hz'w1 hzw2.symm hw12.symm hzw1 hf2 hs0
      (Or.inr hneg) hsing2
  · rw [h] at hneg
    exact visible_kill' hR hnp hX.2.2.1 hz'w1 hzz'.symm hz'w2 hzw1.symm hw12 hzw2 hf1 hs0
      (Or.inr hneg) hsing1

end MaxCaterpillar.Fiber.WipRelay73

#print axioms MaxCaterpillar.Fiber.WipRelay73.star_reduce
