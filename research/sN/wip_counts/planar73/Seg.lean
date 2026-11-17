import research.sN.wip_counts.planar73.s73.MirrorFamily

/-! # Segment lemmas for the planar base identity

* `seg_pos`, `seg_neg` : the two-ReLU interval lemma (Dereich–Kassing, Cheridito–Jentzen–
  Rossmannek) on a segment `t ∈ (0,1)` with affine data: if `relu G - relu H = F` and `F > 0`
  on the open segment, then `H` has one sign on the closed segment and the identity is
  `G = F` (`H ≤ 0`) or `G - H = F` (`H ≥ 0`); symmetrically for `F < 0`.
* `pG`, `PlanarId` : the planar base preactivation
  `c₁ σ(y-z) + c₄ σ(z) + c₅ σ(-z) + c₇ σ(r₂ y + r₃ z)` and the planar base identity.
* `planar_seg_pos`, `planar_seg_neg` : the interval lemma along a segment of the plane on
  which every feature form has one sign.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipPlanar73.C73
  MaxCaterpillar.Fiber.WipPlanar73.R1S73

/-! ## The one-dimensional interval lemma -/

lemma pos_comb {Fu Fv : ℝ} (hu : 0 ≤ Fu) (hv : 0 ≤ Fv) (h : 0 < Fu + Fv) :
    ∀ t : ℝ, 0 < t → t < 1 → 0 < (1 - t) * Fu + t * Fv := by
  intro t ht0 ht1
  rcases hu.lt_or_eq with hu' | hu'
  · have h1 := mul_pos (by linarith : (0 : ℝ) < 1 - t) hu'
    have h2 := mul_nonneg ht0.le hv
    linarith
  · have hv' : 0 < Fv := by rw [← hu'] at h; linarith
    have h2 := mul_pos ht0 hv'
    rw [← hu']
    linarith

lemma neg_comb {Fu Fv : ℝ} (hu : Fu ≤ 0) (hv : Fv ≤ 0) (h : Fu + Fv < 0) :
    ∀ t : ℝ, 0 < t → t < 1 → (1 - t) * Fu + t * Fv < 0 := by
  intro t ht0 ht1
  have := pos_comb (Fu := -Fu) (Fv := -Fv) (by linarith) (by linarith) (by linarith) t ht0 ht1
  linarith

/-- No strict sign change of `H` along a segment on which `F > 0`. -/
lemma seg_no_switch {Gu Gv Hu Hv Fu Fv : ℝ}
    (hF : ∀ t : ℝ, 0 < t → t < 1 → 0 < (1 - t) * Fu + t * Fv)
    (hI : ∀ t : ℝ, 0 < t → t < 1 →
      relu ((1 - t) * Gu + t * Gv) - relu ((1 - t) * Hu + t * Hv) = (1 - t) * Fu + t * Fv)
    (hu : Hu < 0) (hv : 0 < Hv) : False := by
  have hd : Hu - Hv < 0 := by linarith
  obtain ⟨s, hsd, hs0, hs1⟩ : ∃ s : ℝ, s * (Hu - Hv) = Hu ∧ 0 < s ∧ s < 1 := by
    refine ⟨Hu / (Hu - Hv), div_mul_cancel Hu hd.ne, div_pos_of_neg_of_neg hu hd, ?_⟩
    rw [div_lt_one_of_neg hd]
    linarith
  have k1 := pos_branch (hI (s / 2) (by linarith) (by linarith))
    (hF (s / 2) (by linarith) (by linarith))
  have e1 : (1 - s / 2) * Hu + s / 2 * Hv = Hu / 2 := by linear_combination (-1 / 2 : ℝ) * hsd
  rw [e1, relu_of_nonpos (by linarith)] at k1
  have k2 := pos_branch (hI s hs0 hs1) (hF s hs0 hs1)
  have e2 : (1 - s) * Hu + s * Hv = 0 := by linear_combination (-1 : ℝ) * hsd
  rw [e2, relu_of_nonpos le_rfl] at k2
  have k3 := pos_branch (hI ((1 + s) / 2) (by linarith) (by linarith))
    (hF ((1 + s) / 2) (by linarith) (by linarith))
  have e3 : (1 - (1 + s) / 2) * Hu + (1 + s) / 2 * Hv = Hv / 2 := by
    linear_combination (-1 / 2 : ℝ) * hsd
  rw [e3, relu_of_nonneg (by linarith)] at k3
  have key : s * Hv / 2 = 0 := by linear_combination k2 - (1 - s) * k1 - s * k3
  have : 0 < s * Hv / 2 := by positivity
  linarith

/-- **Interval lemma, positive side.** -/
theorem seg_pos {Gu Gv Hu Hv Fu Fv : ℝ}
    (hF : ∀ t : ℝ, 0 < t → t < 1 → 0 < (1 - t) * Fu + t * Fv)
    (hI : ∀ t : ℝ, 0 < t → t < 1 →
      relu ((1 - t) * Gu + t * Gv) - relu ((1 - t) * Hu + t * Hv) = (1 - t) * Fu + t * Fv) :
    (Hu ≤ 0 ∧ Hv ≤ 0 ∧ Gu = Fu ∧ Gv = Fv) ∨
      (0 ≤ Hu ∧ 0 ≤ Hv ∧ Gu - Hu = Fu ∧ Gv - Hv = Fv) := by
  have flip : ∀ (X Y t : ℝ), (1 - (1 - t)) * X + (1 - t) * Y = (1 - t) * Y + t * X :=
    fun X Y t => by ring
  have hF' : ∀ t : ℝ, 0 < t → t < 1 → 0 < (1 - t) * Fv + t * Fu := fun t h0 h1 => by
    have := hF (1 - t) (by linarith) (by linarith)
    rwa [flip] at this
  have hI' : ∀ t : ℝ, 0 < t → t < 1 →
      relu ((1 - t) * Gv + t * Gu) - relu ((1 - t) * Hv + t * Hu) = (1 - t) * Fv + t * Fu :=
    fun t h0 h1 => by
      have := hI (1 - t) (by linarith) (by linarith)
      rwa [flip, flip, flip] at this
  have k1 := pos_branch (hI (1 / 3) (by norm_num) (by norm_num)) (hF (1 / 3) (by norm_num) (by norm_num))
  have k2 := pos_branch (hI (2 / 3) (by norm_num) (by norm_num)) (hF (2 / 3) (by norm_num) (by norm_num))
  have neg_case : Hu ≤ 0 → Hv ≤ 0 → (Hu ≤ 0 ∧ Hv ≤ 0 ∧ Gu = Fu ∧ Gv = Fv) := by
    intro hu hv
    rw [relu_of_nonpos (by linarith)] at k1 k2
    exact ⟨hu, hv, by linarith, by linarith⟩
  have pos_case : 0 ≤ Hu → 0 ≤ Hv → (0 ≤ Hu ∧ 0 ≤ Hv ∧ Gu - Hu = Fu ∧ Gv - Hv = Fv) := by
    intro hu hv
    rw [relu_of_nonneg (by linarith)] at k1 k2
    exact ⟨hu, hv, by linarith, by linarith⟩
  rcases le_total Hu 0 with hu | hu <;> rcases le_total Hv 0 with hv | hv
  · exact Or.inl (neg_case hu hv)
  · rcases hu.lt_or_eq with hu' | hu'
    · rcases hv.lt_or_eq with hv' | hv'
      · exact (seg_no_switch hF hI hu' hv').elim
      · exact Or.inl (neg_case hu hv'.symm.le)
    · exact Or.inr (pos_case hu'.symm.le hv)
  · rcases hv.lt_or_eq with hv' | hv'
    · rcases hu.lt_or_eq with hu' | hu'
      · exact (seg_no_switch hF' hI' hv' hu').elim
      · exact Or.inl (neg_case hu'.symm.le hv)
    · exact Or.inr (pos_case hu hv'.symm.le)
  · exact Or.inr (pos_case hu hv)

/-- **Interval lemma, negative side.** -/
theorem seg_neg {Gu Gv Hu Hv Fu Fv : ℝ}
    (hF : ∀ t : ℝ, 0 < t → t < 1 → (1 - t) * Fu + t * Fv < 0)
    (hI : ∀ t : ℝ, 0 < t → t < 1 →
      relu ((1 - t) * Gu + t * Gv) - relu ((1 - t) * Hu + t * Hv) = (1 - t) * Fu + t * Fv) :
    (Gu ≤ 0 ∧ Gv ≤ 0 ∧ Hu = -Fu ∧ Hv = -Fv) ∨
      (0 ≤ Gu ∧ 0 ≤ Gv ∧ Gu - Hu = Fu ∧ Gv - Hv = Fv) := by
  have := seg_pos (Gu := Hu) (Gv := Hv) (Hu := Gu) (Hv := Gv) (Fu := -Fu) (Fv := -Fv)
    (fun t h0 h1 => by have := hF t h0 h1; linarith)
    (fun t h0 h1 => by have := hI t h0 h1; linarith)
  rcases this with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h1, h2, h3, h4⟩
  · exact Or.inr ⟨h1, h2, by linarith, by linarith⟩

/-- Pointwise consequences of the identity. -/
lemma diff_ge {G H F : ℝ} (e : relu G - relu H = F) (hF : 0 < F) : F ≤ G - H := by
  have := pos_branch e hF
  have : H ≤ relu H := le_max_right _ _
  linarith

lemma diff_le {G H F : ℝ} (e : relu G - relu H = F) (hF : F < 0) : G - H ≤ F := by
  have := neg_branch e hF
  have : G ≤ relu G := le_max_right _ _
  linarith

/-! ## The planar base identity -/

/-- The planar base preactivation `c₁ σ(y-z) + c₄ σ(z) + c₅ σ(-z) + c₇ σ(r₂ y + r₃ z)`. -/
noncomputable def pG (c1 c4 c5 c7 r2 r3 y z : ℝ) : ℝ :=
  c1 * relu (y - z) + c4 * relu z + c5 * relu (-z) + c7 * relu (r2 * y + r3 * z)

/-- The planar base identity. -/
def PlanarId (g1 g4 g5 a h1 h4 h5 b r2 r3 : ℝ) : Prop :=
  ∀ y z : ℝ, relu (pG g1 g4 g5 a r2 r3 y z) - relu (pG h1 h4 h5 b r2 r3 y z) = max y z

lemma relu_eq_of {u v : ℝ} (h : u = v) (hv : 0 ≤ v) : relu u = v := by
  rw [h]
  exact relu_of_nonneg hv

lemma pG_eval {c1 c4 c5 c7 r2 r3 y z A B C D : ℝ} (hA : relu (y - z) = A) (hB : relu z = B)
    (hC : relu (-z) = C) (hD : relu (r2 * y + r3 * z) = D) :
    pG c1 c4 c5 c7 r2 r3 y z = c1 * A + c4 * B + c5 * C + c7 * D := by
  unfold pG
  rw [hA, hB, hC, hD]

lemma max_eq_relu_add (p q : ℝ) : max p q = relu (p - q) + q := by
  rw [max_comm]
  exact (relu_sub_add q p).symm

lemma pG_comb (c1 c4 c5 c7 r2 r3 uy uz vy vz t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (s1 : 0 ≤ (uy - uz) * (vy - vz)) (s2 : 0 ≤ uz * vz)
    (s3 : 0 ≤ (r2 * uy + r3 * uz) * (r2 * vy + r3 * vz)) :
    pG c1 c4 c5 c7 r2 r3 ((1 - t) * uy + t * vy) ((1 - t) * uz + t * vz) =
      (1 - t) * pG c1 c4 c5 c7 r2 r3 uy uz + t * pG c1 c4 c5 c7 r2 r3 vy vz := by
  unfold pG
  have e1 : (1 - t) * uy + t * vy - ((1 - t) * uz + t * vz) =
      (1 - t) * (uy - uz) + t * (vy - vz) := by ring
  have e2 : -((1 - t) * uz + t * vz) = (1 - t) * (-uz) + t * (-vz) := by ring
  have e3 : r2 * ((1 - t) * uy + t * vy) + r3 * ((1 - t) * uz + t * vz) =
      (1 - t) * (r2 * uy + r3 * uz) + t * (r2 * vy + r3 * vz) := by ring
  have s2' : 0 ≤ (-uz) * (-vz) := by rw [neg_mul_neg]; exact s2
  rw [e1, e2, e3, relu_comb s1 ht0 ht1, relu_comb s2 ht0 ht1, relu_comb s2' ht0 ht1,
    relu_comb s3 ht0 ht1]
  ring

lemma max_comb (uy uz vy vz t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (s1 : 0 ≤ (uy - uz) * (vy - vz)) :
    max ((1 - t) * uy + t * vy) ((1 - t) * uz + t * vz) =
      (1 - t) * max uy uz + t * max vy vz := by
  have e1 : (1 - t) * uy + t * vy - ((1 - t) * uz + t * vz) =
      (1 - t) * (uy - uz) + t * (vy - vz) := by ring
  rw [max_eq_relu_add, max_eq_relu_add uy uz, max_eq_relu_add vy vz, e1, relu_comb s1 ht0 ht1]
  ring

lemma planar_seg {g1 g4 g5 a h1 h4 h5 b r2 r3 : ℝ} (P : PlanarId g1 g4 g5 a h1 h4 h5 b r2 r3)
    (uy uz vy vz : ℝ) (s1 : 0 ≤ (uy - uz) * (vy - vz)) (s2 : 0 ≤ uz * vz)
    (s3 : 0 ≤ (r2 * uy + r3 * uz) * (r2 * vy + r3 * vz)) :
    ∀ t : ℝ, 0 < t → t < 1 →
      relu ((1 - t) * pG g1 g4 g5 a r2 r3 uy uz + t * pG g1 g4 g5 a r2 r3 vy vz) -
        relu ((1 - t) * pG h1 h4 h5 b r2 r3 uy uz + t * pG h1 h4 h5 b r2 r3 vy vz) =
      (1 - t) * max uy uz + t * max vy vz := by
  intro t ht0 ht1
  have := P ((1 - t) * uy + t * vy) ((1 - t) * uz + t * vz)
  rwa [pG_comb _ _ _ _ _ _ _ _ _ _ _ ht0.le ht1.le s1 s2 s3,
    pG_comb _ _ _ _ _ _ _ _ _ _ _ ht0.le ht1.le s1 s2 s3,
    max_comb _ _ _ _ _ ht0.le ht1.le s1] at this

/-- **Interval lemma along a planar segment, positive side.** -/
theorem planar_seg_pos {g1 g4 g5 a h1 h4 h5 b r2 r3 : ℝ}
    (P : PlanarId g1 g4 g5 a h1 h4 h5 b r2 r3) (uy uz vy vz : ℝ) {Gu Gv Hu Hv Fu Fv : ℝ}
    (s1 : 0 ≤ (uy - uz) * (vy - vz)) (s2 : 0 ≤ uz * vz)
    (s3 : 0 ≤ (r2 * uy + r3 * uz) * (r2 * vy + r3 * vz))
    (egu : pG g1 g4 g5 a r2 r3 uy uz = Gu) (egv : pG g1 g4 g5 a r2 r3 vy vz = Gv)
    (ehu : pG h1 h4 h5 b r2 r3 uy uz = Hu) (ehv : pG h1 h4 h5 b r2 r3 vy vz = Hv)
    (efu : max uy uz = Fu) (efv : max vy vz = Fv)
    (hFu : 0 ≤ Fu) (hFv : 0 ≤ Fv) (hF : 0 < Fu + Fv) :
    (Hu ≤ 0 ∧ Hv ≤ 0 ∧ Gu = Fu ∧ Gv = Fv) ∨
      (0 ≤ Hu ∧ 0 ≤ Hv ∧ Gu - Hu = Fu ∧ Gv - Hv = Fv) := by
  have := planar_seg P uy uz vy vz s1 s2 s3
  rw [egu, egv, ehu, ehv, efu, efv] at this
  exact seg_pos (pos_comb hFu hFv hF) this

/-- **Interval lemma along a planar segment, negative side.** -/
theorem planar_seg_neg {g1 g4 g5 a h1 h4 h5 b r2 r3 : ℝ}
    (P : PlanarId g1 g4 g5 a h1 h4 h5 b r2 r3) (uy uz vy vz : ℝ) {Gu Gv Hu Hv Fu Fv : ℝ}
    (s1 : 0 ≤ (uy - uz) * (vy - vz)) (s2 : 0 ≤ uz * vz)
    (s3 : 0 ≤ (r2 * uy + r3 * uz) * (r2 * vy + r3 * vz))
    (egu : pG g1 g4 g5 a r2 r3 uy uz = Gu) (egv : pG g1 g4 g5 a r2 r3 vy vz = Gv)
    (ehu : pG h1 h4 h5 b r2 r3 uy uz = Hu) (ehv : pG h1 h4 h5 b r2 r3 vy vz = Hv)
    (efu : max uy uz = Fu) (efv : max vy vz = Fv)
    (hFu : Fu ≤ 0) (hFv : Fv ≤ 0) (hF : Fu + Fv < 0) :
    (Gu ≤ 0 ∧ Gv ≤ 0 ∧ Hu = -Fu ∧ Hv = -Fv) ∨
      (0 ≤ Gu ∧ 0 ≤ Gv ∧ Gu - Hu = Fu ∧ Gv - Hv = Fv) := by
  have := planar_seg P uy uz vy vz s1 s2 s3
  rw [egu, egv, ehu, ehv, efu, efv] at this
  exact seg_neg (neg_comb hFu hFv hF) this

/-! ## From `BaseExact` to the planar identity -/

lemma sum6_gen (c : Fin 6 → ℝ) (x : Point 4) :
    (∑ j, c j * pairedFeatures x j) =
      c 0 * relu (x 0 - x 1) + c 1 * relu (x 2 - x 3) + c 2 * relu (x 1) + c 3 * relu (-x 1) +
        c 4 * relu (x 3) + c 5 * relu (-x 3) := by
  rw [Fin.sum_univ_six]
  rfl

lemma relu_zero' : relu (0 : ℝ) = 0 := relu_of_nonpos le_rfl

theorem planarId_of_baseExact {r : Point 4} {g h : Fin 6 → ℝ} {a b : ℝ}
    (hb : BaseExact r g h a b) :
    PlanarId (g 1) (g 4) (g 5) a (h 1) (h 4) (h 5) b (r 2) (r 3) := by
  intro y z
  have e := hb ![0, 0, y, z]
  have hs : ∀ c : Fin 6 → ℝ, (∑ j, c j * pairedFeatures ![0, 0, y, z] j) =
      c 1 * relu (y - z) + c 4 * relu z + c 5 * relu (-z) := by
    intro c
    rw [sum6_gen]
    show c 0 * relu (0 - 0) + c 1 * relu (y - z) + c 2 * relu 0 + c 3 * relu (-0) +
      c 4 * relu z + c 5 * relu (-z) = _
    rw [sub_self, neg_zero, relu_zero']
    ring
  have hl : lin r ![0, 0, y, z] = r 2 * y + r 3 * z := by
    unfold lin
    rw [Fin.sum_univ_four]
    show r 0 * 0 + r 1 * 0 + r 2 * y + r 3 * z = _
    ring
  rw [hs, hs, hl] at e
  exact e

/-- For planar data the base preactivation is `pG`. -/
theorem gPre_planar (r2 r3 : ℝ) (g : Fin 6 → ℝ) (a : ℝ) (hg0 : g 0 = 0) (hg2 : g 2 = 0)
    (hg3 : g 3 = 0) (x : Point 4) :
    gPre ![0, 0, r2, r3] g a x = pG (g 1) (g 4) (g 5) a r2 r3 (x 2) (x 3) := by
  unfold gPre pG
  rw [sum6_gen, hg0, hg2, hg3, lin_lit,
    show (0 : ℝ) * x 0 + 0 * x 1 + r2 * x 2 + r3 * x 3 = r2 * x 2 + r3 * x 3 by ring]
  ring

end MaxCaterpillar.Fiber.WipPlanar73
