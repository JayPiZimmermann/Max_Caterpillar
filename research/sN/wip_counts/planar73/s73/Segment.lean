import research.sN.wip_counts.planar73.s73.Planar

/-! # Straight segments of exact `paired7` networks and two partner families

Write `G = gPre r g a`, `H = gPre r h b` for the two base preactivations of `paired7 r g h a b`
and `B x = max (x2, x3)`.

* `baseExact_segment` : if two exact `paired7` networks with the same seventh row have base
  preactivations of weakly equal sign (`0 ≤ H H'` where `B > 0`, `0 ≤ G G'` where `B < 0`), every
  convex combination of their second-layer data is exact. (`B > 0` forces `G = B + relu H`,
  `B < 0` forces `H = relu G - B`; `relu` is affine on a segment between numbers of equal sign;
  the tie set `B = 0` is handled by continuity.)
* `component_of_signedCompatible` : if `H ≤ 0` on `{B > 0, x3 < x2}` and `G ≤ 0` on `{B < 0}`,
  the network lies in the component of the padded `maxFourNet` (segment to the signed base
  `relu (x2-x3) + relu x3 - relu (-x3)`, `-relu (x2-x3) + relu (-x3)`, seventh coefficients `0`).
* `component_of_splitCompatible` : if `H ≥ 0` on `{B > 0, x3 < 0}` and `G ≥ 0` on
  `{B < 0, x3 < x2}`, same conclusion (segment to `splitNet 0`).
* `EssentialBaseConnectedHyp` : H2 for planar networks that are neither signed- nor
  split-compatible (OPEN); `planar_of_essential`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73.R1S73

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipPlanar73.C73 MaxCaterpillar.Fiber.Padding

lemma continuous_lin {N : ℕ} (c : Point N) : Continuous (lin c) := by
  show Continuous fun x : Point N => ∑ i, c i * x i
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)

/-- A base preactivation of `paired7`. -/
noncomputable def gPre (r : Point 4) (g : Fin 6 → ℝ) (a : ℝ) (x : Point 4) : ℝ :=
  (∑ j, g j * pairedFeatures x j) + a * relu (lin r x)

lemma baseExact_apply {r : Point 4} {g h : Fin 6 → ℝ} {a b : ℝ} (hb : BaseExact r g h a b)
    (x : Point 4) : relu (gPre r g a x) - relu (gPre r h b x) = max (x 2) (x 3) := hb x

lemma gPre_comb (r : Point 4) (g g' : Fin 6 → ℝ) (a a' t : ℝ) (x : Point 4) :
    gPre r (fun j => (1 - t) * g j + t * g' j) ((1 - t) * a + t * a') x =
      (1 - t) * gPre r g a x + t * gPre r g' a' x := by
  unfold gPre
  have hs : (∑ j, ((1 - t) * g j + t * g' j) * pairedFeatures x j) =
      (1 - t) * (∑ j, g j * pairedFeatures x j) + t * ∑ j, g' j * pairedFeatures x j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs]
  ring

lemma relu_comb {u v t : ℝ} (huv : 0 ≤ u * v) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    relu ((1 - t) * u + t * v) = (1 - t) * relu u + t * relu v := by
  have ht1' : 0 ≤ 1 - t := by linarith
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [relu_of_nonneg hu, relu_of_nonneg hv,
      relu_of_nonneg (add_nonneg (mul_nonneg ht1' hu) (mul_nonneg ht0 hv))]
  · have h0 : u * v = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos hu hv) huv
    rcases mul_eq_zero.1 h0 with h | h
    · rw [h, relu_of_nonpos hv, relu_of_nonpos (le_refl (0 : ℝ)),
        relu_of_nonpos (by nlinarith : (1 - t) * 0 + t * v ≤ 0)]
      try ring
    · rw [h, relu_of_nonneg hu, relu_of_nonpos (le_refl (0 : ℝ)),
        relu_of_nonneg (by nlinarith : 0 ≤ (1 - t) * u + t * 0)]
      try ring
  · have h0 : u * v = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg hu hv) huv
    rcases mul_eq_zero.1 h0 with h | h
    · rw [h, relu_of_nonneg hv, relu_of_nonpos (le_refl (0 : ℝ)),
        relu_of_nonneg (by nlinarith : 0 ≤ (1 - t) * 0 + t * v)]
      try ring
    · rw [h, relu_of_nonpos hu, relu_of_nonpos (le_refl (0 : ℝ)),
        relu_of_nonpos (by nlinarith : (1 - t) * u + t * 0 ≤ 0)]
      try ring
  · rw [relu_of_nonpos hu, relu_of_nonpos hv,
      relu_of_nonpos (by nlinarith : (1 - t) * u + t * v ≤ 0)]
    try ring

lemma pos_branch {G H B : ℝ} (e : relu G - relu H = B) (hB : 0 < B) : G = B + relu H := by
  have h1 : relu G = B + relu H := by linarith
  have hG : 0 < G := by
    by_contra hn
    rw [relu_of_nonpos (not_lt.1 hn)] at h1
    linarith [relu_nonneg H]
  rw [← h1, relu_of_nonneg hG.le]

lemma neg_branch {G H B : ℝ} (e : relu G - relu H = B) (hB : B < 0) : H = relu G - B := by
  have h1 : relu H = relu G - B := by linarith
  have hH : 0 < H := by
    by_contra hn
    rw [relu_of_nonpos (not_lt.1 hn)] at h1
    linarith [relu_nonneg G]
  rw [← h1, relu_of_nonneg hH.le]

lemma continuous_pairedFeature (j : Fin 6) : Continuous fun x : Point 4 => pairedFeatures x j := by
  have e : (fun x : Point 4 => pairedFeatures x j) =
      fun x => relu (lin (maxFourNet.W₁ j) x) := by
    funext x
    exact (paired6_activation x j).symm
  rw [e]
  exact continuous_relu.comp (continuous_lin _)

lemma continuous_gPre (r : Point 4) (g : Fin 6 → ℝ) (a : ℝ) : Continuous (gPre r g a) := by
  unfold gPre
  exact (continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_pairedFeature j)).add
    (continuous_const.mul (continuous_relu.comp (continuous_lin r)))

/-- A continuous function vanishing off the tie set `max (x2, x3) = 0` vanishes everywhere. -/
lemma zero_of_off_tie (φ : Point 4 → ℝ) (hφ : Continuous φ)
    (h : ∀ x, max (x 2) (x 3) ≠ 0 → φ x = 0) (x : Point 4) : φ x = 0 := by
  by_cases hx : max (x 2) (x 3) = 0
  · set e : Point 4 := unitVec 2 + unitVec 3 with he
    have h23 : (2 : Fin 4) ≠ 3 := by decide
    have e2 : e 2 = 1 := by simp [he, unitVec_apply, h23]
    have e3 : e 3 = 1 := by simp [he, unitVec_apply, h23.symm]
    have hψ : Continuous fun ε : ℝ => φ (x + ε • e) :=
      hφ.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hsub : Set.Ioi (0 : ℝ) ⊆ {ε : ℝ | φ (x + ε • e) = 0} := by
      intro ε hε
      apply h
      have hε' : (0 : ℝ) < ε := hε
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e2, e3, mul_one]
      rw [max_add_add_right, hx, zero_add]
      exact hε'.ne'
    have hcl : IsClosed {ε : ℝ | φ (x + ε • e) = 0} := isClosed_eq hψ continuous_const
    have h0 : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
      rw [closure_Ioi]
      exact Set.left_mem_Ici
    have := hcl.closure_subset_iff.2 hsub h0
    simpa using this
  · exact h x hx

/-- **Straight segments of exact `paired7` networks.** -/
theorem baseExact_segment {r : Point 4} {g h g' h' : Fin 6 → ℝ} {a b a' b' : ℝ}
    (hb : BaseExact r g h a b) (hb' : BaseExact r g' h' a' b')
    (hc : ∀ x, (0 < max (x 2) (x 3) → 0 ≤ gPre r h b x * gPre r h' b' x) ∧
      (max (x 2) (x 3) < 0 → 0 ≤ gPre r g a x * gPre r g' a' x))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    BaseExact r (fun j => (1 - t) * g j + t * g' j) (fun j => (1 - t) * h j + t * h' j)
      ((1 - t) * a + t * a') ((1 - t) * b + t * b') := by
  have key : ∀ x, max (x 2) (x 3) ≠ 0 →
      relu (gPre r (fun j => (1 - t) * g j + t * g' j) ((1 - t) * a + t * a') x) -
        relu (gPre r (fun j => (1 - t) * h j + t * h' j) ((1 - t) * b + t * b') x) -
        max (x 2) (x 3) = 0 := by
    intro x hx
    rw [gPre_comb, gPre_comb]
    have e := baseExact_apply hb x
    have e' := baseExact_apply hb' x
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have h1 := neg_branch e hneg
      have h2 := neg_branch e' hneg
      have hG' := relu_comb ((hc x).2 hneg) ht0 ht1
      have hH : (1 - t) * gPre r h b x + t * gPre r h' b' x =
          relu ((1 - t) * gPre r g a x + t * gPre r g' a' x) - max (x 2) (x 3) := by
        rw [hG', h1, h2]
        ring
      have hpos' : 0 < (1 - t) * gPre r h b x + t * gPre r h' b' x := by
        rw [hH]
        linarith [relu_nonneg ((1 - t) * gPre r g a x + t * gPre r g' a' x)]
      rw [relu_of_nonneg hpos'.le, hH]
      ring
    · have h1 := pos_branch e hpos
      have h2 := pos_branch e' hpos
      have hH' := relu_comb ((hc x).1 hpos) ht0 ht1
      have hG : (1 - t) * gPre r g a x + t * gPre r g' a' x =
          max (x 2) (x 3) + relu ((1 - t) * gPre r h b x + t * gPre r h' b' x) := by
        rw [hH', h1, h2]
        ring
      have hpos' : 0 < (1 - t) * gPre r g a x + t * gPre r g' a' x := by
        rw [hG]
        linarith [relu_nonneg ((1 - t) * gPre r h b x + t * gPre r h' b' x)]
      rw [relu_of_nonneg hpos'.le, hG]
      ring
  have hcont : Continuous fun x : Point 4 =>
      relu (gPre r (fun j => (1 - t) * g j + t * g' j) ((1 - t) * a + t * a') x) -
        relu (gPre r (fun j => (1 - t) * h j + t * h' j) ((1 - t) * b + t * b') x) -
        max (x 2) (x 3) :=
    ((continuous_relu.comp (continuous_gPre _ _ _)).sub
      (continuous_relu.comp (continuous_gPre _ _ _))).sub
      ((continuous_apply 2).max (continuous_apply 3))
  intro x
  have := zero_of_off_tie _ hcont key x
  show relu (gPre r _ _ x) - relu (gPre r _ _ x) = max (x 2) (x 3)
  linarith

/-- **Compatible exact `paired7` networks are joined.** -/
theorem joined_of_compatible {r : Point 4} {g h g' h' : Fin 6 → ℝ} {a b a' b' : ℝ}
    (hb : BaseExact r g h a b) (hb' : BaseExact r g' h' a' b')
    (hc : ∀ x, (0 < max (x 2) (x 3) → 0 ≤ gPre r h b x * gPre r h' b' x) ∧
      (max (x 2) (x 3) < 0 → 0 ≤ gPre r g a x * gPre r g' a' x)) :
    Joined (paired7Fiber r g h a b hb) (paired7Fiber r g' h' a' b' hb') := by
  have hJ := joined_paired7 (fun _ => r) (fun t => fun j => (1 - t) * g j + t * g' j)
    (fun t => fun j => (1 - t) * h j + t * h' j) (fun t => (1 - t) * a + t * a')
    (fun t => (1 - t) * b + t * b') continuous_const
    (continuous_pi fun j => ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))
    (continuous_pi fun j => ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))
    (fun t ht0 ht1 => baseExact_segment hb hb' hc t ht0 ht1)
  have e0 := paired7Fiber_congr (r := r) (r' := r)
    (g := fun j => (1 - 0) * g j + 0 * g' j) (g' := g)
    (h := fun j => (1 - 0) * h j + 0 * h' j) (h' := h)
    (a := (1 - 0) * a + 0 * a') (a' := a) (b := (1 - 0) * b + 0 * b') (b' := b)
    rfl (funext fun j => by ring) (funext fun j => by ring) (by ring) (by ring)
    (baseExact_segment hb hb' hc 0 le_rfl zero_le_one) hb
  have e1 := paired7Fiber_congr (r := r) (r' := r)
    (g := fun j => (1 - 1) * g j + 1 * g' j) (g' := g')
    (h := fun j => (1 - 1) * h j + 1 * h' j) (h' := h')
    (a := (1 - 1) * a + 1 * a') (a' := a') (b := (1 - 1) * b + 1 * b') (b' := b')
    rfl (funext fun j => by ring) (funext fun j => by ring) (by ring) (by ring)
    (baseExact_segment hb hb' hc 1 zero_le_one le_rfl) hb'
  rw [e0, e1] at hJ
  exact hJ

/-! ## Two partner families -/

/-- The signed base with slack `1`: `-relu (x2-x3) + relu (-x3)`. -/
def hS1 : Fin 6 → ℝ := ![0, -1, 0, 0, 0, 1]

lemma baseExact_signed1 (r : Point 4) : BaseExact r gS hS1 0 0 := by
  apply baseExact_of_pairedNet r
  have e : pairedNet gS hS1 = signedSlackNet 1 := by
    unfold signedSlackNet gS hS1
    congr 1
    funext j
    fin_cases j <;> norm_num
  rw [e]
  exact signedSlackNet_eval 1 le_rfl

lemma baseExact_split0 (r : Point 4) : BaseExact r gP hP 0 0 := by
  apply baseExact_of_pairedNet r
  rw [← splitNet_zero]
  exact splitNet_eval 0 (fun _ => le_rfl)

lemma gPre_gS (r : Point 4) (x : Point 4) : gPre r gS 0 x = max (x 2) (x 3) := by
  have h := pair_max_identity' (x 2) (x 3)
  simp [gPre, gS, Fin.sum_univ_succ, pairedFeatures]
  linarith

lemma gPre_hS1 (r : Point 4) (x : Point 4) :
    gPre r hS1 0 x = -relu (x 2 - x 3) + relu (-x 3) := by
  simp [gPre, hS1, Fin.sum_univ_succ, pairedFeatures]

lemma gPre_gP (r : Point 4) (x : Point 4) : gPre r gP 0 x = relu (x 2 - x 3) + relu (x 3) := by
  simp [gPre, gP, Fin.sum_univ_succ, pairedFeatures]

lemma gPre_hP (r : Point 4) (x : Point 4) : gPre r hP 0 x = relu (-x 3) := by
  simp [gPre, hP, Fin.sum_univ_succ, pairedFeatures]

/-- Sign condition for the signed partner. -/
def SignedCompatible (r : Point 4) (g h : Fin 6 → ℝ) (a b : ℝ) : Prop :=
  ∀ x : Point 4, (0 < max (x 2) (x 3) → x 3 < x 2 → gPre r h b x ≤ 0) ∧
    (max (x 2) (x 3) < 0 → gPre r g a x ≤ 0)

/-- Sign condition for the split partner. -/
def SplitCompatible (r : Point 4) (g h : Fin 6 → ℝ) (a b : ℝ) : Prop :=
  ∀ x : Point 4, (0 < max (x 2) (x 3) → x 3 < 0 → 0 ≤ gPre r h b x) ∧
    (max (x 2) (x 3) < 0 → x 3 < x 2 → 0 ≤ gPre r g a x)

/-- **Signed-compatible exact `paired7` networks lie in the reducible component.** -/
theorem component_of_signedCompatible {r : Point 4} {g h : Fin 6 → ℝ} {a b : ℝ}
    (hb : BaseExact r g h a b) (hs : SignedCompatible r g h a b) :
    (ConnectedComponents.mk (quotientMk (paired7Fiber r g h a b hb)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (padFiber 1 sgn63)) := by
  have hJ := joined_of_compatible hb (baseExact_signed1 r) (fun x => by
    refine ⟨fun hB => ?_, fun hB => ?_⟩
    · rw [gPre_hS1]
      rcases lt_or_le (x 3) (x 2) with h32 | h23
      · have hH := (hs x).1 hB h32
        have hneg : -relu (x 2 - x 3) + relu (-x 3) ≤ 0 := by
          rw [relu_of_nonneg (by linarith : 0 ≤ x 2 - x 3)]
          rcases le_total 0 (x 3) with h3 | h3
          · rw [relu_of_nonpos (by linarith : -x 3 ≤ 0)]
            linarith
          · rw [relu_of_nonneg (by linarith : 0 ≤ -x 3)]
            have : x 2 = max (x 2) (x 3) := (max_eq_left h32.le).symm
            linarith
        exact mul_nonneg_of_nonpos_of_nonpos hH hneg
      · have h3 : 0 < x 3 := by rwa [max_eq_right h23] at hB
        rw [relu_of_nonpos (by linarith : x 2 - x 3 ≤ 0), relu_of_nonpos (by linarith : -x 3 ≤ 0)]
        simp
    · rw [gPre_gS]
      exact mul_nonneg_of_nonpos_of_nonpos ((hs x).2 hB) hB.le)
  rw [quotient_component_eq_of_joined hJ]
  exact paired7_component_of_zero_out r gS hS1 (baseExact_signed1 r)

/-- **Split-compatible exact `paired7` networks lie in the reducible component.** -/
theorem component_of_splitCompatible {r : Point 4} {g h : Fin 6 → ℝ} {a b : ℝ}
    (hb : BaseExact r g h a b) (hs : SplitCompatible r g h a b) :
    (ConnectedComponents.mk (quotientMk (paired7Fiber r g h a b hb)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (padFiber 1 sgn63)) := by
  have hJ := joined_of_compatible hb (baseExact_split0 r) (fun x => by
    refine ⟨fun hB => ?_, fun hB => ?_⟩
    · rw [gPre_hP]
      rcases lt_or_le (x 3) 0 with h3 | h3
      · exact mul_nonneg ((hs x).1 hB h3) (relu_nonneg _)
      · rw [relu_of_nonpos (by linarith : -x 3 ≤ 0)]
        simp
    · rw [gPre_gP]
      have h3 : x 3 < 0 := lt_of_le_of_lt (le_max_right _ _) hB
      rw [relu_of_nonpos h3.le, add_zero]
      rcases lt_or_le (x 3) (x 2) with h32 | h23
      · exact mul_nonneg ((hs x).2 hB h32) (relu_nonneg _)
      · rw [relu_of_nonpos (by linarith : x 2 - x 3 ≤ 0)]
        simp)
  rw [quotient_component_eq_of_joined hJ]
  exact paired7_component_of_zero_out r gP hP (baseExact_split0 r)

/-- **(H2, essential planar case, OPEN).** -/
def EssentialBaseConnectedHyp : Prop :=
  ∀ (r : Point 4) (g h : Fin 6 → ℝ) (a b : ℝ) (hb : BaseExact r g h a b),
    r 0 = 0 → r 1 = 0 → g 0 = 0 → g 2 = 0 → g 3 = 0 → h 0 = 0 → h 2 = 0 → h 3 = 0 →
    ¬ SignedCompatible r g h a b → ¬ SplitCompatible r g h a b →
    (ConnectedComponents.mk (quotientMk (paired7Fiber r g h a b hb)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (padFiber 1 sgn63))

theorem planar_of_essential (hE : EssentialBaseConnectedHyp) : PlanarBaseConnectedHyp := by
  intro r g h a b hb h1 h2 h3 h4 h5 h6 h7 h8
  by_cases hs : SignedCompatible r g h a b
  · exact component_of_signedCompatible hb hs
  by_cases hp : SplitCompatible r g h a b
  · exact component_of_splitCompatible hb hp
  exact hE r g h a b hb h1 h2 h3 h4 h5 h6 h7 h8 hs hp

theorem max4_7_3_count_one_of_essential (h1 : NormalFormHyp) (hE : EssentialBaseConnectedHyp) :
    HasComponentCount 4 7 3 1 :=
  max4_7_3_count_one_of_planar h1 (planar_of_essential hE)

end MaxCaterpillar.Fiber.WipPlanar73.R1S73
