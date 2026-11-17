import research.sN.wip_counts.planar73.Seg
import research.sN.fiber_padding.strong.Strong

/-! # Criteria that place a planar `paired7` network in the reducible component

* `split_of_diff`, `signed_of` : pointwise criteria for `SplitCompatible`, `SignedCompatible`.
* `component_split_std`, `component_split_lin`, `component_signed_std`, `component_signed_K` :
  the same for planar data, stated with the planar coefficients.
* `mk_rescale` : positive rescaling of the seventh first-hidden-layer neuron (a symmetry step).
* `component_prop` : a seventh row that is a nonnegative multiple of a paired row is a listed
  degeneracy, hence the network lies in the reducible component.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipPlanar73.C73
  MaxCaterpillar.Fiber.WipPlanar73.R1S73 MaxCaterpillar.Fiber.Padding

/-! ## Pointwise criteria -/

theorem split_of_diff {r : Point 4} {g h : Fin 6 → ℝ} {a b : ℝ} (hb : BaseExact r g h a b)
    (hd : ∀ x : Point 4, x 3 < 0 → x 3 < x 2 → gPre r g a x - gPre r h b x = x 2) :
    SplitCompatible r g h a b := by
  intro x
  refine ⟨fun hB h3 => ?_, fun hB h32 => ?_⟩
  · have h32 : x 3 < x 2 := by
      by_contra hn
      push_neg at hn
      rw [max_eq_right hn] at hB
      linarith
    have e := pos_branch (baseExact_apply hb x) hB
    rw [max_eq_left h32.le] at e
    have d := hd x h3 h32
    have hr : relu (gPre r h b x) = gPre r h b x := by linarith
    rw [← hr]
    exact relu_nonneg _
  · have h3 : x 3 < 0 := lt_of_le_of_lt (le_max_right _ _) hB
    have e := neg_branch (baseExact_apply hb x) hB
    rw [max_eq_left h32.le] at e
    have d := hd x h3 h32
    have hr : relu (gPre r g a x) = gPre r g a x := by linarith
    rw [← hr]
    exact relu_nonneg _

theorem signed_of {r : Point 4} {g h : Fin 6 → ℝ} {a b : ℝ} (hb : BaseExact r g h a b)
    (hG : ∀ x : Point 4, x 3 < x 2 → 0 < x 2 → gPre r g a x = x 2)
    (hH : ∀ x : Point 4, x 2 < 0 → x 3 < 0 → gPre r h b x = -max (x 2) (x 3)) :
    SignedCompatible r g h a b := by
  intro x
  refine ⟨fun hB h32 => ?_, fun hB => ?_⟩
  · have h2 : 0 < x 2 := by rwa [max_eq_left h32.le] at hB
    have e := pos_branch (baseExact_apply hb x) hB
    rw [hG x h32 h2, max_eq_left h32.le] at e
    have h0 : relu (gPre r h b x) = 0 := by linarith
    by_contra hn
    push_neg at hn
    rw [relu_of_nonneg hn.le] at h0
    linarith
  · have h2 : x 2 < 0 := lt_of_le_of_lt (le_max_left _ _) hB
    have h3 : x 3 < 0 := lt_of_le_of_lt (le_max_right _ _) hB
    have e := neg_branch (baseExact_apply hb x) hB
    rw [hH x h2 h3] at e
    have h0 : relu (gPre r g a x) = 0 := by linarith
    by_contra hn
    push_neg at hn
    rw [relu_of_nonneg hn.le] at h0
    linarith

/-! ## Planar versions -/

theorem component_split_std (r2 r3 : ℝ) (g h : Fin 6 → ℝ) (a b : ℝ)
    (hb : BaseExact ![0, 0, r2, r3] g h a b)
    (hg0 : g 0 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0) (hh0 : h 0 = 0) (hh2 : h 2 = 0)
    (hh3 : h 3 = 0) (c1 : g 1 - h 1 = 1) (c5 : g 5 - h 5 = -1) (cab : a = b) :
    (ConnectedComponents.mk (quotientMk (paired7Fiber ![0, 0, r2, r3] g h a b hb)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (padFiber 1 sgn63)) := by
  apply component_of_splitCompatible hb
  apply split_of_diff hb
  intro x h3 h32
  rw [gPre_planar r2 r3 g a hg0 hg2 hg3, gPre_planar r2 r3 h b hh0 hh2 hh3]
  unfold pG
  rw [relu_of_nonneg (by linarith : 0 ≤ x 2 - x 3), relu_of_nonpos h3.le,
    relu_of_nonneg (by linarith : 0 ≤ -x 3), cab]
  linear_combination (x 2 - x 3) * c1 - x 3 * c5

theorem component_split_lin (w : ℝ) (hw : 1 ≤ w) (g h : Fin 6 → ℝ) (a b : ℝ)
    (hb : BaseExact ![0, 0, 1, -w] g h a b)
    (hg0 : g 0 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0) (hh0 : h 0 = 0) (hh2 : h 2 = 0)
    (hh3 : h 3 = 0) (c1 : (g 1 - h 1) + (a - b) = 1) (c5 : (g 5 - h 5) + (a - b) * (w - 1) = -1) :
    (ConnectedComponents.mk (quotientMk (paired7Fiber ![0, 0, 1, -w] g h a b hb)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (padFiber 1 sgn63)) := by
  apply component_of_splitCompatible hb
  apply split_of_diff hb
  intro x h3 h32
  rw [gPre_planar 1 (-w) g a hg0 hg2 hg3, gPre_planar 1 (-w) h b hh0 hh2 hh3]
  unfold pG
  have hl : 0 ≤ 1 * x 2 + -w * x 3 := by
    have : 0 ≤ (w - 1) * (-x 3) := mul_nonneg (by linarith) (by linarith)
    linarith
  rw [relu_of_nonneg (by linarith : 0 ≤ x 2 - x 3), relu_of_nonpos h3.le,
    relu_of_nonneg (by linarith : 0 ≤ -x 3), relu_of_nonneg hl]
  linear_combination (x 2 - x 3) * c1 - x 3 * c5

theorem component_signed_std (r2 r3 : ℝ) (g h : Fin 6 → ℝ) (a b : ℝ)
    (hb : BaseExact ![0, 0, r2, r3] g h a b)
    (hg0 : g 0 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0) (hh0 : h 0 = 0) (hh2 : h 2 = 0)
    (hh3 : h 3 = 0) (eg1 : g 1 = 1) (eg4 : g 4 = 1) (eg5 : g 5 = -1) (ea : a = 0)
    (eh1 : h 1 = -1) (eh5 : h 5 = 1)
    (hbl : ∀ y z : ℝ, y < 0 → z < 0 → b * relu (r2 * y + r3 * z) = 0) :
    (ConnectedComponents.mk (quotientMk (paired7Fiber ![0, 0, r2, r3] g h a b hb)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (padFiber 1 sgn63)) := by
  apply component_of_signedCompatible hb
  apply signed_of hb
  · intro x h32 _
    rw [gPre_planar r2 r3 g a hg0 hg2 hg3]
    unfold pG
    rw [eg1, eg4, eg5, ea, relu_of_nonneg (by linarith : 0 ≤ x 2 - x 3)]
    have := relu_sub_relu_neg (x 3)
    linarith
  · intro x h2 h3
    rw [gPre_planar r2 r3 h b hh0 hh2 hh3]
    unfold pG
    rw [eh1, eh5, relu_of_nonpos h3.le, relu_of_nonneg (by linarith : 0 ≤ -x 3),
      hbl (x 2) (x 3) h2 h3, max_eq_relu_add]
    ring

/-- Signed partner with the `x₂` seventh row (`w = 0`). -/
theorem component_signed_K (w : ℝ) (hw : w = 0) (g h : Fin 6 → ℝ) (a b : ℝ)
    (hb : BaseExact ![0, 0, 1, -w] g h a b)
    (hg0 : g 0 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0) (hh0 : h 0 = 0) (hh2 : h 2 = 0)
    (hh3 : h 3 = 0) (e1 : g 1 = g 4) (e2 : g 1 + a = 1) (e3 : g 1 + g 5 = 0)
    (eh1 : h 1 = -1) (eh5 : h 5 = 1) :
    (ConnectedComponents.mk (quotientMk (paired7Fiber ![0, 0, 1, -w] g h a b hb)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (padFiber 1 sgn63)) := by
  apply component_of_signedCompatible hb
  apply signed_of hb
  · intro x h32 h2
    rw [gPre_planar 1 (-w) g a hg0 hg2 hg3]
    unfold pG
    rw [relu_of_nonneg (by linarith : 0 ≤ x 2 - x 3),
      relu_of_nonneg (by rw [hw]; linarith : 0 ≤ 1 * x 2 + -w * x 3)]
    rcases le_total 0 (x 3) with hz | hz
    · rw [relu_of_nonneg hz, relu_of_nonpos (by linarith : -x 3 ≤ 0), hw]
      linear_combination x 2 * e2 - x 3 * e1
    · rw [relu_of_nonpos hz, relu_of_nonneg (by linarith : 0 ≤ -x 3), hw]
      linear_combination x 2 * e2 - x 3 * e3
  · intro x h2 h3
    rw [gPre_planar 1 (-w) h b hh0 hh2 hh3]
    unfold pG
    rw [eh1, eh5, relu_of_nonpos h3.le, relu_of_nonneg (by linarith : 0 ≤ -x 3),
      relu_of_nonpos (by rw [hw]; linarith : 1 * x 2 + -w * x 3 ≤ 0), max_eq_relu_add]
    ring

/-! ## Rescaling the seventh neuron -/

theorem baseExact_rescale {r : Point 4} {g h : Fin 6 → ℝ} {a b : ℝ} (hb : BaseExact r g h a b)
    {c : ℝ} (hc : 0 < c) : BaseExact (c • r) g h (a / c) (b / c) := by
  intro x
  have hl : lin (c • r) x = c * lin r x := lin_smul_left r x c
  rw [hl, relu_mul_pos hc, ← mul_assoc, div_mul_cancel a hc.ne', ← mul_assoc,
    div_mul_cancel b hc.ne']
  exact hb x

theorem mk_rescale {r : Point 4} {g h : Fin 6 → ℝ} {a b : ℝ} (hb : BaseExact r g h a b)
    {c : ℝ} (hc : 0 < c) :
    (ConnectedComponents.mk (quotientMk (paired7Fiber r g h a b hb)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk
        (quotientMk (paired7Fiber (c • r) g h (a / c) (b / c) (baseExact_rescale hb hc))) := by
  let s : Fin (6 + 1) → ℝ := Fin.append (fun _ : Fin 6 => (1 : ℝ)) (fun _ : Fin 1 => c)
  have hs : ∀ j, 0 < s j := by
    intro j
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · show 0 < Fin.append (fun _ : Fin 6 => (1 : ℝ)) (fun _ : Fin 1 => c) (Fin.castAdd 1 j')
      rw [Fin.append_left]
      exact one_pos
    · show 0 < Fin.append (fun _ : Fin 6 => (1 : ℝ)) (fun _ : Fin 1 => c) (Fin.natAdd 6 j')
      rw [Fin.append_right]
      exact hc
  have e : scaleFirstFiber s hs (paired7Fiber r g h a b hb) =
      paired7Fiber (c • r) g h (a / c) (b / c) (baseExact_rescale hb hc) := by
    apply Subtype.ext
    show scaleFirst (paired7 r g h a b) s = paired7 (c • r) g h (a / c) (b / c)
    apply C74.net_ext
    · funext j i
      refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
      · show s (Fin.castAdd 1 j') * Fin.append maxFourNet.W₁ (fun _ : Fin 1 => r)
            (Fin.castAdd 1 j') i =
          Fin.append maxFourNet.W₁ (fun _ : Fin 1 => c • r) (Fin.castAdd 1 j') i
        simp only [s, Fin.append_left, one_mul]
      · show s (Fin.natAdd 6 j') * Fin.append maxFourNet.W₁ (fun _ : Fin 1 => r)
            (Fin.natAdd 6 j') i =
          Fin.append maxFourNet.W₁ (fun _ : Fin 1 => c • r) (Fin.natAdd 6 j') i
        simp only [s, Fin.append_right, Pi.smul_apply, smul_eq_mul]
    · funext j
      show s j * (0 : Fin (6 + 1) → ℝ) j = (0 : Fin (6 + 1) → ℝ) j
      simp
    · funext k j
      refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
      · show Fin.append ((![g, h, pairedOuterCoefficients] : Fin 3 → Fin 6 → ℝ) k)
            (fun _ : Fin 1 => (![a, b, 0] : Fin 3 → ℝ) k) (Fin.castAdd 1 j') /
              s (Fin.castAdd 1 j') =
          Fin.append ((![g, h, pairedOuterCoefficients] : Fin 3 → Fin 6 → ℝ) k)
            (fun _ : Fin 1 => (![a / c, b / c, 0] : Fin 3 → ℝ) k) (Fin.castAdd 1 j')
        simp only [s, Fin.append_left, div_one]
      · show Fin.append ((![g, h, pairedOuterCoefficients] : Fin 3 → Fin 6 → ℝ) k)
            (fun _ : Fin 1 => (![a, b, 0] : Fin 3 → ℝ) k) (Fin.natAdd 6 j') /
              s (Fin.natAdd 6 j') =
          Fin.append ((![g, h, pairedOuterCoefficients] : Fin 3 → Fin 6 → ℝ) k)
            (fun _ : Fin 1 => (![a / c, b / c, 0] : Fin 3 → ℝ) k) (Fin.natAdd 6 j')
        simp only [s, Fin.append_right]
        fin_cases k <;> simp
    · rfl
    · rfl
    · rfl
  rw [← e]
  exact congrArg ConnectedComponents.mk
    (quotientMk_eq_of_step (SymmetryStep.first (paired7Fiber r g h a b hb) s hs))

/-! ## Listed degeneracies -/

theorem component_of_listed (net : ExactFiber 4 7 3)
    (h : Strong.HasListedDegeneracy net.val) :
    (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (padFiber 1 sgn63)) := by
  obtain ⟨net', hj, hz⟩ := Strong.exists_joined_hasZeroNeuron_of_listedDegeneracy net h
  rw [quotient_component_eq_of_joined hj]
  exact max4_7_3_removable_component net' hz.hasRemovableNeuron

theorem paired7_firstProportional (r : Point 4) (g h : Fin 6 → ℝ) (a b : ℝ) (j : Fin 6) (c : ℝ)
    (hc : 0 ≤ c) (hr : ∀ i, r i = c * maxFourNet.W₁ j i) :
    Strong.FirstProportional (paired7 r g h a b) (Fin.castAdd 1 j) (Fin.natAdd 6 0) := by
  refine ⟨?_, c, hc, fun i => ?_, ?_⟩
  · intro he
    have hv := congrArg Fin.val he
    rw [Fin.coe_castAdd, Fin.coe_natAdd] at hv
    have hj := j.isLt
    rw [hv] at hj
    exact absurd hj (by simp)
  · show Fin.append maxFourNet.W₁ (fun _ : Fin 1 => r) (Fin.natAdd 6 0) i =
      c * Fin.append maxFourNet.W₁ (fun _ : Fin 1 => r) (Fin.castAdd 1 j) i
    rw [Fin.append_right, Fin.append_left]
    exact hr i
  · show (0 : Fin (6 + 1) → ℝ) (Fin.natAdd 6 0) = c * (0 : Fin (6 + 1) → ℝ) (Fin.castAdd 1 j)
    simp

theorem component_prop (r : Point 4) (g h : Fin 6 → ℝ) (a b : ℝ) (hb : BaseExact r g h a b)
    (j : Fin 6) (c : ℝ) (hc : 0 ≤ c) (hr : ∀ i, r i = c * maxFourNet.W₁ j i) :
    (ConnectedComponents.mk (quotientMk (paired7Fiber r g h a b hb)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (padFiber 1 sgn63)) :=
  component_of_listed (paired7Fiber r g h a b hb)
    (Or.inr (Or.inl ⟨_, _, paired7_firstProportional r g h a b j c hc hr⟩))

/-! ## Equal parameters -/

theorem component_congr {r r' : Point 4} {g g' h h' : Fin 6 → ℝ} {a a' b b' : ℝ}
    (hr : r = r') (hg : g = g') (hh : h = h') (ha : a = a') (hb' : b = b')
    (H : BaseExact r g h a b) (H' : BaseExact r' g' h' a' b') :
    (ConnectedComponents.mk (quotientMk (paired7Fiber r g h a b H)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (paired7Fiber r' g' h' a' b' H')) := by
  rw [C73.paired7Fiber_congr hr hg hh ha hb' H H']

lemma vec6 (g : Fin 6 → ℝ) : g = ![g 0, g 1, g 2, g 3, g 4, g 5] := by
  funext j
  fin_cases j <;> rfl

end MaxCaterpillar.Fiber.WipPlanar73
