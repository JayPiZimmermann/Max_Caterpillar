import research.sN.wip_counts.planar73.Comp
import research.sN.wip_counts.planar73.Wide
import research.sN.wip_counts.planar73.Classify

/-! # planar73: every exact identity-code seven-row paired network is in the reducible component

`baseConnectedId` : an exact (7,3) network in the form `P7FormId` (zero biases, output weights
`(1,-1,1)`, first six rows the paired code `x₀-x₁, x₂-x₃, x₁, -x₁, x₃, -x₃`, comparison neuron
`(1,-1,1,-1,-1,1,0)`, seventh row and both base neurons arbitrary) lies in the component of the
padded `maxFourNet` in the (7,3) symmetry quotient.

Route: such a network is `C73.paired7 r g h a b` with the base identity `BaseExact`
(`eq_paired7_of_P7FormId`); input scaling joins it to a planar one (`baseConnected_of_planar`);
the planar classification `planar_all` covers every seventh row:
* `r₂ = 0` or `r` a positive multiple of `x₂ - x₃`: listed degeneracy (`component_prop`);
* otherwise rescale the seventh neuron to `r = ±(0,0,1,-w)` (`mk_rescale`) and use the sector
  theorems of `Classify.lean`: split- or signed-compatible networks are joined by a segment to
  a network with a zero neuron; the bridge, wide (vertical at `w = 0`) and mirror families are
  joined to the bridge path of the padded signed and split networks.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber

open BigOperators MaxCaterpillar.Fiber.WipPlanar73.C73 MaxCaterpillar.Fiber.WipPlanar73.R1S73
  MaxCaterpillar.Fiber.Padding

/-! ## Interface (copied verbatim from the assessment) -/

def P7FormId (net : Network 4 7 3) : Prop := net.HasZeroBiases ∧ net.w₃ = ![1, -1, 1] ∧ net.W₁ 0 = ![1, -1, 0, 0] ∧ net.W₁ 1 = ![0, 0, 1, -1] ∧ net.W₁ 2 = ![0, 1, 0, 0] ∧ net.W₁ 3 = ![0, -1, 0, 0] ∧ net.W₁ 4 = ![0, 0, 0, 1] ∧ net.W₁ 5 = ![0, 0, 0, -1] ∧ net.W₂ 2 = ![1, -1, 1, -1, -1, 1, 0]

noncomputable def ref73 : ExactFiber 4 7 3 := ⟨maxFourNet.padFirst 1, fun x => (Network.padFirst_eval 1 maxFourNet x).trans (maxFourNet_eval x)⟩

/-! ## The seventh row `x₂ - w x₃` -/

theorem pos_component (w : ℝ) (g h : Fin 6 → ℝ) (a b : ℝ)
    (hb : BaseExact ![0, 0, 1, -w] g h a b)
    (hg0 : g 0 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0) (hh0 : h 0 = 0) (hh2 : h 2 = 0)
    (hh3 : h 3 = 0) :
    (ConnectedComponents.mk (quotientMk (paired7Fiber ![0, 0, 1, -w] g h a b hb)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (padFiber 1 sgn63)) := by
  have P : PlanarId (g 1) (g 4) (g 5) a (h 1) (h 4) (h 5) b 1 (-w) := planarId_of_baseExact hb
  obtain ⟨c4, hc4⟩ : ∃ c4 : ℝ, h 4 = c4 := ⟨_, rfl⟩
  rcases lt_trichotomy w 0 with hw | hw | hw
  · rcases classify_wneg hw P with ⟨c1, c5, cab⟩ | ⟨e1, e4, e5, ea, f1, f5⟩
    · exact component_split_std 1 (-w) g h a b hb hg0 hg2 hg3 hh0 hh2 hh3 c1 c5 cab
    · refine component_signed_std 1 (-w) g h a b hb hg0 hg2 hg3 hh0 hh2 hh3 e1 e4 e5 ea f1 f5
        (fun y z hy hz => ?_)
      have : 0 < w * z := mul_pos_of_neg_of_neg hw hz
      rw [relu_of_nonpos (by linarith : 1 * y + -w * z ≤ 0)]
      ring
  · subst hw
    rcases classify_w0 P with ⟨c1, c5, cab⟩ | ⟨e1, e2, e3, f1, f5⟩ |
        ⟨hb1, e1, e4, e5, ea, f1, f4, f5⟩
    · exact component_split_std 1 (-0) g h a b hb hg0 hg2 hg3 hh0 hh2 hh3 c1 c5 cab
    · exact component_signed_K 0 rfl g h a b hb hg0 hg2 hg3 hh0 hh2 hh3 e1 e2 e3 f1 f5
    · have hg : g = gW 0 b := by rw [vec6 g, gW_lit, hg0, hg2, hg3, e1, e4, e5]
      have hh : h = hW 0 b := by rw [vec6 h, hW_lit, hh0, hh2, hh3, f1, f4, f5]
      rw [component_congr rfl hg hh ea rfl hb (baseExact_wide 0 b le_rfl zero_le_one hb1)]
      exact wideFam_component 0 b le_rfl zero_le_one hb1
  · rcases lt_trichotomy w 1 with hw1 | hw1 | hw1
    · rcases classify_wmid hw hw1 P with ⟨c1, c5, cab⟩ | ⟨⟨e1, e4, e5, ea, f1, f5⟩, hb0⟩ |
          ⟨e1, e4, e5, ea, f1, f4, f5, hb1⟩ | ⟨hb1, e1, e4, e5, ea, f1, f4, f5⟩
      · exact component_split_std 1 (-w) g h a b hb hg0 hg2 hg3 hh0 hh2 hh3 c1 c5 cab
      · refine component_signed_std 1 (-w) g h a b hb hg0 hg2 hg3 hh0 hh2 hh3 e1 e4 e5 ea f1 f5
          (fun y z _ _ => ?_)
        rw [hb0]
        ring
      · rw [hc4] at f4
        have hg : g = ![0, 1, 0, 0, 1, w - 1] := by rw [vec6 g, hg0, hg2, hg3, e1, e4, e5]
        have hh : h = hBr c4 := by rw [hBr_lit, vec6 h, hh0, hh2, hh3, f1, hc4, f5]
        rw [component_congr rfl hg hh ea hb1 hb (baseExact_bridgeFam w c4 hw.le hw1.le f4)]
        exact bridgeFam_component w c4 hw.le hw1.le f4
      · have hg : g = gW w b := by rw [vec6 g, gW_lit, hg0, hg2, hg3, e1, e4, e5]
        have hh : h = hW w b := by rw [vec6 h, hW_lit, hh0, hh2, hh3, f1, f4, f5]
        rw [component_congr rfl hg hh ea rfl hb (baseExact_wide w b hw.le hw1.le hb1)]
        exact wideFam_component w b hw.le hw1.le hb1
    · subst hw1
      refine component_prop _ g h a b hb 1 1 zero_le_one (fun i => ?_)
      fin_cases i
      · show (0 : ℝ) = 1 * 0
        ring
      · show (0 : ℝ) = 1 * 0
        ring
      · show (1 : ℝ) = 1 * 1
        ring
      · show (-1 : ℝ) = 1 * -1
        ring
    · rcases classify_wbig hw1 P with ⟨c1, c5⟩ | ⟨⟨e1, e4, e5, ea, f1, f5⟩, hb0⟩ |
          ⟨e1, e4, e5, ea, f1, f4, f5, hb0⟩
      · exact component_split_lin w hw1.le g h a b hb hg0 hg2 hg3 hh0 hh2 hh3 c1 c5
      · refine component_signed_std 1 (-w) g h a b hb hg0 hg2 hg3 hh0 hh2 hh3 e1 e4 e5 ea f1 f5
          (fun y z _ _ => ?_)
        rw [hb0]
        ring
      · have hr : (![0, 0, 1, -w] : Point 4) = rMir w := (rMir_lit w).symm
        have hg : g = gMir w := by rw [gMir_lit, vec6 g, hg0, hg2, hg3, e1, e4, e5]
        have hh : h = hMir w := by rw [hMir_lit, vec6 h, hh0, hh2, hh3, f1, f4, f5]
        rw [component_congr hr hg hh ea hb0 hb (baseExact_mirror w hw1.le)]
        exact mirrorFam_component w hw1.le

/-! ## The seventh row `-(x₂ - w x₃)` -/

theorem neg_component (w : ℝ) (g h : Fin 6 → ℝ) (a b : ℝ)
    (hb : BaseExact ![0, 0, -1, w] g h a b)
    (hg0 : g 0 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0) (hh0 : h 0 = 0) (hh2 : h 2 = 0)
    (hh3 : h 3 = 0) :
    (ConnectedComponents.mk (quotientMk (paired7Fiber ![0, 0, -1, w] g h a b hb)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (padFiber 1 sgn63)) := by
  have P : PlanarId (g 1) (g 4) (g 5) a (h 1) (h 4) (h 5) b (-1) w := planarId_of_baseExact hb
  rcases classify_eps_neg P with ⟨ha, hb0⟩ | ⟨c1, c5, cab⟩
  · subst ha
    subst hb0
    exact paired7_component_of_zero_out _ g h hb
  · exact component_split_std (-1) w g h a b hb hg0 hg2 hg3 hh0 hh2 hh3 c1 c5 cab

/-! ## Every planar seventh row -/

theorem planar_all : PlanarBaseConnectedHyp := by
  intro r g h a b hb hr0 hr1 hg0 hg2 hg3 hh0 hh2 hh3
  rcases lt_trichotomy (r 2) 0 with h2 | h2 | h2
  · have hne : r 2 ≠ 0 := h2.ne
    obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 / -(r 2) := ⟨_, rfl⟩
    have hc : 0 < c := by rw [hcdef]; exact div_pos one_pos (by linarith)
    have e : c • r = ![0, 0, -1, c * r 3] := by
      funext i
      fin_cases i
      · show c * r 0 = 0
        rw [hr0, mul_zero]
      · show c * r 1 = 0
        rw [hr1, mul_zero]
      · show c * r 2 = -1
        rw [hcdef]
        field_simp
      · rfl
    rw [mk_rescale hb hc]
    have hbN : BaseExact ![0, 0, -1, c * r 3] g h (a / c) (b / c) := e ▸ baseExact_rescale hb hc
    rw [component_congr e rfl rfl rfl rfl (baseExact_rescale hb hc) hbN]
    exact neg_component (c * r 3) g h (a / c) (b / c) hbN hg0 hg2 hg3 hh0 hh2 hh3
  · rcases lt_trichotomy (r 3) 0 with h3 | h3 | h3
    · refine component_prop r g h a b hb 5 (-(r 3)) (by linarith) (fun i => ?_)
      fin_cases i
      · show r 0 = -(r 3) * 0
        rw [hr0]
        ring
      · show r 1 = -(r 3) * 0
        rw [hr1]
        ring
      · show r 2 = -(r 3) * 0
        rw [h2]
        ring
      · show r 3 = -(r 3) * -1
        ring
    · refine component_prop r g h a b hb 1 0 le_rfl (fun i => ?_)
      fin_cases i
      · show r 0 = 0 * 0
        rw [hr0]
        ring
      · show r 1 = 0 * 0
        rw [hr1]
        ring
      · show r 2 = 0 * 1
        rw [h2]
        ring
      · show r 3 = 0 * -1
        rw [h3]
        ring
    · refine component_prop r g h a b hb 4 (r 3) h3.le (fun i => ?_)
      fin_cases i
      · show r 0 = r 3 * 0
        rw [hr0]
        ring
      · show r 1 = r 3 * 0
        rw [hr1]
        ring
      · show r 2 = r 3 * 0
        rw [h2]
        ring
      · show r 3 = r 3 * 1
        ring
  · have hne : r 2 ≠ 0 := h2.ne'
    obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 / r 2 := ⟨_, rfl⟩
    have hc : 0 < c := by rw [hcdef]; exact div_pos one_pos h2
    have e : c • r = ![0, 0, 1, -(-(c * r 3))] := by
      funext i
      fin_cases i
      · show c * r 0 = 0
        rw [hr0, mul_zero]
      · show c * r 1 = 0
        rw [hr1, mul_zero]
      · show c * r 2 = 1
        rw [hcdef]
        field_simp
      · show c * r 3 = -(-(c * r 3))
        rw [neg_neg]
    rw [mk_rescale hb hc]
    have hbP : BaseExact ![0, 0, 1, -(-(c * r 3))] g h (a / c) (b / c) :=
      e ▸ baseExact_rescale hb hc
    rw [component_congr e rfl rfl rfl rfl (baseExact_rescale hb hc) hbP]
    exact pos_component (-(c * r 3)) g h (a / c) (b / c) hbP hg0 hg2 hg3 hh0 hh2 hh3

/-! ## From `P7FormId` to `paired7` -/

theorem eq_paired7_of_P7FormId (net : Network 4 7 3) (h : P7FormId net) :
    net = paired7 (net.W₁ (Fin.natAdd 6 (0 : Fin 1))) (fun j => net.W₂ 0 (Fin.castAdd 1 j))
      (fun j => net.W₂ 1 (Fin.castAdd 1 j)) (net.W₂ 0 (Fin.natAdd 6 (0 : Fin 1)))
      (net.W₂ 1 (Fin.natAdd 6 (0 : Fin 1))) := by
  obtain ⟨⟨hb1, hb2, hb3⟩, hw3, h0, h1, h2, h3, h4, h5, hW2⟩ := h
  apply C74.net_ext
  · funext j i
    obtain ⟨j₀, rfl⟩ : ∃ j₀ : Fin (6 + 1), j₀ = j := ⟨j, rfl⟩
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j₀
    · show net.W₁ (Fin.castAdd 1 j') i =
        Fin.append maxFourNet.W₁ (fun _ : Fin 1 => net.W₁ (Fin.natAdd 6 (0 : Fin 1))) (Fin.castAdd 1 j') i
      rw [Fin.append_left]
      fin_cases j'
      · show net.W₁ 0 i = maxFourNet.W₁ 0 i
        rw [h0]
        rfl
      · show net.W₁ 1 i = maxFourNet.W₁ 1 i
        rw [h1]
        rfl
      · show net.W₁ 2 i = maxFourNet.W₁ 2 i
        rw [h2]
        rfl
      · show net.W₁ 3 i = maxFourNet.W₁ 3 i
        rw [h3]
        rfl
      · show net.W₁ 4 i = maxFourNet.W₁ 4 i
        rw [h4]
        rfl
      · show net.W₁ 5 i = maxFourNet.W₁ 5 i
        rw [h5]
        rfl
    · show net.W₁ (Fin.natAdd 6 j') i =
        Fin.append maxFourNet.W₁ (fun _ : Fin 1 => net.W₁ (Fin.natAdd 6 (0 : Fin 1))) (Fin.natAdd 6 j') i
      rw [Fin.append_right]
      fin_cases j'
      rfl
  · exact hb1
  · funext k j
    obtain ⟨j₀, rfl⟩ : ∃ j₀ : Fin (6 + 1), j₀ = j := ⟨j, rfl⟩
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j₀
    · show net.W₂ k (Fin.castAdd 1 j') =
        Fin.append ((![fun j => net.W₂ 0 (Fin.castAdd 1 j), fun j => net.W₂ 1 (Fin.castAdd 1 j),
          pairedOuterCoefficients] : Fin 3 → Fin 6 → ℝ) k)
          (fun _ : Fin 1 => (![net.W₂ 0 (Fin.natAdd 6 (0 : Fin 1)),
            net.W₂ 1 (Fin.natAdd 6 (0 : Fin 1)), 0] : Fin 3 → ℝ) k) (Fin.castAdd 1 j')
      rw [Fin.append_left]
      fin_cases k
      · rfl
      · rfl
      · show net.W₂ 2 (Fin.castAdd 1 j') = pairedOuterCoefficients j'
        rw [hW2]
        fin_cases j' <;> rfl
    · show net.W₂ k (Fin.natAdd 6 j') =
        Fin.append ((![fun j => net.W₂ 0 (Fin.castAdd 1 j), fun j => net.W₂ 1 (Fin.castAdd 1 j),
          pairedOuterCoefficients] : Fin 3 → Fin 6 → ℝ) k)
          (fun _ : Fin 1 => (![net.W₂ 0 (Fin.natAdd 6 (0 : Fin 1)),
            net.W₂ 1 (Fin.natAdd 6 (0 : Fin 1)), 0] : Fin 3 → ℝ) k) (Fin.natAdd 6 j')
      rw [Fin.append_right]
      fin_cases j'
      fin_cases k
      · rfl
      · rfl
      · show net.W₂ 2 (Fin.natAdd 6 (0 : Fin 1)) = 0
        rw [hW2]
        rfl
  · exact hb2
  · exact hw3
  · exact hb3

/-! ## The headline -/

theorem baseConnectedId (net : ExactFiber 4 7 3) (h : P7FormId net.val) :
    (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk ref73) := by
  have e := eq_paired7_of_P7FormId net.val h
  have hex : BaseExact (net.val.W₁ (Fin.natAdd 6 (0 : Fin 1))) (fun j => net.val.W₂ 0 (Fin.castAdd 1 j))
      (fun j => net.val.W₂ 1 (Fin.castAdd 1 j)) (net.val.W₂ 0 (Fin.natAdd 6 (0 : Fin 1)))
      (net.val.W₂ 1 (Fin.natAdd 6 (0 : Fin 1))) :=
    baseExact_of_paired7_exact (fun x => by rw [← e]; exact net.property x)
  have hnet : net = paired7Fiber _ _ _ _ _ hex := Subtype.ext e
  have href : ref73 = padFiber 1 sgn63 := rfl
  rw [hnet, href]
  exact baseConnected_of_planar planar_all _ _ _ _ _ hex

end MaxCaterpillar.Fiber.WipPlanar73
