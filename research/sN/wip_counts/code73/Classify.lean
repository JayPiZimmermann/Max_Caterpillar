import research.sN.wip_counts.code73.Local
import research.sN.wip_counts.code73.Maps

/-! # Exact bases over a code without `x3`

After the base ignores `x0` (`g 0 = h 0 = 0`, `r 0 = 0`), every code line crossed by the
`x1`-direction is used either linearly or in common mode by the two base neurons
(`kinkEq0`, `kinkEq6`), and a common-mode nonlinear code line forces both base neurons to be
active everywhere (`allActive`). Result: `classify`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipCode73

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber BigOperators Filter Topology

/-- Kink sum of a base preactivation at `p` in direction `v`. -/
noncomputable def kink (U : Code) (r : Point 4) (g : Fin 7 → ℝ) (p v : Point 4) : ℝ :=
  ∑ j, if pre1 U r p j = 0 then g j * |pre1 U r v j| else 0

lemma line_id {U : Code} {r : Point 4} {g h : Fin 7 → ℝ} (hb : BaseId U r g h) (p v : Point 4)
    (hv2 : v 2 = 0) (hv3 : v 3 = 0) :
    ∃ A A' : ℝ, ∀ᶠ s in 𝓝 (0 : ℝ), relu (bf U r g p + A * s + kink U r g p v * relu s) -
      relu (bf U r h p + A' * s + kink U r h p v * relu s) = max (p 2) (p 3) := by
  obtain ⟨A, hA⟩ := bf_local U r g p v
  obtain ⟨A', hA'⟩ := bf_local U r h p v
  refine ⟨A, A', ?_⟩
  filter_upwards [hA, hA'] with s hs hs'
  unfold kink
  rw [← hs, ← hs']
  have e := hb (p + s • v)
  have e2 : (p + s • v) 2 = p 2 := by
    show p 2 + s * v 2 = p 2
    rw [hv2, mul_zero, add_zero]
  have e3 : (p + s • v) 3 = p 3 := by
    show p 3 + s * v 3 = p 3
    rw [hv3, mul_zero, add_zero]
  rw [e2, e3] at e
  exact e

/-- A linear parametrized plane with coordinates `x2 = y`, `x3 = z`. -/
structure Plane (xP : ℝ → ℝ → Point 4) : Prop where
  add : ∀ y z y' z', xP (y + y') (z + z') = xP y z + xP y' z'
  neg : ∀ y z, xP (-y) (-z) = -xP y z
  cont : Continuous (fun p : ℝ × ℝ => xP p.1 p.2)
  c2 : ∀ y z, xP y z 2 = y
  c3 : ∀ y z, xP y z 3 = z

/-- **Kinks of the two base neurons agree along a crossed plane.** -/
theorem plane_kink {U : Code} {r : Point 4} {g h : Fin 7 → ℝ} (hb : BaseId U r g h)
    {xP : ℝ → ℝ → Point 4} (hP : Plane xP) (v : Point 4) (hv2 : v 2 = 0) (hv3 : v 3 = 0)
    (Kg Kh a1 b1 a2 b2 : ℝ) (h1 : a1 ≠ 0 ∨ b1 ≠ 0) (h2 : a2 ≠ 0 ∨ b2 ≠ 0)
    (hK : ∀ y z, z ≠ 0 → a1 * y + b1 * z ≠ 0 → a2 * y + b2 * z ≠ 0 →
      kink U r g (xP y z) v = Kg ∧ kink U r h (xP y z) v = Kh) : Kg = Kh := by
  by_contra hne
  have hvert : ∀ y z, z ≠ 0 → max y z ≠ 0 → a1 * y + b1 * z ≠ 0 → a2 * y + b2 * z ≠ 0 →
      (Kh ≠ 0 → bf U r g (xP y z) = relu (max y z)) ∧
      (Kg ≠ 0 → bf U r h (xP y z) = relu (-max y z)) := by
    intro y z hz hm ha hb'
    obtain ⟨A, A', hev⟩ := line_id hb (xP y z) v hv2 hv3
    obtain ⟨kg, kh⟩ := hK y z hz ha hb'
    rw [kg, kh, hP.c2, hP.c3] at hev
    have hv := vertex hm hev
    exact ⟨fun hKh => hv.1 hne hKh, fun hKg => hv.2.1 hne hKg⟩
  have hbfc : ∀ q : Fin 7 → ℝ, Continuous (fun p : ℝ × ℝ => bf U r q (xP p.1 p.2)) :=
    fun q => (continuous_bf U r q).comp hP.cont
  have hmax : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
  by_cases hKh : Kh = 0
  · have hKg : Kg ≠ 0 := fun e => hne (by rw [e, hKh])
    have hall := generic_ext (fun y z => bf U r h (xP y z) - relu (-max y z))
      ((hbfc h).sub (continuous_relu.comp hmax.neg)) a1 b1 a2 b2 h1 h2
      (fun y z hz hm ha hb' => by
        show bf U r h (xP y z) - relu (-max y z) = 0
        rw [(hvert y z hz hm ha hb').2 hKg]; ring)
    exact odd_contra U r h xP hP.add hP.neg (fun y z => relu (-max y z)) odd_relu_neg_max
      (fun y z => by have := hall y z; simp only at this; linarith)
  · have hall := generic_ext (fun y z => bf U r g (xP y z) - relu (max y z))
      ((hbfc g).sub (continuous_relu.comp hmax)) a1 b1 a2 b2 h1 h2
      (fun y z hz hm ha hb' => by
        show bf U r g (xP y z) - relu (max y z) = 0
        rw [(hvert y z hz hm ha hb').1 hKh]; ring)
    exact odd_contra U r g xP hP.add hP.neg (fun y z => relu (max y z)) odd_relu_max
      (fun y z => by have := hall y z; simp only at this; linarith)

/-- At a vertex where both kinks are nonzero, the two base neurons differ by the target. -/
theorem plane_diff {U : Code} {r : Point 4} {g h : Fin 7 → ℝ} (hb : BaseId U r g h)
    {xP : ℝ → ℝ → Point 4} (hP : Plane xP) (v : Point 4) (hv2 : v 2 = 0) (hv3 : v 3 = 0)
    (Kg Kh : ℝ) (hKg : Kg ≠ 0) (hKh : Kh ≠ 0) (y z : ℝ) (hm : max y z ≠ 0)
    (hK : kink U r g (xP y z) v = Kg ∧ kink U r h (xP y z) v = Kh) :
    bf U r g (xP y z) - bf U r h (xP y z) = max y z := by
  obtain ⟨A, A', hev⟩ := line_id hb (xP y z) v hv2 hv3
  rw [hK.1, hK.2, hP.c2, hP.c3] at hev
  exact (vertex hm hev).2.2 hKg hKh

/-! ## The plane of code row 0 -/

noncomputable def xP0 (U : Code) (y z : ℝ) : Point 4 := ![0, -(U 0 1 * z) / U 0 0, y, z]

def e1v : Point 4 := ![0, 1, 0, 0]

lemma plane_xP0 (U : Code) : Plane (xP0 U) where
  add := by
    intro y z y' z'
    funext i
    fin_cases i
    · show (0 : ℝ) = 0 + 0
      ring
    · show -(U 0 1 * (z + z')) / U 0 0 = -(U 0 1 * z) / U 0 0 + -(U 0 1 * z') / U 0 0
      ring
    · rfl
    · rfl
  neg := by
    intro y z
    funext i
    fin_cases i
    · show (0 : ℝ) = -0
      ring
    · show -(U 0 1 * -z) / U 0 0 = -(-(U 0 1 * z) / U 0 0)
      ring
    · rfl
    · rfl
  cont := by
    show Continuous (fun p : ℝ × ℝ => (![0, -(U 0 1 * p.2) / U 0 0, p.1, p.2] : Point 4))
    exact cont_v4 continuous_const ((continuous_const.mul continuous_snd).neg.div_const _)
      continuous_fst continuous_snd
  c2 := fun _ _ => rfl
  c3 := fun _ _ => rfl

lemma pre1_xP0_6 {U : Code} {r : Point 4} (hr0 : r 0 = 0) (hU0 : U 0 0 ≠ 0) (y z : ℝ) :
    pre1 U r (xP0 U y z) 6 = r 2 * y + (r 3 - r 1 * U 0 1 / U 0 0) * z := by
  show lin r (xP0 U y z) = _
  rw [lin4, hr0]
  show 0 * 0 + r 1 * (-(U 0 1 * z) / U 0 0) + r 2 * y + r 3 * z = _
  field_simp
  ring

lemma kink_xP0 {U : Code} {r : Point 4} (g : Fin 7 → ℝ) (hg0 : g 0 = 0) (hr0 : r 0 = 0)
    (hU0 : U 0 0 ≠ 0) (hdet : cdet U ≠ 0) (y z : ℝ) (hz : z ≠ 0)
    (h6 : r 1 = 0 ∨ pre1 U r (xP0 U y z) 6 ≠ 0) :
    kink U r g (xP0 U y z) e1v = (g 2 + g 3) * |U 0 0| := by
  unfold kink
  simp only [sum7]
  have hq : U 1 0 * (-(U 0 1 * z) / U 0 0) + U 1 1 * z = z * cdet U / U 0 0 := by
    unfold cdet
    field_simp
    ring
  have p2 : pre1 U r (xP0 U y z) 2 = 0 := by
    show U 0 0 * (-(U 0 1 * z) / U 0 0) + U 0 1 * z = 0
    field_simp
    ring
  have p3 : pre1 U r (xP0 U y z) 3 = 0 := by
    show -(U 0 0 * (-(U 0 1 * z) / U 0 0) + U 0 1 * z) = 0
    field_simp
    ring
  have p4 : pre1 U r (xP0 U y z) 4 ≠ 0 := by
    show U 1 0 * (-(U 0 1 * z) / U 0 0) + U 1 1 * z ≠ 0
    rw [hq]
    exact div_ne_zero (mul_ne_zero hz hdet) hU0
  have p5 : pre1 U r (xP0 U y z) 5 ≠ 0 := by
    show -(U 1 0 * (-(U 0 1 * z) / U 0 0) + U 1 1 * z) ≠ 0
    rw [hq, neg_ne_zero]
    exact div_ne_zero (mul_ne_zero hz hdet) hU0
  have w1 : pre1 U r e1v 1 = 0 := by
    show (0 : ℝ) - 0 = 0
    ring
  have w2 : pre1 U r e1v 2 = U 0 0 := by
    show U 0 0 * 1 + U 0 1 * 0 = U 0 0
    ring
  have w3 : pre1 U r e1v 3 = -U 0 0 := by
    show -(U 0 0 * 1 + U 0 1 * 0) = -U 0 0
    ring
  have w6 : pre1 U r e1v 6 = r 1 := by
    show lin r e1v = r 1
    rw [lin4]
    show r 0 * 0 + r 1 * 1 + r 2 * 0 + r 3 * 0 = r 1
    ring
  have t0 : (if pre1 U r (xP0 U y z) 0 = 0 then g 0 * |pre1 U r e1v 0| else 0) = 0 := by
    rw [hg0]
    split_ifs <;> simp
  have t1 : (if pre1 U r (xP0 U y z) 1 = 0 then g 1 * |pre1 U r e1v 1| else 0) = 0 := by
    rw [w1]
    split_ifs <;> simp
  have t6 : (if pre1 U r (xP0 U y z) 6 = 0 then g 6 * |pre1 U r e1v 6| else 0) = 0 := by
    rcases h6 with h6 | h6
    · rw [w6, h6]
      split_ifs <;> simp
    · rw [if_neg h6]
  rw [t0, t1, t6, if_pos p2, if_pos p3, if_neg p4, if_neg p5, w2, w3, abs_neg]
  ring

/-- **Code row 0 is used linearly or in common mode.** -/
theorem kinkEq0 {U : Code} {r : Point 4} {g h : Fin 7 → ℝ} (hb : BaseId U r g h)
    (hg0 : g 0 = 0) (hh0 : h 0 = 0) (hr0 : r 0 = 0) (hU0 : U 0 0 ≠ 0) (hdet : cdet U ≠ 0)
    (hgen : r 1 = 0 ∨ r 2 ≠ 0 ∨ r 3 * U 0 0 - r 1 * U 0 1 ≠ 0) :
    g 2 + g 3 = h 2 + h 3 := by
  have hU : |U 0 0| ≠ 0 := (abs_pos.mpr hU0).ne'
  have key : (g 2 + g 3) * |U 0 0| = (h 2 + h 3) * |U 0 0| := by
    by_cases hr1 : r 1 = 0
    · exact plane_kink hb (plane_xP0 U) e1v rfl rfl _ _ 0 1 0 1 (Or.inr one_ne_zero)
        (Or.inr one_ne_zero)
        (fun y z hz _ _ => ⟨kink_xP0 g hg0 hr0 hU0 hdet y z hz (Or.inl hr1),
          kink_xP0 h hh0 hr0 hU0 hdet y z hz (Or.inl hr1)⟩)
    · have hab : r 2 ≠ 0 ∨ r 3 - r 1 * U 0 1 / U 0 0 ≠ 0 := by
        rcases hgen with h' | h' | h'
        · exact absurd h' hr1
        · exact Or.inl h'
        · right
          intro e
          apply h'
          have : r 3 * U 0 0 - r 1 * U 0 1 = (r 3 - r 1 * U 0 1 / U 0 0) * U 0 0 := by
            rw [sub_mul, div_mul_cancel _ hU0]
          rw [this, e, zero_mul]
      exact plane_kink hb (plane_xP0 U) e1v rfl rfl _ _ (r 2) (r 3 - r 1 * U 0 1 / U 0 0) 0 1
        hab (Or.inr one_ne_zero)
        (fun y z hz ha _ => by
          have h6 : r 1 = 0 ∨ pre1 U r (xP0 U y z) 6 ≠ 0 :=
            Or.inr (by rw [pre1_xP0_6 hr0 hU0]; exact ha)
          exact ⟨kink_xP0 g hg0 hr0 hU0 hdet y z hz h6, kink_xP0 h hh0 hr0 hU0 hdet y z hz h6⟩)
  exact mul_right_cancel₀ hU key

/-! ## The plane of the seventh row -/

noncomputable def xQ (r : Point 4) (y z : ℝ) : Point 4 := ![0, -(r 2 * y + r 3 * z) / r 1, y, z]

lemma plane_xQ (r : Point 4) : Plane (xQ r) where
  add := by
    intro y z y' z'
    funext i
    fin_cases i
    · show (0 : ℝ) = 0 + 0
      ring
    · show -(r 2 * (y + y') + r 3 * (z + z')) / r 1 =
        -(r 2 * y + r 3 * z) / r 1 + -(r 2 * y' + r 3 * z') / r 1
      ring
    · rfl
    · rfl
  neg := by
    intro y z
    funext i
    fin_cases i
    · show (0 : ℝ) = -0
      ring
    · show -(r 2 * -y + r 3 * -z) / r 1 = -(-(r 2 * y + r 3 * z) / r 1)
      ring
    · rfl
    · rfl
  cont := by
    show Continuous (fun p : ℝ × ℝ => (![0, -(r 2 * p.1 + r 3 * p.2) / r 1, p.1, p.2] : Point 4))
    exact cont_v4 continuous_const
      (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).neg.div_const _)
      continuous_fst continuous_snd
  c2 := fun _ _ => rfl
  c3 := fun _ _ => rfl

lemma cl_xQ (U : Code) {r : Point 4} (hr1 : r 1 ≠ 0) (k : Fin 2) (y z : ℝ) :
    cl U k (xQ r y z) = (-(U k 0 * r 2) / r 1) * y + (U k 1 - U k 0 * r 3 / r 1) * z := by
  show U k 0 * (-(r 2 * y + r 3 * z) / r 1) + U k 1 * z = _
  field_simp
  ring

lemma kink_xQ {U : Code} {r : Point 4} (g : Fin 7 → ℝ) (hg0 : g 0 = 0) (hr0 : r 0 = 0)
    (hr1 : r 1 ≠ 0) (y z : ℝ) (hc0 : cl U 0 (xQ r y z) ≠ 0) (hc1 : cl U 1 (xQ r y z) ≠ 0) :
    kink U r g (xQ r y z) e1v = g 6 * |r 1| := by
  unfold kink
  simp only [sum7]
  have p6 : pre1 U r (xQ r y z) 6 = 0 := by
    show lin r (xQ r y z) = 0
    rw [lin4, hr0]
    show 0 * 0 + r 1 * (-(r 2 * y + r 3 * z) / r 1) + r 2 * y + r 3 * z = 0
    field_simp
    ring
  have p2 : pre1 U r (xQ r y z) 2 ≠ 0 := hc0
  have p3 : pre1 U r (xQ r y z) 3 ≠ 0 := neg_ne_zero.mpr hc0
  have p4 : pre1 U r (xQ r y z) 4 ≠ 0 := hc1
  have p5 : pre1 U r (xQ r y z) 5 ≠ 0 := neg_ne_zero.mpr hc1
  have w1 : pre1 U r e1v 1 = 0 := by
    show (0 : ℝ) - 0 = 0
    ring
  have w6 : pre1 U r e1v 6 = r 1 := by
    show lin r e1v = r 1
    rw [lin4]
    show r 0 * 0 + r 1 * 1 + r 2 * 0 + r 3 * 0 = r 1
    ring
  have t0 : (if pre1 U r (xQ r y z) 0 = 0 then g 0 * |pre1 U r e1v 0| else 0) = 0 := by
    rw [hg0]
    split_ifs <;> simp
  have t1 : (if pre1 U r (xQ r y z) 1 = 0 then g 1 * |pre1 U r e1v 1| else 0) = 0 := by
    rw [w1]
    split_ifs <;> simp
  rw [t0, t1, if_neg p2, if_neg p3, if_neg p4, if_neg p5, if_pos p6, w6]
  ring

lemma form_ne {U : Code} {r : Point 4} (hr1 : r 1 ≠ 0) (k : Fin 2) (hUk : U k 0 ≠ 0)
    (hgen : r 2 ≠ 0 ∨ r 3 * U k 0 - r 1 * U k 1 ≠ 0) :
    -(U k 0 * r 2) / r 1 ≠ 0 ∨ U k 1 - U k 0 * r 3 / r 1 ≠ 0 := by
  rcases hgen with h' | h'
  · left
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hUk h')) hr1
  · right
    intro e
    apply h'
    have : r 3 * U k 0 - r 1 * U k 1 = -(r 1 * (U k 1 - U k 0 * r 3 / r 1)) := by
      field_simp
      ring
    rw [this, e, mul_zero, neg_zero]

/-- **The seventh row is used in common mode.** -/
theorem kinkEq6 {U : Code} {r : Point 4} {g h : Fin 7 → ℝ} (hb : BaseId U r g h)
    (hg0 : g 0 = 0) (hh0 : h 0 = 0) (hr0 : r 0 = 0) (hr1 : r 1 ≠ 0) (hU0 : U 0 0 ≠ 0)
    (hU1 : U 1 0 ≠ 0) (hgen0 : r 2 ≠ 0 ∨ r 3 * U 0 0 - r 1 * U 0 1 ≠ 0)
    (hgen1 : r 2 ≠ 0 ∨ r 3 * U 1 0 - r 1 * U 1 1 ≠ 0) : g 6 = h 6 := by
  have hr : |r 1| ≠ 0 := (abs_pos.mpr hr1).ne'
  have key : g 6 * |r 1| = h 6 * |r 1| :=
    plane_kink hb (plane_xQ r) e1v rfl rfl _ _ _ _ _ _ (form_ne hr1 0 hU0 hgen0)
      (form_ne hr1 1 hU1 hgen1)
      (fun y z _ ha hb' => by
        have hc0 : cl U 0 (xQ r y z) ≠ 0 := by rw [cl_xQ U hr1]; exact ha
        have hc1 : cl U 1 (xQ r y z) ≠ 0 := by rw [cl_xQ U hr1]; exact hb'
        exact ⟨kink_xQ g hg0 hr0 hr1 y z hc0 hc1, kink_xQ h hh0 hr0 hr1 y z hc0 hc1⟩)
  exact mul_right_cancel₀ hr key

/-! ## A nonlinear common-mode code line forces both base neurons to be active -/

theorem allActive {U : Code} {r : Point 4} {g h : Fin 7 → ℝ} (hb : BaseId U r g h)
    (hg0 : g 0 = 0) (hh0 : h 0 = 0) (hr0 : r 0 = 0) (hU0 : U 0 0 ≠ 0) (hdet : cdet U ≠ 0)
    (hgen : r 1 = 0 ∨ r 2 ≠ 0 ∨ r 3 * U 0 0 - r 1 * U 0 1 ≠ 0)
    (hc0 : g 2 + g 3 = h 2 + h 3) (hc1 : g 4 + g 5 = h 4 + h 5) (h6 : r 1 ≠ 0 → g 6 = h 6)
    (hnz : g 2 + g 3 ≠ 0) :
    ∀ x, bf U r g x - bf U r h x = max (x 2) (x 3) := by
  set E1 := g 1 - h 1 with hE1
  set E2 := g 2 - h 2 with hE2
  set E4 := g 4 - h 4 with hE4
  set E6 := g 6 - h 6 with hE6
  have hD : ∀ x, bf U r g x - bf U r h x =
      E1 * relu (x 2 - x 3) + E2 * cl U 0 x + E4 * cl U 1 x + E6 * relu (lin r x) := by
    intro x
    rw [bf_expand, bf_expand, hg0, hh0]
    have a := relu_sub_relu_neg (cl U 0 x)
    have b := relu_sub_relu_neg (cl U 1 x)
    have hg3 : g 3 = h 2 + h 3 - g 2 := by linarith
    have hg5 : g 5 = h 4 + h 5 - g 4 := by linarith
    rw [hg3, hg5]
    linear_combination (g 2 - h 2) * a + (g 4 - h 4) * b
  -- the `x1`-coefficient of the difference vanishes
  have hΛ : E2 * U 0 0 + E4 * U 1 0 = 0 := by
    by_contra hne
    set L := E2 * U 0 0 + E4 * U 1 0 with hL
    set c := |E1| + |E6 * relu (r 2)| + 1 with hc
    set t := -c / L with ht
    let x : Point 4 := ![0, t, 1, 0]
    have hx := hb x
    have hm : max (x 2) (x 3) = 1 := by
      show max (1 : ℝ) 0 = 1
      norm_num
    have e4 : E6 * relu (lin r x) = E6 * relu (r 2) := by
      by_cases hr1 : r 1 = 0
      · congr 2
        rw [lin4, hr0, hr1]
        show 0 * 0 + 0 * t + r 2 * 1 + r 3 * 0 = r 2
        ring
      · have : E6 = 0 := by rw [hE6, h6 hr1]; ring
        rw [this, zero_mul, zero_mul]
    have hDx : bf U r g x - bf U r h x = E1 + L * t + E6 * relu (r 2) := by
      rw [hD, e4]
      have e1 : relu (x 2 - x 3) = 1 := by
        show relu ((1 : ℝ) - 0) = 1
        norm_num [relu]
      have e2 : cl U 0 x = U 0 0 * t := by
        show U 0 0 * t + U 0 1 * 0 = U 0 0 * t
        ring
      have e3 : cl U 1 x = U 1 0 * t := by
        show U 1 0 * t + U 1 1 * 0 = U 1 0 * t
        ring
      rw [e1, e2, e3, hL]
      ring
    have hLt : L * t = -c := by rw [ht]; exact mul_div_cancel' (-c) hne
    have hneg : bf U r g x - bf U r h x < 0 := by
      rw [hDx, hLt, hc]
      have := le_abs_self E1
      have := le_abs_self (E6 * relu (r 2))
      linarith
    have hle : relu (bf U r g x) ≤ relu (bf U r h x) := max_le_max le_rfl (by linarith)
    rw [hm] at hx
    linarith
  -- the difference depends only on `(x2, x3)`
  let D0 : ℝ → ℝ → ℝ := fun y z =>
    E1 * relu (y - z) + (E2 * U 0 1 + E4 * U 1 1) * z + E6 * relu (r 2 * y + r 3 * z)
  have hD0 : ∀ x, bf U r g x - bf U r h x = D0 (x 2) (x 3) := by
    intro x
    rw [hD]
    have e6 : E6 * relu (lin r x) = E6 * relu (r 2 * x 2 + r 3 * x 3) := by
      by_cases hr1 : r 1 = 0
      · congr 2
        rw [lin4, hr0, hr1]
        ring
      · have : E6 = 0 := by rw [hE6, h6 hr1]; ring
        rw [this, zero_mul, zero_mul]
    rw [e6]
    show _ = E1 * relu (x 2 - x 3) + (E2 * U 0 1 + E4 * U 1 1) * x 3 +
      E6 * relu (r 2 * x 2 + r 3 * x 3)
    unfold cl
    linear_combination x 1 * hΛ
  -- generic points of the code plane
  have hU : |U 0 0| ≠ 0 := (abs_pos.mpr hU0).ne'
  have hKg : (g 2 + g 3) * |U 0 0| ≠ 0 := mul_ne_zero hnz hU
  have hKh : (h 2 + h 3) * |U 0 0| ≠ 0 := mul_ne_zero (by rw [← hc0]; exact hnz) hU
  have hgen' : ∀ y z, z ≠ 0 → max y z ≠ 0 → (r 1 = 0 ∨ pre1 U r (xP0 U y z) 6 ≠ 0) →
      D0 y z - max y z = 0 := by
    intro y z hz hm h6'
    have := plane_diff hb (plane_xP0 U) e1v rfl rfl _ _ hKg hKh y z hm
      ⟨kink_xP0 g hg0 hr0 hU0 hdet y z hz h6', kink_xP0 h hh0 hr0 hU0 hdet y z hz h6'⟩
    rw [hD0, (plane_xP0 U).c2, (plane_xP0 U).c3] at this
    rw [this]
    ring
  have hcont : Continuous (fun p : ℝ × ℝ => D0 p.1 p.2 - max p.1 p.2) := by
    show Continuous (fun p : ℝ × ℝ => E1 * relu (p.1 - p.2) + (E2 * U 0 1 + E4 * U 1 1) * p.2 +
      E6 * relu (r 2 * p.1 + r 3 * p.2) - max p.1 p.2)
    exact (((continuous_const.mul (continuous_relu.comp (continuous_fst.sub continuous_snd))).add
      (continuous_const.mul continuous_snd)).add (continuous_const.mul (continuous_relu.comp
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))))).sub
      (continuous_fst.max continuous_snd)
  have hall : ∀ y z, D0 y z - max y z = 0 := by
    by_cases hr1 : r 1 = 0
    · exact generic_ext (fun y z => D0 y z - max y z) hcont 0 1 0 1 (Or.inr one_ne_zero)
        (Or.inr one_ne_zero) (fun y z hz hm _ _ => hgen' y z hz hm (Or.inl hr1))
    · have hab : r 2 ≠ 0 ∨ r 3 - r 1 * U 0 1 / U 0 0 ≠ 0 := by
        rcases hgen with h' | h' | h'
        · exact absurd h' hr1
        · exact Or.inl h'
        · right
          intro e
          apply h'
          have : r 3 * U 0 0 - r 1 * U 0 1 = (r 3 - r 1 * U 0 1 / U 0 0) * U 0 0 := by
            rw [sub_mul, div_mul_cancel _ hU0]
          rw [this, e, zero_mul]
      exact generic_ext (fun y z => D0 y z - max y z) hcont (r 2) (r 3 - r 1 * U 0 1 / U 0 0) 0 1
        hab (Or.inr one_ne_zero)
        (fun y z hz hm ha _ => hgen' y z hz hm (Or.inr (by rw [pre1_xP0_6 hr0 hU0]; exact ha)))
  intro x
  rw [hD0]
  have := hall (x 2) (x 3)
  linarith

end MaxCaterpillar.Fiber.WipCode73
