import MaxCaterpillar.Frontier.Basic

/-! # z5 / Base2D: exact two-neuron planar bases on two lines

A function on `ℝ²` that is linear on the four closed quadrants is determined by its values on
the axis rays `E = (1,0)`, `N = (0,1)`, `W = (-1,0)`, `S = (0,-1)` (`bf`). For three such
functions the identity `σ∘G - σ∘H = M` (`Ok`) is equivalent to the four axis identities and one
sign condition per quadrant (`Good`; `ok_of_good`, `good_of_ok`).

`pp2d` : for `M = mvb c μ` with `c < 1`, `μ > 0`, every solution is joined by one segment, along
which `c` moves linearly to `0`, to a solution whose `W` values vanish.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open MaxCaterpillar MaxCaterpillar.Frontier

/-- Values on the four axis rays. -/
structure Ax4 where
  E : ℝ
  N : ℝ
  W : ℝ
  S : ℝ

/-- The function with axis values `G`, linear on each closed quadrant. -/
noncomputable def bf (G : Ax4) (x y : ℝ) : ℝ :=
  G.E * relu x + G.N * relu y + G.W * relu (-x) + G.S * relu (-y)

def Ok (G H M : Ax4) : Prop := ∀ x y : ℝ, relu (bf G x y) - relu (bf H x y) = bf M x y

def QOK (g1 g2 h1 h2 : ℝ) : Prop := (0 ≤ g1 * g2 ∧ 0 ≤ h1 * h2) ∨ (h1 = -g1 ∧ h2 = -g2)

def Good (G H M : Ax4) : Prop :=
  relu G.E - relu H.E = M.E ∧ relu G.N - relu H.N = M.N ∧ relu G.W - relu H.W = M.W ∧
    relu G.S - relu H.S = M.S ∧ QOK G.E G.N H.E H.N ∧ QOK G.N G.W H.N H.W ∧
    QOK G.W G.S H.W H.S ∧ QOK G.S G.E H.S H.E

/-- The base `max(y,z)` in the coordinates `x = y - z`, `w = a_y y + a_z z`:
`c = a_y/(a_y+a_z)`, `μ = 1/(a_y+a_z)`. -/
def mvb (c μ : ℝ) : Ax4 := ⟨1 - c, μ, c, -μ⟩

def lerp4 (G G' : Ax4) (t : ℝ) : Ax4 :=
  ⟨(1 - t) * G.E + t * G'.E, (1 - t) * G.N + t * G'.N, (1 - t) * G.W + t * G'.W,
    (1 - t) * G.S + t * G'.S⟩

/-! ## Sufficiency -/

lemma relu_comb {g1 g2 a b : ℝ} (hg : 0 ≤ g1 * g2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    relu (g1 * a + g2 * b) = relu g1 * a + relu g2 * b := by
  rcases mul_nonneg_iff.1 hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [relu_of_nonneg h1, relu_of_nonneg h2,
      relu_of_nonneg (add_nonneg (mul_nonneg h1 ha) (mul_nonneg h2 hb))]
  · rw [relu_of_nonpos h1, relu_of_nonpos h2, relu_of_nonpos (by nlinarith)]
    ring

lemma quad {g1 g2 h1 h2 m1 m2 a b : ℝ} (hq : QOK g1 g2 h1 h2) (e1 : relu g1 - relu h1 = m1)
    (e2 : relu g2 - relu h2 = m2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    relu (g1 * a + g2 * b) - relu (h1 * a + h2 * b) = m1 * a + m2 * b := by
  rcases hq with ⟨hg, hh⟩ | ⟨e3, e4⟩
  · rw [relu_comb hg ha hb, relu_comb hh ha hb, ← e1, ← e2]; ring
  · subst e3 e4
    have f1 : m1 = g1 := by rw [← e1]; exact relu_sub_relu_neg g1
    have f2 : m2 = g2 := by rw [← e2]; exact relu_sub_relu_neg g2
    rw [f1, f2, show -g1 * a + -g2 * b = -(g1 * a + g2 * b) by ring, relu_sub_relu_neg]

theorem ok_of_good {G H M : Ax4} (h : Good G H M) : Ok G H M := by
  obtain ⟨aE, aN, aW, aS, qEN, qNW, qWS, qSE⟩ := h
  intro x y
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · have e : ∀ F : Ax4, bf F x y = F.E * x + F.N * y := fun F => by
      unfold bf
      rw [relu_of_nonneg hx, relu_of_nonneg hy, relu_of_nonpos (by linarith : -x ≤ 0),
        relu_of_nonpos (by linarith : -y ≤ 0)]
      ring
    rw [e, e, e]; exact quad qEN aE aN hx hy
  · have e : ∀ F : Ax4, bf F x y = F.S * (-y) + F.E * x := fun F => by
      unfold bf
      rw [relu_of_nonneg hx, relu_of_nonpos hy, relu_of_nonpos (by linarith : -x ≤ 0),
        relu_of_nonneg (by linarith : 0 ≤ -y)]
      ring
    rw [e, e, e]; exact quad qSE aS aE (by linarith) hx
  · have e : ∀ F : Ax4, bf F x y = F.N * y + F.W * (-x) := fun F => by
      unfold bf
      rw [relu_of_nonpos hx, relu_of_nonneg hy, relu_of_nonneg (by linarith : 0 ≤ -x),
        relu_of_nonpos (by linarith : -y ≤ 0)]
      ring
    rw [e, e, e]; exact quad qNW aN aW hy (by linarith)
  · have e : ∀ F : Ax4, bf F x y = F.W * (-x) + F.S * (-y) := fun F => by
      unfold bf
      rw [relu_of_nonpos hx, relu_of_nonpos hy, relu_of_nonneg (by linarith : 0 ≤ -x),
        relu_of_nonneg (by linarith : 0 ≤ -y)]
      ring
    rw [e, e, e]; exact quad qWS aW aS (by linarith) (by linarith)

/-! ## Necessity -/

lemma relu_lerp {h1 h2 t : ℝ} (hh : 0 ≤ h1 * h2) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    relu ((1 - t) * h1 + t * h2) = (1 - t) * relu h1 + t * relu h2 := by
  rw [show (1 - t) * h1 + t * h2 = h1 * (1 - t) + h2 * t by ring,
    relu_comb hh (by linarith) t0]
  ring

lemma cross_point {a b : ℝ} (hab : a * b < 0) :
    ∃ t0 : ℝ, 0 < t0 ∧ t0 < 1 ∧ (1 - t0) * a + t0 * b = 0 ∧
      (∀ t, 0 ≤ t → t < t0 → 0 < a * ((1 - t) * a + t * b)) ∧
      (∀ t, t0 < t → t ≤ 1 → 0 < b * ((1 - t) * a + t * b)) := by
  have ha : a ≠ 0 := by rintro rfl; simp at hab
  have hb : b ≠ 0 := by rintro rfl; simp at hab
  have ha2 : 0 < a ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ha))
  have hb2 : 0 < b ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hb))
  have hD : 0 < a ^ 2 - a * b := by linarith
  refine ⟨a ^ 2 / (a ^ 2 - a * b), div_pos ha2 hD, (div_lt_one hD).2 (by linarith), ?_,
    fun t _ ht => ?_, fun t ht _ => ?_⟩
  · field_simp
    ring
  · have h1 := (lt_div_iff hD).1 ht
    have e : a * ((1 - t) * a + t * b) = a ^ 2 - t * (a ^ 2 - a * b) := by ring
    rw [e]; linarith
  · have h1 := (div_lt_iff hD).1 ht
    have key : 0 < (t * (a ^ 2 - a * b) - a ^ 2) * b ^ 2 := mul_pos (by linarith) hb2
    have e : (t * (a ^ 2 - a * b) - a ^ 2) * b ^ 2 =
        (-(a * b)) * (b * ((1 - t) * a + t * b)) := by ring
    rw [e] at key
    exact (pos_iff_pos_of_mul_pos key).1 (by linarith)

lemma sgn_pos {a b : ℝ} (h : 0 < a * b) (ha : 0 < a) : 0 < b := (pos_iff_pos_of_mul_pos h).1 ha

lemma sgn_neg {a b : ℝ} (h : 0 < a * b) (ha : a < 0) : b < 0 := by
  by_contra hb
  push_neg at hb
  nlinarith

lemma cancel_left {t u : ℝ} (ht : t ≠ 0) (h : t * u = 0) : u = 0 :=
  (mul_eq_zero.1 h).resolve_left ht

/-- **Segment lemma.** -/
lemma seg_nec {g1 g2 h1 h2 m1 m2 : ℝ} (hm : m1 ≠ 0 ∨ m2 ≠ 0)
    (H : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      relu ((1 - t) * g1 + t * g2) - relu ((1 - t) * h1 + t * h2) = (1 - t) * m1 + t * m2) :
    QOK g1 g2 h1 h2 := by
  have e0 := H 0 le_rfl zero_le_one
  have e1 := H 1 zero_le_one le_rfl
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at e0 e1
  by_cases hg : 0 ≤ g1 * g2 <;> by_cases hh : 0 ≤ h1 * h2
  · exact Or.inl ⟨hg, hh⟩
  · exfalso
    push_neg at hh
    obtain ⟨t1, p1, q1, z1, -, -⟩ := cross_point hh
    have e := H t1 p1.le q1.le
    rw [z1, relu_of_nonpos le_rfl, relu_lerp hg p1.le q1.le, ← e0, ← e1] at e
    have e' : (1 - t1) * relu h1 + t1 * relu h2 = 0 := by linarith
    rcases mul_neg_iff.1 hh with ⟨ha, -⟩ | ⟨-, hb⟩
    · rw [relu_of_nonneg ha.le] at e'
      nlinarith [mul_pos (sub_pos.2 q1) ha, mul_nonneg p1.le (relu_nonneg h2)]
    · rw [relu_of_nonneg hb.le] at e'
      nlinarith [mul_pos p1 hb, mul_nonneg (sub_pos.2 q1).le (relu_nonneg h1)]
  · exfalso
    push_neg at hg
    obtain ⟨t0, p0, q0, z0, -, -⟩ := cross_point hg
    have e := H t0 p0.le q0.le
    rw [z0, relu_of_nonpos le_rfl, relu_lerp hh p0.le q0.le, ← e0, ← e1] at e
    have e' : (1 - t0) * relu g1 + t0 * relu g2 = 0 := by linarith
    rcases mul_neg_iff.1 hg with ⟨ha, -⟩ | ⟨-, hb⟩
    · rw [relu_of_nonneg ha.le] at e'
      nlinarith [mul_pos (sub_pos.2 q0) ha, mul_nonneg p0.le (relu_nonneg g2)]
    · rw [relu_of_nonneg hb.le] at e'
      nlinarith [mul_pos p0 hb, mul_nonneg (sub_pos.2 q0).le (relu_nonneg g1)]
  · push_neg at hg hh
    obtain ⟨t0, p0, q0, -, a0, b0⟩ := cross_point hg
    obtain ⟨t1, p1, q1, -, a1, b1⟩ := cross_point hh
    obtain ⟨ta, hta⟩ : ∃ ta : ℝ, ta = min t0 t1 / 2 := ⟨_, rfl⟩
    obtain ⟨tb, htb⟩ : ∃ tb : ℝ, tb = (max t0 t1 + 1) / 2 := ⟨_, rfl⟩
    have mn0 := min_le_left t0 t1
    have mn1 := min_le_right t0 t1
    have mnp := lt_min p0 p1
    have mx0 := le_max_left t0 t1
    have mx1 := le_max_right t0 t1
    have mxq := max_lt q0 q1
    have pa : 0 < ta := by rw [hta]; linarith
    have pb : tb < 1 := by rw [htb]; linarith
    have ga := a0 ta pa.le (by rw [hta]; linarith)
    have ha' := a1 ta pa.le (by rw [hta]; linarith)
    have gb := b0 tb (by rw [htb]; linarith) pb.le
    have hb' := b1 tb (by rw [htb]; linarith) pb.le
    have Ia := H ta pa.le (by linarith)
    have Ib := H tb (by linarith) pb.le
    have tb1 : (1 - tb) ≠ 0 := by linarith
    rcases mul_neg_iff.1 hg with ⟨g1p, g2n⟩ | ⟨g1n, g2p⟩ <;>
      rcases mul_neg_iff.1 hh with ⟨h1p, h2n⟩ | ⟨h1n, h2p⟩
    · exfalso
      rw [relu_of_nonneg g1p.le, relu_of_nonneg h1p.le] at e0
      rw [relu_of_nonpos g2n.le, relu_of_nonpos h2n.le] at e1
      rw [relu_of_nonneg (sgn_pos ga g1p).le, relu_of_nonneg (sgn_pos ha' h1p).le, ← e0,
        ← e1] at Ia
      rw [relu_of_nonpos (sgn_neg gb g2n).le, relu_of_nonpos (sgn_neg hb' h2n).le, ← e0,
        ← e1] at Ib
      have x1 := cancel_left pa.ne' (by linear_combination Ia : ta * (g2 - h2) = 0)
      have x2 := cancel_left tb1 (by linear_combination -Ib : (1 - tb) * (g1 - h1) = 0)
      rcases hm with hm | hm
      · exact hm (by rw [← e0]; linarith)
      · exact hm (by rw [← e1]; ring)
    · right
      rw [relu_of_nonneg g1p.le, relu_of_nonpos h1n.le] at e0
      rw [relu_of_nonpos g2n.le, relu_of_nonneg h2p.le] at e1
      rw [relu_of_nonneg (sgn_pos ga g1p).le, relu_of_nonpos (sgn_neg ha' h1n).le, ← e0,
        ← e1] at Ia
      rw [relu_of_nonpos (sgn_neg gb g2n).le, relu_of_nonneg (sgn_pos hb' h2p).le, ← e0,
        ← e1] at Ib
      have x1 := cancel_left pa.ne' (by linear_combination Ia : ta * (g2 + h2) = 0)
      have x2 := cancel_left tb1 (by linear_combination -Ib : (1 - tb) * (g1 + h1) = 0)
      constructor <;> linarith
    · right
      rw [relu_of_nonpos g1n.le, relu_of_nonneg h1p.le] at e0
      rw [relu_of_nonneg g2p.le, relu_of_nonpos h2n.le] at e1
      rw [relu_of_nonpos (sgn_neg ga g1n).le, relu_of_nonneg (sgn_pos ha' h1p).le, ← e0,
        ← e1] at Ia
      rw [relu_of_nonneg (sgn_pos gb g2p).le, relu_of_nonpos (sgn_neg hb' h2n).le, ← e0,
        ← e1] at Ib
      have x1 := cancel_left pa.ne' (by linear_combination -Ia : ta * (g2 + h2) = 0)
      have x2 := cancel_left tb1 (by linear_combination Ib : (1 - tb) * (g1 + h1) = 0)
      constructor <;> linarith
    · exfalso
      rw [relu_of_nonpos g1n.le, relu_of_nonpos h1n.le] at e0
      rw [relu_of_nonneg g2p.le, relu_of_nonneg h2p.le] at e1
      rw [relu_of_nonpos (sgn_neg ga g1n).le, relu_of_nonpos (sgn_neg ha' h1n).le, ← e0,
        ← e1] at Ia
      rw [relu_of_nonneg (sgn_pos gb g2p).le, relu_of_nonneg (sgn_pos hb' h2p).le, ← e0,
        ← e1] at Ib
      have x1 := cancel_left pa.ne' (by linear_combination -Ia : ta * (g2 - h2) = 0)
      have x2 := cancel_left tb1 (by linear_combination Ib : (1 - tb) * (g1 - h1) = 0)
      rcases hm with hm | hm
      · exact hm (by rw [← e0]; ring)
      · exact hm (by rw [← e1]; linarith)

lemma r0 : relu 0 = 0 := relu_of_nonpos le_rfl
lemma r1 : relu 1 = 1 := relu_of_nonneg zero_le_one
lemma rm1 : relu (-1) = 0 := relu_of_nonpos (by norm_num)

lemma bf_E (F : Ax4) : bf F 1 0 = F.E := by simp only [bf, r1, r0, neg_zero, rm1]; ring
lemma bf_N (F : Ax4) : bf F 0 1 = F.N := by simp only [bf, r1, r0, neg_zero, rm1]; ring
lemma bf_W (F : Ax4) : bf F (-1) 0 = F.W := by
  simp only [bf, r1, r0, neg_zero, rm1, neg_neg]; ring
lemma bf_S (F : Ax4) : bf F 0 (-1) = F.S := by
  simp only [bf, r1, r0, neg_zero, rm1, neg_neg]; ring

section Seg

variable (F : Ax4) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)

lemma bf_EN : bf F (1 - t) t = (1 - t) * F.E + t * F.N := by
  unfold bf
  rw [relu_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t), relu_of_nonneg t0,
    relu_of_nonpos (by linarith : -(1 - t) ≤ 0), relu_of_nonpos (by linarith : -t ≤ 0)]
  ring

lemma bf_NW : bf F (-t) (1 - t) = (1 - t) * F.N + t * F.W := by
  simp only [bf, neg_neg]
  rw [relu_of_nonpos (by linarith : -t ≤ 0), relu_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t),
    relu_of_nonneg t0, relu_of_nonpos (by linarith : -(1 - t) ≤ 0)]
  ring

lemma bf_WS : bf F (-(1 - t)) (-t) = (1 - t) * F.W + t * F.S := by
  simp only [bf, neg_neg]
  rw [relu_of_nonpos (by linarith : -(1 - t) ≤ 0), relu_of_nonpos (by linarith : -t ≤ 0),
    relu_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t), relu_of_nonneg t0]
  ring

lemma bf_SE : bf F t (-(1 - t)) = (1 - t) * F.S + t * F.E := by
  simp only [bf, neg_neg]
  rw [relu_of_nonneg t0, relu_of_nonpos (by linarith : -(1 - t) ≤ 0),
    relu_of_nonpos (by linarith : -t ≤ 0), relu_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)]
  ring

end Seg

theorem good_of_ok {G H M : Ax4} (hN : M.N ≠ 0) (hS : M.S ≠ 0) (h : Ok G H M) :
    Good G H M := by
  have aE := h 1 0
  have aN := h 0 1
  have aW := h (-1) 0
  have aS := h 0 (-1)
  rw [bf_E, bf_E, bf_E] at aE
  rw [bf_N, bf_N, bf_N] at aN
  rw [bf_W, bf_W, bf_W] at aW
  rw [bf_S, bf_S, bf_S] at aS
  refine ⟨aE, aN, aW, aS, ?_, ?_, ?_, ?_⟩
  · exact seg_nec (Or.inr hN) fun t t0 t1 => by
      have := h (1 - t) t
      rwa [bf_EN G t0 t1, bf_EN H t0 t1, bf_EN M t0 t1] at this
  · exact seg_nec (Or.inl hN) fun t t0 t1 => by
      have := h (-t) (1 - t)
      rwa [bf_NW G t0 t1, bf_NW H t0 t1, bf_NW M t0 t1] at this
  · exact seg_nec (Or.inr hS) fun t t0 t1 => by
      have := h (-(1 - t)) (-t)
      rwa [bf_WS G t0 t1, bf_WS H t0 t1, bf_WS M t0 t1] at this
  · exact seg_nec (Or.inl hS) fun t t0 t1 => by
      have := h t (-(1 - t))
      rwa [bf_SE G t0 t1, bf_SE H t0 t1, bf_SE M t0 t1] at this

end MaxCaterpillar.Fiber.WipZ5
