import research.sN.wip_counts.z5.BasePath

/-! # z5 / BasePath2: the planar base path and `base_component` -/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators Classical MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 MaxCaterpillar.Fiber.WipNormal73z2
open MaxCaterpillar.Fiber.Padding

lemma znet_ext {Q Q' : ZNet 4 7 3} (h1 : Q.A = Q'.A) (h2 : Q.W = Q'.W) (h3 : Q.d = Q'.d) :
    Q = Q' := by
  cases Q; cases Q'; cases h1; cases h2; cases h3; rfl

lemma ok_of_points {G H M : Ax4} {r s : Fin 4} (hrs : r ≠ s) {a1 a2 : ℝ} (hs0 : a1 + a2 ≠ 0)
    (h : ∀ x : Point 4, relu (bf G (x r - x s) (a1 * x r + a2 * x s)) -
      relu (bf H (x r - x s) (a1 * x r + a2 * x s)) = bf M (x r - x s) (a1 * x r + a2 * x s)) :
    Ok G H M := by
  intro v w
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (w - a1 * v) / (a1 + a2) := ⟨_, rfl⟩
  have h0 := h ((v + y) • unitVec r + y • unitVec s)
  have er : ((v + y) • unitVec r + y • unitVec s : Point 4) r = v + y := by simp [unitVec, hrs]
  have es : ((v + y) • unitVec r + y • unitVec s : Point 4) s = y := by
    simp [unitVec, hrs.symm]
  rw [er, es] at h0
  have e1 : v + y - y = v := by ring
  have e2 : a1 * (v + y) + a2 * y = w := by rw [hy]; field_simp; ring
  rwa [e1, e2] at h0

section Main

variable {N : ZNet 4 7 3} {n m c : Fin 3} {r s : Fin 4} {ja jb jp jm : Fin 7}
  {a1 a2 κ lp lm : ℝ}

lemma base_split {Q : ZNet 4 7 3} (F : BForm Q c r s ja jb jp jm κ lp lm) (d1 : ja ≠ jb)
    (d2 : ja ≠ jp) (d3 : ja ≠ jm) (d4 : jb ≠ jp) (d5 : jb ≠ jm) (d6 : jp ≠ jm) (hκ : 0 < κ)
    (hlp : 0 < lp) (hlm : lm < 0) (hnc : n ≠ c) (hmc : m ≠ c) (hdn : 0 < Q.d n)
    (hdm : Q.d m < 0) (x : Point 4) :
    Q.d n * relu (preact Q n x) + Q.d m * relu (preact Q m x) =
      relu (bf (axv Q n ja jb jp jm κ lp lm |Q.d n|) (x r - x s) (lin (Q.A ja) x)) -
      relu (bf (axv Q m ja jb jp jm κ lp lm |Q.d m|) (x r - x s) (lin (Q.A ja) x)) := by
  rw [← preact_formula F d1 d2 d3 d4 d5 d6 hκ hlp hlm n hnc,
    ← preact_formula F d1 d2 d3 d4 d5 d6 hκ hlp hlm m hmc, abs_of_pos hdn, abs_of_neg hdm,
    relu_mul_pos hdn, relu_mul_pos (neg_pos.2 hdm)]
  ring

lemma bpN_zero (B : BaseData N n m c r s ja jb jp jm a1 a2 κ lp lm) (G2 H2 : Ax4) :
    bpN N n c r s ja jb jp jm a1 a2 κ lp lm G2 H2 0 = N := by
  refine znet_ext (funext fun j => ?_) (funext fun k => funext fun j => ?_) rfl
  · show (if j = ja then av r s a1 a2 0 else if j = jb then (-κ) • av r s a1 a2 0 else N.A j) =
      N.A j
    have hav : av r s a1 a2 0 = N.A ja := by
      rw [B.hAa]; unfold av; simp
    split_ifs with h1 h2
    · rw [h1, hav]
    · rw [h2, hav, B.F.hAb]
    · rfl
  · show (if k = c then N.W k j else
      (1 - 0) * N.W k j + 0 * tgt N n ja jb jp jm κ lp lm G2 H2 k j) = N.W k j
    split_ifs <;> ring

lemma bpN_one_W (B : BaseData N n m c r s ja jb jp jm a1 a2 κ lp lm) {G2 H2 : Ax4}
    (hG : G2.W = 0) (hH : H2.W = 0) (k : Fin 3) :
    (bpN N n c r s ja jb jp jm a1 a2 κ lp lm G2 H2 1).W k jm = 0 := by
  show (if k = c then N.W k jm else
      (1 - 1) * N.W k jm + 1 * tgt N n ja jb jp jm κ lp lm G2 H2 k jm) = 0
  split_ifs with hk
  · rw [hk]; exact B.hcm
  · rw [tgt_jm B, hG, hH]
    split_ifs <;> simp

lemma bpN_eval (B : BaseData N n m c r s ja jb jp jm a1 a2 κ lp lm) {G2 H2 : Ax4}
    (hex : ∀ x, N.eval x = Maximum 4 x)
    (hpath : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Ok (lerp4 (axv N n ja jb jp jm κ lp lm |N.d n|) G2 t)
        (lerp4 (axv N m ja jb jp jm κ lp lm |N.d m|) H2 t)
        (mvb ((1 - t) * (a1 / (a1 + a2))) (1 / (a1 + a2))))
    (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (x : Point 4) :
    (bpN N n c r s ja jb jp jm a1 a2 κ lp lm G2 H2 t).eval x = Maximum 4 x := by
  have F := bpN_form B G2 H2 t
  rw [← hex x, eval_eq_preact, eval_eq_preact, sum3 _ B.hnm B.hnc B.hmc,
    sum3 _ B.hnm B.hnc B.hmc, B.hbase x, bpN_preact_c B G2 H2 t x]
  show (bpN N n c r s ja jb jp jm a1 a2 κ lp lm G2 H2 t).d n *
      relu (preact (bpN N n c r s ja jb jp jm a1 a2 κ lp lm G2 H2 t) n x) +
    (bpN N n c r s ja jb jp jm a1 a2 κ lp lm G2 H2 t).d m *
      relu (preact (bpN N n c r s ja jb jp jm a1 a2 κ lp lm G2 H2 t) m x) +
    N.d c * relu (preact N c x) = max (x r) (x s) + N.d c * relu (preact N c x)
  rw [base_split F B.d1 B.d2 B.d3 B.d4 B.d5 B.d6 B.hκ B.hlp B.hlm B.hnc B.hmc B.hdn B.hdm x]
  have e1 := bpN_axv B G2 H2 t n B.hnc
  have e2 := bpN_axv B G2 H2 t m B.hmc
  rw [if_pos rfl] at e1
  rw [if_neg B.hnm.symm] at e2
  have hd : (bpN N n c r s ja jb jp jm a1 a2 κ lp lm G2 H2 t).d = N.d := rfl
  rw [hd, e1, e2, bpN_A_ja, hpath t t0 t1, lin_av]
  have hs : (1 - t) * a1 + (a2 + t * a1) ≠ 0 := by have := B.hs0; intro h; linarith
  have hm := max_bf (r := r) (s := s) x ((1 - t) * a1) (a2 + t * a1) hs
  have e3 : (1 - t) * a1 + (a2 + t * a1) = a1 + a2 := by ring
  rw [e3, mul_div_assoc] at hm
  rw [hm]

/-- **The planar base path.** -/
theorem base_component (B : BaseData N n m c r s ja jb jp jm a1 a2 κ lp lm)
    (hc1 : a1 / (a1 + a2) < 1) (hex : ∀ x, N.eval x = Maximum 4 x) :
    (ConnectedComponents.mk (quotientMk (zfib N hex)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk WipPlanar73.ref73) := by
  have hs0 := B.hs0
  have hok : Ok (axv N n ja jb jp jm κ lp lm |N.d n|) (axv N m ja jb jp jm κ lp lm |N.d m|)
      (mvb (a1 / (a1 + a2)) (1 / (a1 + a2))) := by
    refine ok_of_points B.hrs hs0.ne' fun x => ?_
    have h1 := base_split B.F B.d1 B.d2 B.d3 B.d4 B.d5 B.d6 B.hκ B.hlp B.hlm B.hnc B.hmc B.hdn
      B.hdm x
    have hl : lin (N.A ja) x = a1 * x r + a2 * x s := by
      rw [B.hAa, lin_add_left, lin_smul_left, lin_smul_left, lin_unitVec_left, lin_unitVec_left]
    rw [hl, B.hbase x] at h1
    rw [← h1]
    exact max_bf x a1 a2 hs0.ne'
  obtain ⟨G2, H2, hpath, hG, hH⟩ := pp2d (a1 / (a1 + a2)) (1 / (a1 + a2)) (by positivity) hc1 _ _ hok
  have hex' : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x,
      (bpN N n c r s ja jb jp jm a1 a2 κ lp lm G2 H2 t).eval x = Maximum 4 x :=
    fun t t0 t1 x => bpN_eval B hex hpath t t0 t1 x
  have hp := zpath (fun t => bpN N n c r s ja jb jp jm a1 a2 κ lp lm G2 H2 t) ?_ ?_
    continuous_const hex'
  · rw [zfib_congr (bpN_zero B G2 H2).symm hex (hex' 0 le_rfl zero_le_one), hp]
    exact exit_outdead _ _ jm (bpN_one_W B hG hH)
  · refine continuous_pi fun j => ?_
    show Continuous fun t : ℝ =>
      (if j = ja then av r s a1 a2 t else if j = jb then (-κ) • av r s a1 a2 t else N.A j)
    have hav : Continuous fun t : ℝ => av r s a1 a2 t := by
      unfold av
      exact (((continuous_const.sub continuous_id).mul continuous_const).smul continuous_const).add
        ((continuous_const.add (continuous_id.mul continuous_const)).smul continuous_const)
    split_ifs
    · exact hav
    · exact hav.const_smul _
    · exact continuous_const
  · refine continuous_pi fun k => continuous_pi fun j => ?_
    show Continuous fun t : ℝ => (if k = c then N.W k j else
      (1 - t) * N.W k j + t * tgt N n ja jb jp jm κ lp lm G2 H2 k j)
    split_ifs
    · exact continuous_const
    · exact ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)

end Main

end MaxCaterpillar.Fiber.WipZ5
