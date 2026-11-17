import research.sN.wip_counts.z5.Base2Db
import research.sN.wip_counts.z5.Rot
import research.sN.wip_counts.planar73.Main
import research.sN.wip_counts.planar73.c73.Main

/-! # z5 / BasePath: rotating the planar base row

`base_component` : let the two base neurons read only the rows `ja = a₁e_r + a₂e_s`
(`a₁ + a₂ > 0`), `jb = -κ·ja`, `jp = lp(e_r - e_s)`, `jm = lm(e_r - e_s)` (`κ, lp > 0 > lm`),
let the comparison neuron read none of `ja, jb, jm`, and let `a₁/(a₁+a₂) < 1`. Then the network
lies in the component of `ref73`: the planar rotation `pp2d` turns `ja` into a multiple of `e_s`
and empties the outgoing weights of `jm`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators Classical MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 MaxCaterpillar.Fiber.WipNormal73z2
open MaxCaterpillar.Fiber.Padding

/-- **Exit through a neuron without outgoing weights.** -/
theorem exit_outdead (Q : ZNet 4 7 3) (hex : ∀ x, Q.eval x = Maximum 4 x) (j : Fin 7)
    (hj : ∀ k, Q.W k j = 0) :
    (ConnectedComponents.mk (quotientMk (zfib Q hex)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk WipPlanar73.ref73) := by
  have hrem : HasRemovableNeuron (zfib Q hex).val := Or.inl ⟨j, Or.inl hj⟩
  have href : WipPlanar73.ref73 = WipPlanar73.C73.padFiber 1 WipPlanar73.C73.sgn63 := rfl
  rw [href]
  exact WipPlanar73.C73.max4_7_3_removable_component _ hrem

lemma four_sum {ja jb jp jm : Fin 7} (d1 : ja ≠ jb) (d2 : ja ≠ jp) (d3 : ja ≠ jm)
    (d4 : jb ≠ jp) (d5 : jb ≠ jm) (d6 : jp ≠ jm) (f : Fin 7 → ℝ)
    (hf : ∀ j, j ≠ ja → j ≠ jb → j ≠ jp → j ≠ jm → f j = 0) :
    ∑ j, f j = f ja + f jb + f jp + f jm := by
  have e : ∀ j, f j = (if j = ja then f ja else 0) + (if j = jb then f jb else 0) +
      (if j = jp then f jp else 0) + (if j = jm then f jm else 0) := by
    intro j
    by_cases e1 : j = ja
    · subst e1; simp [d1, d2, d3]
    by_cases e2 : j = jb
    · subst e2; simp [e1, d4, d5]
    by_cases e3 : j = jp
    · subst e3; simp [e1, e2, d6]
    by_cases e4 : j = jm
    · subst e4; simp [e1, e2, e3]
    simp [e1, e2, e3, e4, hf j e1 e2 e3 e4]
  rw [Finset.sum_congr rfl fun j _ => e j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma bf_mv (c μ v w : ℝ) : bf (mvb c μ) v w = relu v - c * v + μ * w := by
  have r1 := relu_sub_relu_neg v
  have r2 := relu_sub_relu_neg w
  simp only [bf, mvb]
  linear_combination (-c) * r1 + μ * r2

lemma max_bf {r s : Fin 4} (x : Point 4) (a1 a2 : ℝ) (hs0 : a1 + a2 ≠ 0) :
    max (x r) (x s) = bf (mvb (a1 / (a1 + a2)) (1 / (a1 + a2))) (x r - x s)
      (a1 * x r + a2 * x s) := by
  rw [bf_mv, max_eq_relu_add']
  field_simp
  ring

/-- The planar four-row form of the base. -/
structure BForm (Q : ZNet 4 7 3) (c : Fin 3) (r s : Fin 4) (ja jb jp jm : Fin 7)
    (κ lp lm : ℝ) : Prop where
  hAb : Q.A jb = (-κ) • Q.A ja
  hAp : Q.A jp = lp • (unitVec r - unitVec s)
  hAm : Q.A jm = lm • (unitVec r - unitVec s)
  hb0 : ∀ k, k ≠ c → ∀ j, j ≠ ja → j ≠ jb → j ≠ jp → j ≠ jm → Q.W k j = 0

/-- The axis values of a base neuron, scaled by `λ`. -/
def axv (Q : ZNet 4 7 3) (k : Fin 3) (ja jb jp jm : Fin 7) (κ lp lm l : ℝ) : Ax4 :=
  ⟨l * Q.W k jp * lp, l * Q.W k ja, l * Q.W k jm * -lm, l * Q.W k jb * κ⟩

section Form

variable {Q : ZNet 4 7 3} {c : Fin 3} {r s : Fin 4} {ja jb jp jm : Fin 7} {κ lp lm : ℝ}

lemma preact_formula (F : BForm Q c r s ja jb jp jm κ lp lm) (d1 : ja ≠ jb) (d2 : ja ≠ jp)
    (d3 : ja ≠ jm) (d4 : jb ≠ jp) (d5 : jb ≠ jm) (d6 : jp ≠ jm) (hκ : 0 < κ) (hlp : 0 < lp)
    (hlm : lm < 0) (k : Fin 3) (hk : k ≠ c) (l : ℝ) (x : Point 4) :
    l * preact Q k x = bf (axv Q k ja jb jp jm κ lp lm l) (x r - x s) (lin (Q.A ja) x) := by
  unfold preact
  rw [four_sum d1 d2 d3 d4 d5 d6 _ fun j h1 h2 h3 h4 => by rw [F.hb0 k hk j h1 h2 h3 h4, zero_mul],
    F.hAb, F.hAp, F.hAm, lin_smul_left, lin_smul_left, lin_smul_left, lin_sub_left',
    lin_unitVec_left, lin_unitVec_left]
  have e1 : relu (-κ * lin (Q.A ja) x) = κ * relu (-lin (Q.A ja) x) := by
    rw [show -κ * lin (Q.A ja) x = κ * -lin (Q.A ja) x by ring, relu_mul_pos hκ]
  have e2 : relu (lp * (x r - x s)) = lp * relu (x r - x s) := relu_mul_pos hlp _
  have e3 : relu (lm * (x r - x s)) = -lm * relu (-(x r - x s)) := by
    rw [show lm * (x r - x s) = -lm * -(x r - x s) by ring, relu_mul_pos (by linarith)]
  rw [e1, e2, e3]
  simp only [bf, axv]
  ring

end Form

/-! ## The path -/

/-- The rotating row. -/
noncomputable def av (r s : Fin 4) (a1 a2 t : ℝ) : Point 4 :=
  ((1 - t) * a1) • unitVec r + (a2 + t * a1) • unitVec s

/-- The target weights of the base neurons. -/
noncomputable def tgt (N : ZNet 4 7 3) (n : Fin 3) (ja jb jp jm : Fin 7) (κ lp lm : ℝ)
    (G2 H2 : Ax4) (k : Fin 3) (j : Fin 7) : ℝ :=
  if j = jp then (if k = n then G2.E else H2.E) / (|N.d k| * lp) else
  if j = ja then (if k = n then G2.N else H2.N) / |N.d k| else
  if j = jm then (if k = n then G2.W else H2.W) / (|N.d k| * -lm) else
  if j = jb then (if k = n then G2.S else H2.S) / (|N.d k| * κ) else 0

/-- The path network. -/
noncomputable def bpN (N : ZNet 4 7 3) (n c : Fin 3) (r s : Fin 4) (ja jb jp jm : Fin 7)
    (a1 a2 κ lp lm : ℝ) (G2 H2 : Ax4) (t : ℝ) : ZNet 4 7 3 :=
  ⟨fun j => if j = ja then av r s a1 a2 t else if j = jb then (-κ) • av r s a1 a2 t else N.A j,
   fun k j => if k = c then N.W k j else
     (1 - t) * N.W k j + t * tgt N n ja jb jp jm κ lp lm G2 H2 k j,
   N.d⟩

/-- The data of the planar base. -/
structure BaseData (N : ZNet 4 7 3) (n m c : Fin 3) (r s : Fin 4) (ja jb jp jm : Fin 7)
    (a1 a2 κ lp lm : ℝ) : Prop where
  hnm : n ≠ m
  hnc : n ≠ c
  hmc : m ≠ c
  hrs : r ≠ s
  d1 : ja ≠ jb
  d2 : ja ≠ jp
  d3 : ja ≠ jm
  d4 : jb ≠ jp
  d5 : jb ≠ jm
  d6 : jp ≠ jm
  hs0 : 0 < a1 + a2
  hκ : 0 < κ
  hlp : 0 < lp
  hlm : lm < 0
  hAa : N.A ja = a1 • unitVec r + a2 • unitVec s
  F : BForm N c r s ja jb jp jm κ lp lm
  hca : N.W c ja = 0
  hcb : N.W c jb = 0
  hcm : N.W c jm = 0
  hdn : 0 < N.d n
  hdm : N.d m < 0
  hbase : ∀ x, N.d n * relu (preact N n x) + N.d m * relu (preact N m x) = max (x r) (x s)

section Path

variable {N : ZNet 4 7 3} {n m c : Fin 3} {r s : Fin 4} {ja jb jp jm : Fin 7}
  {a1 a2 κ lp lm : ℝ} (B : BaseData N n m c r s ja jb jp jm a1 a2 κ lp lm) (G2 H2 : Ax4)

lemma lin_av (t : ℝ) (x : Point 4) :
    lin (av r s a1 a2 t) x = (1 - t) * a1 * x r + (a2 + t * a1) * x s := by
  unfold av
  rw [lin_add_left, lin_smul_left, lin_smul_left, lin_unitVec_left, lin_unitVec_left]

lemma bpN_form (t : ℝ) :
    BForm (bpN N n c r s ja jb jp jm a1 a2 κ lp lm G2 H2 t) c r s ja jb jp jm κ lp lm where
  hAb := by
    show (if jb = ja then _ else if jb = jb then (-κ) • av r s a1 a2 t else N.A jb) =
      (-κ) • (if ja = ja then av r s a1 a2 t else _)
    rw [if_neg B.d1.symm, if_pos rfl, if_pos rfl]
  hAp := by
    show (if jp = ja then _ else if jp = jb then _ else N.A jp) = _
    rw [if_neg B.d2.symm, if_neg B.d4.symm]
    exact B.F.hAp
  hAm := by
    show (if jm = ja then _ else if jm = jb then _ else N.A jm) = _
    rw [if_neg B.d3.symm, if_neg B.d5.symm]
    exact B.F.hAm
  hb0 := by
    intro k hk j h1 h2 h3 h4
    show (if k = c then N.W k j else
      (1 - t) * N.W k j + t * tgt N n ja jb jp jm κ lp lm G2 H2 k j) = 0
    rw [if_neg hk, B.F.hb0 k hk j h1 h2 h3 h4]
    unfold tgt
    rw [if_neg h3, if_neg h1, if_neg h4, if_neg h2]
    ring

lemma bpN_A_ja (t : ℝ) : (bpN N n c r s ja jb jp jm a1 a2 κ lp lm G2 H2 t).A ja =
    av r s a1 a2 t := by
  show (if ja = ja then av r s a1 a2 t else _) = _
  rw [if_pos rfl]

lemma bpN_W_c (t : ℝ) (j : Fin 7) :
    (bpN N n c r s ja jb jp jm a1 a2 κ lp lm G2 H2 t).W c j = N.W c j := by
  show (if c = c then N.W c j else _) = _
  rw [if_pos rfl]

lemma bpN_preact_c (t : ℝ) (x : Point 4) :
    preact (bpN N n c r s ja jb jp jm a1 a2 κ lp lm G2 H2 t) c x = preact N c x := by
  unfold preact
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bpN_W_c]
  by_cases h1 : j = ja
  · subst h1; rw [B.hca, zero_mul, zero_mul]
  by_cases h2 : j = jb
  · subst h2; rw [B.hcb, zero_mul, zero_mul]
  show N.W c j * relu (lin (if j = ja then _ else if j = jb then _ else N.A j) x) = _
  rw [if_neg h1, if_neg h2]

lemma tgt_jp (k : Fin 3) : tgt N n ja jb jp jm κ lp lm G2 H2 k jp =
    (if k = n then G2.E else H2.E) / (|N.d k| * lp) := by
  unfold tgt; rw [if_pos rfl]

lemma tgt_ja (k : Fin 3) : tgt N n ja jb jp jm κ lp lm G2 H2 k ja =
    (if k = n then G2.N else H2.N) / |N.d k| := by
  unfold tgt; rw [if_neg B.d2, if_pos rfl]

lemma tgt_jm (k : Fin 3) : tgt N n ja jb jp jm κ lp lm G2 H2 k jm =
    (if k = n then G2.W else H2.W) / (|N.d k| * -lm) := by
  unfold tgt; rw [if_neg B.d6.symm, if_neg B.d3.symm, if_pos rfl]

lemma tgt_jb (k : Fin 3) : tgt N n ja jb jp jm κ lp lm G2 H2 k jb =
    (if k = n then G2.S else H2.S) / (|N.d k| * κ) := by
  unfold tgt; rw [if_neg B.d4, if_neg B.d1.symm, if_neg B.d5, if_pos rfl]

lemma bpN_axv (t : ℝ) (k : Fin 3) (hk : k ≠ c) :
    axv (bpN N n c r s ja jb jp jm a1 a2 κ lp lm G2 H2 t) k ja jb jp jm κ lp lm |N.d k| =
      lerp4 (axv N k ja jb jp jm κ lp lm |N.d k|) (if k = n then G2 else H2) t := by
  have hd : |N.d k| ≠ 0 := by
    refine (abs_pos.2 ?_).ne'
    rcases eq_or_ne k n with e | e
    · rw [e]; exact B.hdn.ne'
    · have : k = m := by
        rcases WipNormal73z2.C73.fin3_cases n m c k B.hnm B.hnc B.hmc with e' | e' | e'
        · exact absurd e' e
        · exact e'
        · exact absurd e' hk
      rw [this]; exact B.hdm.ne
  have hlp := B.hlp.ne'
  have hlm : -lm ≠ 0 := by have := B.hlm; linarith
  have hlm' : lm ≠ 0 := B.hlm.ne
  have hκ := B.hκ.ne'
  have eW : ∀ j, (bpN N n c r s ja jb jp jm a1 a2 κ lp lm G2 H2 t).W k j =
      (1 - t) * N.W k j + t * tgt N n ja jb jp jm κ lp lm G2 H2 k j := fun j => by
    show (if k = c then N.W k j else _) = _
    rw [if_neg hk]
  unfold axv lerp4
  rw [eW jp, eW ja, eW jm, eW jb, tgt_jp, tgt_ja B, tgt_jm B, tgt_jb B]
  by_cases hkn : k = n
  · subst hkn
    simp only [if_true]
    exact ax4_eq (by field_simp; ring) (by field_simp; ring) (by field_simp; ring)
      (by field_simp; ring)
  · simp only [hkn, if_false]
    exact ax4_eq (by field_simp; ring) (by field_simp; ring) (by field_simp; ring)
      (by field_simp; ring)

end Path

end MaxCaterpillar.Fiber.WipZ5
