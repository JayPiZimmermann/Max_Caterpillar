import research.sN.wip_counts.z5.Cases

/-! # z5 / CaseB: rotation of the comparison neuron followed by the planar base path

`caseB_core` : if the comparison neuron can be rotated off the row `jm`
(`RotData` with direction `e_r - e_s`) and the base has the planar four-row form on
`a, b, jp, jm` with `a₁/(a₁+a₂) < 1`, the network lies in the component of `ref73`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators Classical MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 MaxCaterpillar.Fiber.WipNormal73z2
open MaxCaterpillar.Fiber.Padding

lemma uniq_ray {Q : ZNet 4 7 3} (hnp : ∀ j j' : Fin 7, j ≠ j' → ∀ t : ℝ, 0 ≤ t → Q.A j' ≠ t • Q.A j)
    {j j' : Fin 7} {v : Point 4} {κ κ' : ℝ} (hj : Q.A j = κ • v) (hj' : Q.A j' = κ' • v)
    (h : 0 < κ * κ') : j = j' := by
  by_contra hne
  have hκ : κ ≠ 0 := by rintro rfl; simp at h
  have hpos : 0 < κ' / κ := by
    rcases lt_or_gt_of_ne hκ with h1 | h1
    · exact div_pos_of_neg_of_neg (sgn_neg h h1) h1
    · exact div_pos (sgn_pos h h1) h1
  apply hnp j j' hne (κ' / κ) hpos.le
  rw [hj', hj, smul_smul, div_mul_cancel _ hκ]

/-- **Case B.** -/
theorem caseB_core {N : ZNet 4 7 3} {n m c : Fin 3} {r s : Fin 4} {ν : Point 4}
    {Z : Finset (Fin 7)} {κf : Fin 7 → ℝ} {a b jp jm : Fin 7} {a1 a2 κ lp lm K : ℝ}
    (hex : ∀ x, N.eval x = Maximum 4 x)
    (R : RotData N c (unitVec r - unitVec s) ν Z κf jp jm lp lm K)
    (F : BForm N c r s a b jp jm κ lp lm) (hAa : N.A a = a1 • unitVec r + a2 • unitVec s)
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hrs : r ≠ s)
    (d1 : a ≠ b) (d2 : a ≠ jp) (d3 : a ≠ jm) (d4 : b ≠ jp) (d5 : b ≠ jm)
    (haZ : a ∉ Z) (hbZ : b ∉ Z) (hs0 : 0 < a1 + a2) (hκ : 0 < κ)
    (hca : N.W c a = 0) (hcb : N.W c b = 0) (hdn : 0 < N.d n) (hdm : N.d m < 0)
    (hbase : ∀ x, N.d n * relu (preact N n x) + N.d m * relu (preact N m x) = max (x r) (x s))
    (hc1 : a1 / (a1 + a2) < 1) :
    (ConnectedComponents.mk (quotientMk (zfib N hex)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk WipPlanar73.ref73) := by
  rw [rot_component R hex]
  set N1 := rotN N c (unitVec r - unitVec s) Z κf jp jm lp lm K 1 with hN1
  have B : BaseData N1 n m c r s a b jp jm a1 a2 κ lp lm :=
    { hnm := hnm
      hnc := hnc
      hmc := hmc
      hrs := hrs
      d1 := d1
      d2 := d2
      d3 := d3
      d4 := d4
      d5 := d5
      d6 := R.hpm
      hs0 := hs0
      hκ := hκ
      hlp := R.hlp
      hlm := R.hlm
      hAa := by rw [hN1, rot_A 1 a haZ]; exact hAa
      F := { hAb := by rw [hN1, rot_A 1 a haZ, rot_A 1 b hbZ]; exact F.hAb
             hAp := by rw [hN1, rot_A 1 jp R.hpZ]; exact F.hAp
             hAm := by rw [hN1, rot_A 1 jm R.hmZ]; exact F.hAm
             hb0 := fun k hk j h1 h2 h3 h4 => by
               rw [hN1, rot_W_other 1 k hk j]; exact F.hb0 k hk j h1 h2 h3 h4 }
      hca := by rw [hN1, rot_W_c 1 a d2 d3]; exact hca
      hcb := by rw [hN1, rot_W_c 1 b d4 d5]; exact hcb
      hcm := rot_one_W
      hdn := hdn
      hdm := hdm
      hbase := fun x => by
        rw [hN1, rot_preact_other R 1 n hnc x, rot_preact_other R 1 m hmc x]
        exact hbase x }
  exact base_component B hc1 _

end MaxCaterpillar.Fiber.WipZ5
