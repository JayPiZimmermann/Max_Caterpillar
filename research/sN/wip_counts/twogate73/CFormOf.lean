import research.sN.wip_counts.twogate73.TRoles
import research.sN.wip_counts.normal73z2.Vanish
import research.sN.wip_counts.relay73.Frame
import research.sN.wip_counts.normal73z2.Assembly

/-! # twogate73 / CFormOf: comparator form from `TRoles` and `CorrZero73`

Step `b2h_cform_of_troles` of lane B.

* `cw_eq_Omega`: the class weight `cw` of `normal73z2` is lane A's `Omega` (`Finset.sum_filter`).
* `corr_zero_of_corrZero73`: `CorrZero73 net c` makes the correction term of `c` vanish
  (`corr_eq_classes`).
* `troles_preact`: under `TRoles` and `CorrZero73`, the full preactivation of `c` is the
  comparator, `d_c Σ_j W_cj σ(A_j·x) = max(x_p,x_q) - max(x_r,x_s)` (`preact_eq_Gp_corr`).
* `frame_pos`: a frame row `κ (e_a - e_b)`, `κ ≠ 0`, is `|κ| (e_a - e_b)` or `|κ| (e_b - e_a)`.
* `cform_perm`: frame rows `ca (e_{σ0} - e_{σ1})`, `cb (e_{σ2} - e_{σ3})` with `ca, cb > 0`, zero
  biases and the preactivation identity give `CForm (permuteInputs net σ)` with `μ = 1/d_c`.
* `cform_of_troles` (step theorem): frame rows from `WipRelay73.frame_core` for `(p,q)` with `d_c`
  and for `(r,s)` with `-d_c`; a negative coefficient swaps `p ↔ q` (or `r ↔ s`), which leaves
  `max(x_p,x_q) - max(x_r,x_s)` unchanged (`max_comm`); then one input permutation
  `σ = ![p', q', r', s']` (`inj4`) and `quotientMk_eq_of_step (SymmetryStep.input _ _)`.

Tests (`CFormOfTest.lean`): `tg_cform_rederived` (`CForm tg` re-derived through `troles_preact`
from `tg_troles` and `tg_corrZero`, with `σ = 1`), `tg_cform_of_troles` (the step theorem on
`tgFiber`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber

/-- The class weight `cw` (normal73z2) is lane A's `Omega`. -/
lemma cw_eq_Omega {h₁ : ℕ} (nt : ZNet 4 h₁ 3) (k : Fin 3) (u : Point 4) :
    WipNormal73z2.cw nt k u = WipRelay73.Omega nt k u := by
  unfold WipNormal73z2.cw WipRelay73.Omega
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- `CorrZero73` kills the correction term of `c`. -/
lemma corr_zero_of_corrZero73 (net : ExactFiber 4 7 3) {c : Fin 3}
    (hcz : WipRelay73.CorrZero73 net c) (x : Point 4) :
    WipNormal73z2.corr net.val.toZ c x = 0 :=
  WipNormal73z2.corr_eq_classes net.val.toZ c
    (fun j hj => by rw [cw_eq_Omega]; exact hcz j hj) x

/-- **The preactivation of `c` is the comparator.** -/
theorem troles_preact {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) (hcz : WipRelay73.CorrZero73 net c) (x : Point 4) :
    net.val.w₃ c * (∑ j, net.val.W₂ c j * relu (∑ i, net.val.W₁ j i * x i)) =
      max (x p) (x q) - max (x r) (x s) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcomp, -⟩ := hR
  have e := WipNormal73z2.preact_eq_Gp_corr net.val.toZ c x
  rw [corr_zero_of_corrZero73 net hcz x, add_zero] at e
  have e' : (∑ j, net.val.W₂ c j * relu (∑ i, net.val.W₁ j i * x i)) =
      WipNormal73z2.R1S73.preact net.val.toZ c x := rfl
  rw [e', e, hcomp x]

/-- A frame row `κ (e_a - e_b)` with `κ ≠ 0` has a positive coefficient after possibly swapping
`a` and `b`. -/
lemma frame_pos {net : ExactFiber 4 7 3} {j : Fin 7} {a b : Fin 4} {κ : ℝ} (hκ : κ ≠ 0)
    (hA : net.val.toZ.A j = κ • (unitVec a - unitVec b)) :
    (0 < κ ∧ ∀ i, net.val.W₁ j i = κ * (if i = a then 1 else 0) - κ * (if i = b then 1 else 0)) ∨
    (0 < -κ ∧
      ∀ i, net.val.W₁ j i = -κ * (if i = b then 1 else 0) - -κ * (if i = a then 1 else 0)) := by
  have hi : ∀ i, net.val.W₁ j i = κ * ((if i = a then 1 else 0) - (if i = b then 1 else 0)) :=
    fun i => (congrFun hA i).trans (WipRelay73.pairVec_apply κ a b i)
  rcases lt_or_gt_of_ne hκ with h | h
  · right
    exact ⟨by linarith, fun i => by rw [hi i]; ring⟩
  · left
    exact ⟨h, fun i => by rw [hi i]; ring⟩

/-- **Comparator form after one input permutation.** -/
theorem cform_perm (net : Network 4 7 3) (hzb : net.HasZeroBiases) (σ : Equiv.Perm (Fin 4))
    {c : Fin 3} {j0 k0 : Fin 7} {ca cb : ℝ} (hca : 0 < ca) (hcb : 0 < cb)
    (hA0 : ∀ i, net.W₁ j0 i = ca * (if i = σ 0 then 1 else 0) - ca * (if i = σ 1 then 1 else 0))
    (hB0 : ∀ i, net.W₁ k0 i = cb * (if i = σ 2 then 1 else 0) - cb * (if i = σ 3 then 1 else 0))
    (hdc : 0 < net.w₃ c)
    (hpre : ∀ x : Point 4, net.w₃ c * (∑ j, net.W₂ c j * relu (∑ i, net.W₁ j i * x i)) =
      max (x (σ 0)) (x (σ 1)) - max (x (σ 2)) (x (σ 3))) :
    CForm (permuteInputs net σ) := by
  obtain ⟨hb1, hb2, hb3⟩ := hzb
  have hdc' : net.w₃ c ≠ 0 := hdc.ne'
  refine ⟨⟨hb1, hb2, hb3⟩, c, j0, k0, ca, cb, 1 / net.w₃ c, hca, hcb, by positivity, ?_, ?_,
    ?_, ?_⟩
  · funext i
    show net.W₁ j0 (σ i) = _
    rw [hA0]
    simp only [Equiv.apply_eq_iff_eq]
    fin_cases i <;> simp (config := {decide := true})
  · funext i
    show net.W₁ k0 (σ i) = _
    rw [hB0]
    simp only [Equiv.apply_eq_iff_eq]
    fin_cases i <;> simp (config := {decide := true})
  · show net.w₃ c * (1 / net.w₃ c) = 1
    field_simp
  · intro x
    set y : Point 4 := fun i => x (σ.symm i) with hy
    have hrow : ∀ j, (∑ i, net.W₁ j (σ i) * x i) = ∑ i, net.W₁ j i * y i := by
      intro j
      rw [← Equiv.sum_comp σ (fun i => net.W₁ j i * y i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hy, Equiv.symm_apply_apply]
    have hs : (∑ j, (permuteInputs net σ).W₂ c j *
        relu (∑ i, (permuteInputs net σ).W₁ j i * x i)) =
        ∑ j, net.W₂ c j * relu (∑ i, net.W₁ j i * y i) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hrow j]
      rfl
    have e := hpre y
    have y0 : y (σ 0) = x 0 := by simp only [hy, Equiv.symm_apply_apply]
    have y1 : y (σ 1) = x 1 := by simp only [hy, Equiv.symm_apply_apply]
    have y2 : y (σ 2) = x 2 := by simp only [hy, Equiv.symm_apply_apply]
    have y3 : y (σ 3) = x 3 := by simp only [hy, Equiv.symm_apply_apply]
    rw [y0, y1, y2, y3] at e
    rw [hs, ← e]
    field_simp
    ring

/-- **Step `b2h`: comparator form from `TRoles` and `CorrZero73`.** -/
theorem cform_of_troles (net : ExactFiber 4 7 3) (hzb : net.val.HasZeroBiases) {n m c : Fin 3} {p q r s : Fin 4} (hR : TRoles net n m c p q r s) (hcz : WipRelay73.CorrZero73 net c) : ∃ net' : ExactFiber 4 7 3, CForm net'.val ∧ (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) = ConnectedComponents.mk (quotientMk net') := by
  have hpre := troles_preact hR hcz
  obtain ⟨-, -, -, -, -, -, -, -, -, hdc, hpq, hpr, hps, hqr, hqs, hrs, hcomp, -⟩ := hR
  obtain ⟨j0, -, -, κ, hκ, hA⟩ :=
    WipRelay73.frame_core net.val.toZ c (net.val.w₃ c) hpq hpr hps hqr hqs hrs hcomp
  obtain ⟨k0, -, -, κ', hκ', hB⟩ :=
    WipRelay73.frame_core net.val.toZ c (-net.val.w₃ c) hrs hpr.symm hqr.symm hps.symm
      hqs.symm hpq (fun x => by rw [neg_mul, hcomp x]; ring)
  have key : ∀ p' q' r' s' : Fin 4, p' ≠ q' → p' ≠ r' → p' ≠ s' → q' ≠ r' → q' ≠ s' →
      r' ≠ s' → ∀ ca cb : ℝ, 0 < ca → 0 < cb →
      (∀ i, net.val.W₁ j0 i = ca * (if i = p' then 1 else 0) - ca * (if i = q' then 1 else 0)) →
      (∀ i, net.val.W₁ k0 i = cb * (if i = r' then 1 else 0) - cb * (if i = s' then 1 else 0)) →
      (∀ x : Point 4, max (x p) (x q) - max (x r) (x s) =
        max (x p') (x q') - max (x r') (x s')) →
      ∃ net' : ExactFiber 4 7 3, CForm net'.val ∧
        (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
          ConnectedComponents.mk (quotientMk net') := by
    intro p' q' r' s' h1 h2 h3 h4 h5 h6 ca cb hca hcb hA0 hB0 hmx
    set σ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![p', q', r', s']
      (Finite.injective_iff_bijective.1 (WipNormal73z2.inj4 p' q' r' s' h1 h2 h3 h4 h5 h6))
    refine ⟨permuteInputsFiber σ net,
      cform_perm net.val hzb σ hca hcb hA0 hB0 hdc (fun x => (hpre x).trans (hmx x)), ?_⟩
    rw [quotientMk_eq_of_step (SymmetryStep.input net σ)]
  rcases frame_pos hκ hA with ⟨ha, hA'⟩ | ⟨ha, hA'⟩ <;>
    rcases frame_pos hκ' hB with ⟨hb, hB'⟩ | ⟨hb, hB'⟩
  · exact key p q r s hpq hpr hps hqr hqs hrs _ _ ha hb hA' hB' (fun x => rfl)
  · exact key p q s r hpq hps hpr hqs hqr hrs.symm _ _ ha hb hA' hB'
      (fun x => by rw [max_comm (x s)])
  · exact key q p r s hpq.symm hqr hqs hpr hps hrs _ _ ha hb hA' hB'
      (fun x => by rw [max_comm (x q)])
  · exact key q p s r hpq.symm hqs hqr hps hpr hrs.symm _ _ ha hb hA' hB'
      (fun x => by rw [max_comm (x q), max_comm (x s)])

end MaxCaterpillar.Fiber.WipTwoGate73

#print axioms MaxCaterpillar.Fiber.WipTwoGate73.cw_eq_Omega
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.troles_preact
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.cform_perm
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.cform_of_troles
