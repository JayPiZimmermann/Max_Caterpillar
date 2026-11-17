import research.sN.wip_counts.relay73.Frame
import research.sN.wip_counts.normal73z2.Assembly

/-! # relay73 / Static: comparator form from `corr_c ≡ 0` (step `a7a_cformstatic`)

Fix a zero-bias exact `(7,3)` network with a role tuple `Roles73 net n m c p q r s` and assume
`CorrZero73 net c` (`Ω_c` vanishes on the class of every nonzero-sum row).

* `tauf_eq` : `tauf_j(x) = [s_j ≠ 0] |s_j| σ(fhat_j·x)` (`tauf_shift` at `t = 0`).
* `corr_zero73` : `corr_c ≡ 0`. Grouping the rows by their class `fhat_j`
  (`Finset.sum_fiberwise_of_maps_to`) gives `corr_c(x) = Σ_u Ω_c(u) σ(u·x)` over the classes
  `u` that occur; a class of a nonzero-sum row has `Ω_c(u) = 0` by `CorrZero73`, and the class of
  a zero-sum row is `0` (division by zero), where `σ(0·x) = 0`.
* `preact_static` : hence `preact_c = Gp_c` and `d_c preact_c = max(x_p,x_q) - max(x_r,x_s)`.
* `cform_core` : if moreover the first rows `j0`, `k0` are `ca (e_p - e_q)` and `cb (e_r - e_s)`
  with `ca, cb > 0`, the input permutation `σ = ![p, q, r, s]` (one `SymmetryStep.input`) gives a
  network in `CForm` with `μ = 1 / d_c`; zero biases are kept because `permuteInputs` does not
  touch biases.
* `cform_of_corr` (step theorem): `frame73` gives the frame rows `κ (e_p - e_q)` and
  `κ' (e_r - e_s)` of `c`; when `κ < 0` (resp. `κ' < 0`) the pair is swapped
  (`κ (e_p - e_q) = (-κ) (e_q - e_p)`), using `max(x_p,x_q) = max(x_q,x_p)`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipRelay73

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2 MaxCaterpillar.Fiber.WipNormal73z2.R1S73

/-- The relu of the negative-sum form of row `j` in class form. -/
lemma tauf_eq (nt : ZNet 4 7 3) (j : Fin 7) (x : Point 4) :
    tauf nt j x = (if nt.s j ≠ 0 then |nt.s j| else 0) * relu (lin (fhat nt j) x) := by
  by_cases hs : nt.s j = 0
  · rw [tauf_zero nt j hs, if_neg (not_not.2 hs), zero_mul]
  · have h := tauf_shift nt j hs x 0
    have e : x + diag 0 = x := by
      funext i
      simp [diag]
    rw [e, sub_zero] at h
    rw [h, if_pos hs]

/-- **`corr_c ≡ 0`** when `Ω_c` vanishes on every class of a nonzero-sum row. -/
theorem corr_zero73 (net : ExactFiber 4 7 3) {c : Fin 3} (hcz : CorrZero73 net c)
    (x : Point 4) : corr net.val.toZ c x = 0 := by
  classical
  set nt := net.val.toZ
  set a : Fin 7 → ℝ := fun j => nt.W c j * (if nt.s j ≠ 0 then |nt.s j| else 0) with ha
  have h1 : corr nt c x = ∑ j, a j * relu (lin (fhat nt j) x) := by
    unfold corr
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tauf_eq, ha]
    ring
  have hΩ : ∀ u, Omega nt c u = ∑ j in Finset.univ.filter (fun j => fhat nt j = u), a j := by
    intro u
    rw [Finset.sum_filter]
    unfold Omega
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hu : fhat nt j = u
    · by_cases hs : nt.s j = 0
      · simp [hu, hs, ha]
      · simp [hu, hs, ha]
    · have hn : ¬ (nt.s j ≠ 0 ∧ fhat nt j = u) := fun h => hu h.2
      rw [if_neg hn, if_neg hu, mul_zero]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ.image (fhat nt)) (g := fhat nt)
    (fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j))]
  refine Finset.sum_eq_zero fun u hu => ?_
  obtain ⟨j0, -, rfl⟩ := Finset.mem_image.1 hu
  have e : ∑ j in Finset.univ.filter (fun j => fhat nt j = fhat nt j0),
      a j * relu (lin (fhat nt j) x) =
      (∑ j in Finset.univ.filter (fun j => fhat nt j = fhat nt j0), a j) *
        relu (lin (fhat nt j0) x) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
  rw [e, ← hΩ]
  by_cases hs : nt.s j0 = 0
  · have h0 : fhat nt j0 = 0 := by
      funext i
      simp [fhat, hs]
    rw [h0]
    simp [lin, relu]
  · rw [hcz j0 hs, zero_mul]

/-- **Static comparator identity.** With `corr_c ≡ 0`, `preact_c = Gp_c`, so
`d_c preact_c = max(x_p,x_q) - max(x_r,x_s)`. -/
theorem preact_static (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hcz : CorrZero73 net c) (x : Point 4) :
    net.val.w₃ c * preact net.val.toZ c x = max (x p) (x q) - max (x r) (x s) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcomp, -⟩ := hR
  rw [preact_eq_Gp_corr, corr_zero73 net hcz, add_zero]
  exact hcomp x

/-- **Comparator form by one input permutation**, given oriented frame rows. -/
theorem cform_core (net : ExactFiber 4 7 3) (hzb : net.val.HasZeroBiases) (c : Fin 3)
    {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
    (hrs : r ≠ s) (hdc : 0 < net.val.w₃ c)
    (hid : ∀ x, net.val.w₃ c * preact net.val.toZ c x = max (x p) (x q) - max (x r) (x s))
    {j0 k0 : Fin 7} {ca cb : ℝ} (hca : 0 < ca) (hcb : 0 < cb)
    (hA : net.val.W₁ j0 = ca • (unitVec p - unitVec q))
    (hB : net.val.W₁ k0 = cb • (unitVec r - unitVec s)) :
    ∃ net' : ExactFiber 4 7 3, CForm net'.val ∧
      (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
        ConnectedComponents.mk (quotientMk net') := by
  set σ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![p, q, r, s]
    (Finite.injective_iff_bijective.1 (inj4 p q r s hpq hpr hps hqr hqs hrs))
  have σ0 : σ 0 = p := rfl
  have σ1 : σ 1 = q := rfl
  have σ2 : σ 2 = r := rfl
  have σ3 : σ 3 = s := rfl
  refine ⟨permuteInputsFiber σ net, ?_, by
    rw [quotientMk_eq_of_step (SymmetryStep.input net σ)]⟩
  have eW1 : ∀ j i, (permuteInputsFiber σ net).val.W₁ j i = net.val.W₁ j (σ i) :=
    fun _ _ => rfl
  have eW2 : ∀ k j, (permuteInputsFiber σ net).val.W₂ k j = net.val.W₂ k j := fun _ _ => rfl
  have ew3 : ∀ k, (permuteInputsFiber σ net).val.w₃ k = net.val.w₃ k := fun _ => rfl
  refine ⟨⟨hzb.1, hzb.2.1, hzb.2.2⟩, c, j0, k0, ca, cb, (net.val.w₃ c)⁻¹, hca, hcb,
    inv_pos.2 hdc, ?_, ?_, ?_, ?_⟩
  · funext i
    rw [eW1, hA]
    fin_cases i <;> simp [σ0, σ1, σ2, σ3, unitVec, hpq, hpq.symm, hpr, hps, hqr, hqs, hrs,
      hpr.symm, hps.symm, hqr.symm, hqs.symm, hrs.symm]
  · funext i
    rw [eW1, hB]
    fin_cases i <;> simp [σ0, σ1, σ2, σ3, unitVec, hpq, hpq.symm, hpr, hps, hqr, hqs, hrs,
      hpr.symm, hps.symm, hqr.symm, hqs.symm, hrs.symm]
  · rw [ew3]
    exact mul_inv_cancel hdc.ne'
  · intro x
    set y : Point 4 := fun i => x (σ.symm i)
    have hlin : ∀ j, (∑ i, (permuteInputsFiber σ net).val.W₁ j i * x i) =
        lin (net.val.toZ.A j) y := by
      intro j
      unfold lin
      rw [← Equiv.sum_comp σ (fun i => net.val.toZ.A j i * y i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eW1]
      show net.val.W₁ j (σ i) * x i = net.val.W₁ j (σ i) * x (σ.symm (σ i))
      rw [Equiv.symm_apply_apply]
    have hpre : (∑ j, (permuteInputsFiber σ net).val.W₂ c j *
        relu (∑ i, (permuteInputsFiber σ net).val.W₁ j i * x i)) = preact net.val.toZ c y := by
      unfold preact
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hlin, eW2]
      rfl
    have hy0 : y p = x 0 := by
      show x (σ.symm p) = x 0
      rw [← σ0, Equiv.symm_apply_apply]
    have hy1 : y q = x 1 := by
      show x (σ.symm q) = x 1
      rw [← σ1, Equiv.symm_apply_apply]
    have hy2 : y r = x 2 := by
      show x (σ.symm r) = x 2
      rw [← σ2, Equiv.symm_apply_apply]
    have hy3 : y s = x 3 := by
      show x (σ.symm s) = x 3
      rw [← σ3, Equiv.symm_apply_apply]
    have h := hid y
    rw [hy0, hy1, hy2, hy3] at h
    rw [hpre, ← h, ← mul_assoc, inv_mul_cancel hdc.ne', one_mul]

/-- Orientation of a frame row: `κ (e_a - e_b)` with `κ ≠ 0` is `ca (e_a - e_b)` or
`ca (e_b - e_a)` with `ca > 0`. -/
lemma frame_orient {v : Point 4} {a b : Fin 4} {κ : ℝ} (hκ : κ ≠ 0)
    (hv : v = κ • (unitVec a - unitVec b)) :
    (0 < κ ∧ v = κ • (unitVec a - unitVec b)) ∨ (0 < -κ ∧ v = (-κ) • (unitVec b - unitVec a)) := by
  rcases lt_or_gt_of_ne hκ with h | h
  · right
    refine ⟨neg_pos.2 h, ?_⟩
    rw [hv, neg_smul, ← smul_neg, neg_sub]
  · exact Or.inl ⟨h, hv⟩

/-- **Step a7a (static comparator form).** A zero-bias exact `(7,3)` network with a role tuple
and `corr_c ≡ 0` is joined by one input permutation to a network in comparator form. -/
theorem cform_of_corr (net : ExactFiber 4 7 3) (hzb : net.val.HasZeroBiases) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hcz : CorrZero73 net c) :
    ∃ net' : ExactFiber 4 7 3, CForm net'.val ∧
      (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) = ConnectedComponents.mk (quotientMk net') := by
  obtain ⟨⟨j0, -, -, κ, hκ, hA⟩, ⟨k0, -, -, κ', hκ', hB⟩⟩ := frame73 hR
  have hid := preact_static net hR hcz
  obtain ⟨-, -, -, -, -, -, -, -, hdc, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR
  change net.val.W₁ j0 = κ • (unitVec p - unitVec q) at hA
  change net.val.W₁ k0 = κ' • (unitVec r - unitVec s) at hB
  rcases frame_orient hκ hA with ⟨hca, hA'⟩ | ⟨hca, hA'⟩ <;>
    rcases frame_orient hκ' hB with ⟨hcb, hB'⟩ | ⟨hcb, hB'⟩
  · exact cform_core net hzb c hpq hpr hps hqr hqs hrs hdc hid hca hcb hA' hB'
  · refine cform_core net hzb c hpq hps hpr hqs hqr hrs.symm hdc (fun x => ?_) hca hcb hA' hB'
    rw [hid x, max_comm (x r)]
  · refine cform_core net hzb c hpq.symm hqr hqs hpr hps hrs hdc (fun x => ?_) hca hcb hA' hB'
    rw [hid x, max_comm (x p)]
  · refine cform_core net hzb c hpq.symm hqs hqr hps hpr hrs.symm hdc (fun x => ?_) hca hcb
      hA' hB'
    rw [hid x, max_comm (x p), max_comm (x r)]

end MaxCaterpillar.Fiber.WipRelay73

#print axioms MaxCaterpillar.Fiber.WipRelay73.cform_of_corr
#print axioms MaxCaterpillar.Fiber.WipRelay73.corr_zero73
#print axioms MaxCaterpillar.Fiber.WipRelay73.preact_static
#print axioms MaxCaterpillar.Fiber.WipRelay73.cform_core
