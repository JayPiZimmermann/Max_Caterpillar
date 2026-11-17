import research.sN.wip_counts.twogate73.TVisible
import research.sN.wip_counts.twogate73.TFacet
import research.sN.wip_counts.twogate73.TRoles
import research.sN.wip_counts.twogate73.Z4Unpaired

/-! # twogate73 / Z4Paired: `z = 4` with a proportional zero-sum pair gives `CorrZero73`

Step `b2k_z4_paired` of lane B.

`z4_paired`: a role package `TRoles net n m c p q r s` with four zero-sum rows, `NoProp` and
`PairZ net p q` has `Ω_c = 0` on every class (`CorrZero73 net c`).

Route.
* `t_freeCover` (`z = 4 ∧ PairZ`) gives `FreeCover`; `z4_facets` gives the nonzero-sum rows
  `a, b, k` (`a, b` of one sign, `k` of the other), `fhat k ∈ [fhat a, fhat b]` and `SegFacets`.
* `fib_kill` (any `z`): with a free cover, a class `v` such that every nonzero-sum row of another
  class has `W_cj = 0` has `Ω_c(v) = 0`. Proof: `v` has a negative coordinate `i`; the free cover
  gives a free cross pair whose complement contains `i`, and `t_visible` at that pair sums
  `W_cj |s_j|` over the fiber of `v`, where only rows of class `v` carry weight.
* `fhat a = fhat b`: then `fhat k = fhat a`, all nonzero-sum rows share one class, and `fib_kill`
  applies with a vacuous weight hypothesis.
* `fhat a ≠ fhat b`: `kill_class` (step `b2j`, through `t_facet_kill`) kills both extreme classes.
  If `fhat k` is an extreme class, this is all. Otherwise `Ω_c(fhat a) = W_ca |s_a|` and
  `Ω_c(fhat b) = W_cb |s_b|`, so `W_ca = W_cb = 0`, and `fib_kill` kills the middle class.

The step text's link analysis, the `(1,4,2)` argument through `τ_c = 0` and the `-∞` residual are
not needed: the fiber sum of `t_visible` already contains the middle class once the weights of the
extreme rows vanish. `¬ OneGateEnd` is not used.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)

/-- **Fiber kill.** With `TRoles`, `NoProp` and a free cover, a point `v` with coordinate sum
`-1` such that every nonzero-sum row of a class different from `v` has `W_cj = 0` satisfies
`Ω_c(v) = 0`. -/
theorem fib_kill (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hcov : WipRelay73.FreeCover net.val.toZ p q r s) {v : Point 4} (hv : ∑ i, v i = -1)
    (hW : ∀ j, net.val.toZ.s j ≠ 0 → WipNormal73z2.fhat net.val.toZ j ≠ v →
      net.val.toZ.W c j = 0) :
    WipRelay73.Omega net.val.toZ c v = 0 := by
  classical
  have h : ∀ x, net.val.toZ.eval x = Maximum 4 x := net.val.toZ_eval_of_max net.property
  have hR' := roles_of_troles hR
  obtain ⟨i, hi⟩ : ∃ i, v i < 0 := by
    by_contra hno
    push_neg at hno
    have h2 : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => hno i
    linarith
  have key : ∀ c'' d'' : Fin 4,
      ∑ j in Finset.univ.filter (WipNormal73z2.InFib net.val.toZ v c'' d''),
        net.val.toZ.W c j * |net.val.toZ.s j| = WipRelay73.Omega net.val.toZ c v := by
    intro c'' d''
    rw [Finset.sum_filter]
    unfold WipRelay73.Omega
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : WipNormal73z2.InFib net.val.toZ v c'' d'' j
    · rw [if_pos hj]
      by_cases he : WipNormal73z2.fhat net.val.toZ j = v
      · rw [if_pos (show net.val.toZ.s j ≠ 0 ∧ WipNormal73z2.fhat net.val.toZ j = v from
          ⟨hj.1, he⟩)]
      · rw [hW j hj.1 he, zero_mul, zero_mul]
    · have h' : ¬ (net.val.toZ.s j ≠ 0 ∧ WipNormal73z2.fhat net.val.toZ j = v) :=
        fun ⟨h1, h2⟩ => hj ⟨h1, congrFun h2 c'', congrFun h2 d''⟩
      rw [if_neg hj, if_neg h', mul_zero]
  obtain ⟨a, b, c', d', -, -, hab, hac, had, hbc, hbd, hcd, hfree, hic⟩ := hcov i
  rcases hic with e | e
  · rw [e] at hi
    rw [← key c' d']
    exact t_visible net.val.toZ h hR' hnp hab hac had hbc hbd hcd hfree v hi
  · rw [e] at hi
    rw [← key d' c']
    exact t_visible net.val.toZ h hR' hnp hab had hac hbd hbc hcd.symm
      (WipRelay73.freePair_swap34.1 hfree) v hi

/-! ## The step theorem -/

/-- **Step `b2k_z4_paired`.** Four zero-sum rows with a proportional zero-sum pair of nonzero
`(p+q)`-sum: `Ω_c` vanishes on every class. -/
theorem z4_paired (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ) (hz : (Finset.univ.filter fun j => net.val.toZ.s j = 0).card = 4) (hpair : PairZ net p q) : WipRelay73.CorrZero73 net c := by
  have hFC := t_freeCover net hR (Or.inr ⟨hz, hpair⟩)
  obtain ⟨a, b, k, hab, hak, hbk, hsg, hcov, hkseg, hSF⟩ := WipRelay73.z4_facets net hz
  have hsa : net.val.toZ.s a ≠ 0 := by
    rcases hsg with ⟨h1, -, -⟩ | ⟨h1, -, -⟩
    · exact h1.ne'
    · exact h1.ne
  have hsb : net.val.toZ.s b ≠ 0 := by
    rcases hsg with ⟨-, h1, -⟩ | ⟨-, h1, -⟩
    · exact h1.ne'
    · exact h1.ne
  have hsk : net.val.toZ.s k ≠ 0 := by
    rcases hsg with ⟨-, -, h1⟩ | ⟨-, -, h1⟩
    · exact h1.ne
    · exact h1.ne'
  have sa := WipNormal73z2.sum_fhat net.val.toZ a hsa
  have sb := WipNormal73z2.sum_fhat net.val.toZ b hsb
  have sk := WipNormal73z2.sum_fhat net.val.toZ k hsk
  intro j0 hs0
  by_cases hba : WipNormal73z2.fhat net.val.toZ b = WipNormal73z2.fhat net.val.toZ a
  · -- one class for all nonzero-sum rows
    have hka : WipNormal73z2.fhat net.val.toZ k = WipNormal73z2.fhat net.val.toZ a := by
      rw [hba, segment_same] at hkseg
      exact Set.mem_singleton_iff.1 hkseg
    have hcl : ∀ j, net.val.toZ.s j ≠ 0 →
        WipNormal73z2.fhat net.val.toZ j = WipNormal73z2.fhat net.val.toZ a := by
      intro j hj
      rcases hcov j hj with e | e | e
      · rw [e]
      · rw [e, hba]
      · rw [e, hka]
    refine fib_kill net hR hnp hFC (WipNormal73z2.sum_fhat net.val.toZ j0 hs0) ?_
    intro j hj hne
    exact absurd ((hcl j hj).trans (hcl j0 hs0).symm) hne
  -- two extreme classes: both are killed through the free cover
  obtain ⟨i, hi⟩ := exists_lt_coord sa sb hba
  obtain ⟨i', hi'⟩ := exists_lt_coord sb sa (Ne.symm hba)
  have hKa := kill_class net hR sa hSF.2.2.2.1 hFC hi
  have hKb := kill_class net hR sb hSF.2.2.2.2.1 hFC hi'
  rcases hcov j0 hs0 with e | e | e
  · rw [e]
    exact hKa
  · rw [e]
    exact hKb
  rw [e]
  by_cases hka : WipNormal73z2.fhat net.val.toZ k = WipNormal73z2.fhat net.val.toZ a
  · rw [hka]
    exact hKa
  by_cases hkb : WipNormal73z2.fhat net.val.toZ k = WipNormal73z2.fhat net.val.toZ b
  · rw [hkb]
    exact hKb
  -- the middle class: the extreme rows have weight zero, then `fib_kill`
  have hzr : ∀ j, j ≠ a → j ≠ b → j ≠ k → net.val.toZ.s j = 0 := by
    intro j h1 h2 h3
    by_contra h
    rcases hcov j h with e | e | e
    · exact h1 e
    · exact h2 e
    · exact h3 e
  have hOm : ∀ u : Point 4, WipRelay73.Omega net.val.toZ c u =
      net.val.toZ.W c a * (if net.val.toZ.s a ≠ 0 ∧ WipNormal73z2.fhat net.val.toZ a = u
        then |net.val.toZ.s a| else 0) +
      net.val.toZ.W c b * (if net.val.toZ.s b ≠ 0 ∧ WipNormal73z2.fhat net.val.toZ b = u
        then |net.val.toZ.s b| else 0) +
      net.val.toZ.W c k * (if net.val.toZ.s k ≠ 0 ∧ WipNormal73z2.fhat net.val.toZ k = u
        then |net.val.toZ.s k| else 0) := by
    intro u
    unfold WipRelay73.Omega
    rw [WipRelay73.sum_three73 hab hak hbk]
    intro j h1 h2 h3
    rw [if_neg (fun h => h.1 (hzr j h1 h2 h3)), mul_zero]
  have hWa : net.val.toZ.W c a = 0 := by
    have e1 := hKa
    rw [hOm, if_pos (show net.val.toZ.s a ≠ 0 ∧
        WipNormal73z2.fhat net.val.toZ a = WipNormal73z2.fhat net.val.toZ a from ⟨hsa, rfl⟩),
      if_neg (fun h => hba h.2), if_neg (fun h => hka h.2), mul_zero, mul_zero, add_zero,
      add_zero] at e1
    exact (mul_eq_zero.1 e1).resolve_right (abs_pos.2 hsa).ne'
  have hWb : net.val.toZ.W c b = 0 := by
    have e1 := hKb
    rw [hOm, if_neg (fun h => hba h.2.symm), if_pos (show net.val.toZ.s b ≠ 0 ∧
        WipNormal73z2.fhat net.val.toZ b = WipNormal73z2.fhat net.val.toZ b from ⟨hsb, rfl⟩),
      if_neg (fun h => hkb h.2), mul_zero, mul_zero, zero_add, add_zero] at e1
    exact (mul_eq_zero.1 e1).resolve_right (abs_pos.2 hsb).ne'
  refine fib_kill net hR hnp hFC sk ?_
  intro j hj hne
  rcases hcov j hj with e | e | e
  · rw [e]
    exact hWa
  · rw [e]
    exact hWb
  · exact absurd (by rw [e]) hne

end MaxCaterpillar.Fiber.WipTwoGate73

#print axioms MaxCaterpillar.Fiber.WipTwoGate73.fib_kill
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.z4_paired
