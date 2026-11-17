import research.sN.wip_counts.relay73.Visible
import research.sN.wip_counts.relay73.Crease

/-! # relay73 / Z4: at `z = 4` without star roots, `Ω_c ≡ 0` (step `a5a`)

Fix a role tuple `Roles73 net n m c p q r s` of an exact `(7,3)` network with `z = 4` zero-sum
rows, `NoProp`, and no star roots (`¬ Star4`). By `z4_facets` the nonzero-sum rows are `a, b, k`
(`a, b` of one sign, `k` of the other) with `u_k ∈ [u_a, u_b]` (`u_j = fhat j`), and the facets of
`K+` are described by `SegFacets u_a u_b`. Write `ω_j = W_cj |s_j|`.

* Case 1 (no link): `cover_z4` and `nolink73`.
* Case 2 (a link): two distinct classes agree off a free cross pair `(α, β)` (complement
  `α' ∈ {p,q}`, `β' ∈ {r,s}`). Since the classes are collinear, `u_b - u_a = λ (e_α - e_β)`,
  `λ ≠ 0`; `z4_link` swaps `a` and `b` to get `λ > 0` and calls `z4_link_core`:
  (i) a class with a negative coordinate in `{α, β}` is killed by `visible_kill` (its cover pair
  has `α` or `β` in the complement, and the classes are separated by that coordinate);
  (ii) if `u_{α'}, u_{β'} ≥ 0`, every class has such a negative coordinate;
  (iii) otherwise `visible73` on `(α, β)` gives `ω_a + ω_b + ω_k = 0`, and `τ_c = 0` gives
  `ω_k = 0`, `ω_a + ω_b = 0`; so `Ω_c(u_a) = ω_a`, `Ω_c(u_b) = -ω_a`. If `ω_a ≠ 0`, the one-sided
  clause of `roles73_clauses` at the vertex points `vtx u_a α`, `vtx u_b β` (on the facets by
  `SegFacets`) forces `(u_a)_α = (u_b)_β = 0`; then `crease_row73` gives the roots `(α', β')`
  and `(α', β)` (if `u_{β'} ≠ 0`) or `(α, β')` (if `u_{α'} ≠ 0`), two adjacent roots, i.e.
  `Star4`: contradiction.
* `z4_nonstar` (step theorem).

Test (`ex4_z4_nonstar`): the hypotheses of `z4_nonstar` hold for `ex4` with the role tuple
`0 1 2 | 0 1 2 3` (nonvacuity).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipRelay73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2 MaxCaterpillar.Fiber.WipNormal73z2.R1S73

/-! ## Finite bookkeeping -/

lemma sum_three73 {f : Fin 7 → ℝ} {a b k : Fin 7} (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k)
    (hf : ∀ j, j ≠ a → j ≠ b → j ≠ k → f j = 0) : ∑ j, f j = f a + f b + f k := by
  have h := Finset.sum_subset (Finset.subset_univ ({a, b, k} : Finset (Fin 7))) (f := f)
    (fun j _ hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hf j hj.1 hj.2.1 hj.2.2)
  rw [← h, Finset.sum_insert (by simp [hab, hak]), Finset.sum_insert (by simp [hbk]),
    Finset.sum_singleton, add_assoc]

/-- Coordinates of `f + t (e_α - e_β)`. -/
lemma dvec_apply (f : Point 4) (t : ℝ) (α β i : Fin 4) :
    (f + t • (unitVec α - unitVec β)) i =
      f i + t * ((if i = α then 1 else 0) - (if i = β then 1 else 0)) := rfl

lemma lin_dvec (f x : Point 4) (t : ℝ) (α β : Fin 4) :
    lin (f + t • (unitVec α - unitVec β)) x = lin f x + t * (x α - x β) := by
  rw [lin_add_left, lin_smul_left, lin_comm4 (unitVec α - unitVec β), lin_sub_right,
    lin_unitVec, lin_unitVec]

/-- A nonzero zero-sum row vanishing at `c'`, `d'` makes the pair `(a, b)` non-free. -/
lemma not_free_of_row {nt : ZNet 4 7 3} {a b c' d' : Fin 4} (hab : a ≠ b) (hac : a ≠ c')
    (had : a ≠ d') (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d') {j : Fin 7} (hs : nt.s j = 0)
    (hA : nt.A j ≠ 0) (hc : nt.A j c' = 0) (hd : nt.A j d' = 0) :
    ¬ WipNormal73z2.C73.FreePair nt a b c' d' := by
  intro hf
  have he := hf j hs hc hd
  have h4 := sum4 a b c' d' hab hac had hbc hbd hcd (nt.A j)
  have hs' : ∑ i, nt.A j i = 0 := hs
  apply hA
  funext i
  rcases cover4 a b c' d' hab hac had hbc hbd hcd i with h | h | h | h <;> rw [h]
  · show nt.A j a = 0
    linarith
  · show nt.A j b = 0
    linarith
  · exact hc
  · exact hd

/-- The exceptional form `μ e_a - (1 + μ) e_b` vanishes off `{a, b}`. -/
lemma exc_of_coord {u : Point 4} {a b i : Fin 4} (hia : i ≠ a) (hib : i ≠ b) (hu : u i ≠ 0) :
    ∀ μ : ℝ, u ≠ μ • unitVec a - (1 + μ) • unitVec b := by
  intro μ he
  apply hu
  rw [he]
  show μ * (if i = a then 1 else 0) - (1 + μ) * (if i = b then 1 else 0) = 0
  rw [if_neg hia, if_neg hib]
  ring

/-- The complement of a cross pair is a cross pair. -/
lemma compl_split {p q r s α β c0 d0 : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (hα : α = p ∨ α = q) (hβ : β = r ∨ β = s)
    (hαc : α ≠ c0) (hαd : α ≠ d0) (hβc : β ≠ c0) (hβd : β ≠ d0) (hcd : c0 ≠ d0) :
    ((c0 = p ∨ c0 = q) ∧ (d0 = r ∨ d0 = s)) ∨ ((d0 = p ∨ d0 = q) ∧ (c0 = r ∨ c0 = s)) := by
  rcases cover4 p q r s hpq hpr hps hqr hqs hrs c0 with h1 | h1 | h1 | h1 <;>
  rcases cover4 p q r s hpq hpr hps hqr hqs hrs d0 with h2 | h2 | h2 | h2 <;>
  rcases hα with h3 | h3 <;> rcases hβ with h4 | h4 <;> subst h1 h2 h3 h4 <;> simp_all

/-- Two adjacent roots form a star. -/
lemma star_of_roots {nt : ZNet 4 7 3} {p q r s α β α' β' : Fin 4}
    (hα : α = p ∨ α = q) (hβ : β = r ∨ β = s) (hα' : α' = p ∨ α' = q) (hβ' : β' = r ∨ β' = s)
    (hαα' : α ≠ α') (hββ' : β ≠ β')
    (h0 : ¬ WipNormal73z2.C73.FreePair nt α' β' α β)
    (h12 : ¬ WipNormal73z2.C73.FreePair nt α' β α β' ∨
      ¬ WipNormal73z2.C73.FreePair nt α β' α' β) :
    Star4 nt p q r s := by
  unfold Star4
  rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;> rcases hα' with rfl | rfl <;>
    rcases hβ' with rfl | rfl <;>
    first | exact absurd rfl hαα' | exact absurd rfl hββ' | tauto

lemma segFacets_symm {nt : ZNet 4 7 3} {ua ub : Point 4} (h : SegFacets nt ua ub) :
    SegFacets nt ub ua := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨fun y => (h1 y).trans and_comm, h3, h2, h5, h4,
    fun u y hf hu => (h6 u y hf hu).symm, h8, h7⟩

/-- Test points `s e_i + t e_j`. -/
def pt2 (i j : Fin 4) (s t : ℝ) : Point 4 := fun l => if l = i then s else if l = j then t else 0

lemma pt2_i (i j : Fin 4) (s t : ℝ) : pt2 i j s t i = s := if_pos rfl

lemma pt2_j {i j : Fin 4} (h : j ≠ i) (s t : ℝ) : pt2 i j s t j = t := by
  unfold pt2
  rw [if_neg h, if_pos rfl]

lemma pt2_o {i j l : Fin 4} (hi : l ≠ i) (hj : l ≠ j) (s t : ℝ) : pt2 i j s t l = 0 := by
  unfold pt2
  rw [if_neg hi, if_neg hj]

/-- A lifted test point on the open facet of `u` with the tie pattern of a cross wall piece. -/
lemma hpt_of {nt : ZNet 4 7 3} {u : Point 4} {a b c' d' : Fin 4} (x : Point 4)
    (hf : OnFacet nt u (x + diag (lin u x))) (hab : x a = x b) (hc : x c' < x a)
    (hd : x d' < x a) :
    ∃ y0 : Point 4, OnFacet nt u y0 ∧ y0 a = y0 b ∧ y0 c' < y0 a ∧ y0 d' < y0 a := by
  refine ⟨_, hf, ?_, ?_, ?_⟩
  · show x a + lin u x = x b + lin u x
    rw [hab]
  · show x c' + lin u x < x a + lin u x
    linarith
  · show x d' + lin u x < x a + lin u x
    linarith

/-! ## The linked case -/

/-- **The linked case with `λ > 0`.** -/
theorem z4_link_core {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hns : ¬ Star4 net.val.toZ p q r s)
    {a b k : Fin 7} (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k)
    (hsg : (0 < net.val.toZ.s a ∧ 0 < net.val.toZ.s b ∧ net.val.toZ.s k < 0) ∨
      (net.val.toZ.s a < 0 ∧ net.val.toZ.s b < 0 ∧ 0 < net.val.toZ.s k))
    (hcov : ∀ j, net.val.toZ.s j ≠ 0 → j = a ∨ j = b ∨ j = k)
    (hk : fhat net.val.toZ k ∈ segment ℝ (fhat net.val.toZ a) (fhat net.val.toZ b))
    (hSeg : SegFacets net.val.toZ (fhat net.val.toZ a) (fhat net.val.toZ b))
    {α β α' β' : Fin 4} (hα : α = p ∨ α = q) (hβ : β = r ∨ β = s) (hα' : α' = p ∨ α' = q)
    (hβ' : β' = r ∨ β' = s) (hαα' : α ≠ α') (hββ' : β ≠ β')
    (hfree : WipNormal73z2.C73.FreePair net.val.toZ α β α' β')
    {lam : ℝ} (hlam : 0 < lam)
    (hdiff : fhat net.val.toZ b = fhat net.val.toZ a + lam • (unitVec α - unitVec β)) :
    CorrZero73 net c := by
  classical
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, hTc, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  have hαβ : α ≠ β := cross_ne hpr hps hqr hqs hα hβ
  have hαβ' : α ≠ β' := cross_ne hpr hps hqr hqs hα hβ'
  have hα'β : α' ≠ β := cross_ne hpr hps hqr hqs hα' hβ
  have hα'β' : α' ≠ β' := cross_ne hpr hps hqr hqs hα' hβ'
  have hsa : net.val.toZ.s a ≠ 0 := by
    rcases hsg with ⟨h, -, -⟩ | ⟨h, -, -⟩
    · exact h.ne'
    · exact h.ne
  have hsb : net.val.toZ.s b ≠ 0 := by
    rcases hsg with ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact h.ne'
    · exact h.ne
  have hoff : ∀ j, j ≠ a → j ≠ b → j ≠ k → net.val.toZ.s j = 0 := by
    intro j h1 h2 h3
    by_contra hj
    rcases hcov j hj with h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
  have hsumf : ∀ j, net.val.toZ.s j ≠ 0 → fhat net.val.toZ j α + fhat net.val.toZ j β +
      fhat net.val.toZ j α' + fhat net.val.toZ j β' = -1 := by
    intro j hj
    have h := sum_fhat net.val.toZ j hj
    rwa [sum4 α β α' β' hαβ hαα' hαβ' hα'β.symm hββ' hα'β'] at h
  -- every class is `u_a + t (e_α - e_β)`
  have hrep : ∀ j, net.val.toZ.s j ≠ 0 → ∃ t : ℝ,
      fhat net.val.toZ j = fhat net.val.toZ a + t • (unitVec α - unitVec β) := by
    intro j hj
    rcases hcov j hj with h | h | h <;> rw [h]
    · exact ⟨0, by rw [zero_smul, add_zero]⟩
    · exact ⟨lam, hdiff⟩
    · obtain ⟨θ1, θ2, -, -, hθ, he⟩ := hk
      refine ⟨θ2 * lam, ?_⟩
      rw [← he, hdiff]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [show θ1 = 1 - θ2 by linarith]
      ring
  have hshα' : ∀ j, net.val.toZ.s j ≠ 0 → fhat net.val.toZ j α' = fhat net.val.toZ a α' := by
    intro j hj
    obtain ⟨t, ht⟩ := hrep j hj
    rw [ht, dvec_apply, if_neg hαα'.symm, if_neg hα'β]
    ring
  have hshβ' : ∀ j, net.val.toZ.s j ≠ 0 → fhat net.val.toZ j β' = fhat net.val.toZ a β' := by
    intro j hj
    obtain ⟨t, ht⟩ := hrep j hj
    rw [ht, dvec_apply, if_neg hαβ'.symm, if_neg hββ'.symm]
    ring
  have hsα : ∀ j j', net.val.toZ.s j ≠ 0 → net.val.toZ.s j' ≠ 0 →
      fhat net.val.toZ j α = fhat net.val.toZ j' α → fhat net.val.toZ j = fhat net.val.toZ j' := by
    intro j j' hj hj' he
    obtain ⟨t, ht⟩ := hrep j hj
    obtain ⟨t', ht'⟩ := hrep j' hj'
    rw [ht, ht'] at he ⊢
    rw [dvec_apply, dvec_apply, if_pos rfl, if_neg hαβ] at he
    have : t = t' := by linarith
    rw [this]
  have hsβ : ∀ j j', net.val.toZ.s j ≠ 0 → net.val.toZ.s j' ≠ 0 →
      fhat net.val.toZ j β = fhat net.val.toZ j' β → fhat net.val.toZ j = fhat net.val.toZ j' := by
    intro j j' hj hj' he
    obtain ⟨t, ht⟩ := hrep j hj
    obtain ⟨t', ht'⟩ := hrep j' hj'
    rw [ht, ht'] at he ⊢
    rw [dvec_apply, dvec_apply, if_pos rfl, if_neg hαβ.symm] at he
    have : t = t' := by linarith
    rw [this]
  have hcover : FreeCover net.val.toZ p q r s := cover_of_not_star hpq hpr hps hqr hqs hrs hns
  -- (i) a class with a negative coordinate in `{α, β}` is killed
  have kill : ∀ j0, net.val.toZ.s j0 ≠ 0 →
      (fhat net.val.toZ j0 α < 0 ∨ fhat net.val.toZ j0 β < 0) →
      Omega net.val.toZ c (fhat net.val.toZ j0) = 0 := by
    intro j0 hs0 hneg
    rcases hneg with hneg | hneg
    · obtain ⟨a1, b1, c1, d1, ha1, hb1, hab1, hac1, had1, hbc1, hbd1, hcd1, hfree1, hi1⟩ :=
        hcover α
      refine visible_kill hR hnp ha1 hb1 hab1 hac1 had1 hbc1 hbd1 hcd1 hfree1 hs0 ?_ ?_
      · rcases hi1 with h | h
        · left
          rw [← h]
          exact hneg
        · right
          rw [← h]
          exact hneg
      · intro j hj h1 h2
        refine hsα j j0 hj hs0 ?_
        rcases hi1 with h | h
        · rw [h]
          exact h1
        · rw [h]
          exact h2
    · obtain ⟨a1, b1, c1, d1, ha1, hb1, hab1, hac1, had1, hbc1, hbd1, hcd1, hfree1, hi1⟩ :=
        hcover β
      refine visible_kill hR hnp ha1 hb1 hab1 hac1 had1 hbc1 hbd1 hcd1 hfree1 hs0 ?_ ?_
      · rcases hi1 with h | h
        · left
          rw [← h]
          exact hneg
        · right
          rw [← h]
          exact hneg
      · intro j hj h1 h2
        refine hsβ j j0 hj hs0 ?_
        rcases hi1 with h | h
        · rw [h]
          exact h1
        · rw [h]
          exact h2
  -- (ii) nonnegative shared coordinates
  by_cases hpos : 0 ≤ fhat net.val.toZ a α' ∧ 0 ≤ fhat net.val.toZ a β'
  · intro j0 hs0
    apply kill j0 hs0
    have h1 := hsumf j0 hs0
    rw [hshα' j0 hs0, hshβ' j0 hs0] at h1
    by_contra hno
    push_neg at hno
    linarith [hpos.1, hpos.2, hno.1, hno.2]
  -- (iii) a negative shared coordinate: the visible sum over all classes vanishes
  have hvis : ∑ j, net.val.toZ.W c j * |net.val.toZ.s j| = 0 := by
    have hneg : fhat net.val.toZ a α' < 0 ∨ fhat net.val.toZ a β' < 0 := by
      by_contra h
      push_neg at h
      exact hpos h
    have key : ∀ c0 d0 : Fin 4, α ≠ c0 → α ≠ d0 → β ≠ c0 → β ≠ d0 → c0 ≠ d0 →
        WipNormal73z2.C73.FreePair net.val.toZ α β c0 d0 → fhat net.val.toZ a c0 < 0 →
        (∀ j, net.val.toZ.s j ≠ 0 → fhat net.val.toZ j c0 = fhat net.val.toZ a c0 ∧
          fhat net.val.toZ j d0 = fhat net.val.toZ a d0) →
        ∑ j, net.val.toZ.W c j * |net.val.toZ.s j| = 0 := by
      intro c0 d0 hαc hαd hβc hβd hcd hfr hneg0 hsh
      have hv := visible73 hR hnp hα hβ hαβ hαc hαd hβc hβd hcd hfr (fhat net.val.toZ a) hneg0
      rw [Finset.sum_filter] at hv
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hv
      by_cases hj : net.val.toZ.s j = 0
      · rw [hj, abs_zero, mul_zero]
        split_ifs <;> rfl
      · rw [if_pos ⟨hj, (hsh j hj).1, (hsh j hj).2⟩]
    rcases hneg with hneg | hneg
    · exact key α' β' hαα' hαβ' hα'β.symm hββ' hα'β' hfree hneg
        (fun j hj => ⟨hshα' j hj, hshβ' j hj⟩)
    · exact key β' α' hαβ' hαα' hββ' hα'β.symm hα'β'.symm (freePair_swap34.1 hfree) hneg
        (fun j hj => ⟨hshβ' j hj, hshα' j hj⟩)
  have hvis3 : net.val.toZ.W c a * |net.val.toZ.s a| + net.val.toZ.W c b * |net.val.toZ.s b| +
      net.val.toZ.W c k * |net.val.toZ.s k| = 0 := by
    have h3 := sum_three73 (f := fun j => net.val.toZ.W c j * |net.val.toZ.s j|) hab hak hbk
      (fun j h1 h2 h3 => by
        show net.val.toZ.W c j * |net.val.toZ.s j| = 0
        rw [hoff j h1 h2 h3, abs_zero, mul_zero])
    exact h3.symm.trans hvis
  have hT3 : net.val.toZ.W c a * pick (net.val.toZ.s a) (net.val.toZ.s a) 0 +
      net.val.toZ.W c b * pick (net.val.toZ.s b) (net.val.toZ.s b) 0 +
      net.val.toZ.W c k * pick (net.val.toZ.s k) (net.val.toZ.s k) 0 = 0 := by
    have h3 := sum_three73
      (f := fun j => net.val.toZ.W c j * pick (net.val.toZ.s j) (net.val.toZ.s j) 0) hab hak hbk
      (fun j h1 h2 h3 => by
        show net.val.toZ.W c j * pick (net.val.toZ.s j) (net.val.toZ.s j) 0 = 0
        rw [pick_zero (hoff j h1 h2 h3), mul_zero])
    exact h3.symm.trans hTc
  have hω : net.val.toZ.W c k * |net.val.toZ.s k| = 0 ∧
      net.val.toZ.W c a * |net.val.toZ.s a| + net.val.toZ.W c b * |net.val.toZ.s b| = 0 := by
    rcases hsg with ⟨ha, hb, hk'⟩ | ⟨ha, hb, hk'⟩
    · rw [pick_pos ha, pick_pos hb, pick_neg hk'] at hT3
      rw [abs_of_pos ha, abs_of_pos hb] at hvis3 ⊢
      constructor <;> linarith
    · rw [pick_neg ha, pick_neg hb, pick_pos hk'] at hT3
      rw [abs_of_pos hk'] at hvis3 ⊢
      constructor <;> linarith
  have hΩform : ∀ u, Omega net.val.toZ c u =
      net.val.toZ.W c a * (if net.val.toZ.s a ≠ 0 ∧ fhat net.val.toZ a = u then
        |net.val.toZ.s a| else 0) +
      net.val.toZ.W c b * (if net.val.toZ.s b ≠ 0 ∧ fhat net.val.toZ b = u then
        |net.val.toZ.s b| else 0) +
      net.val.toZ.W c k * (if net.val.toZ.s k ≠ 0 ∧ fhat net.val.toZ k = u then
        |net.val.toZ.s k| else 0) := by
    intro u
    unfold Omega
    exact sum_three73 hab hak hbk (fun j h1 h2 h3 => by
      rw [if_neg (fun h => h.1 (hoff j h1 h2 h3)), mul_zero])
  have hfab : fhat net.val.toZ b ≠ fhat net.val.toZ a := by
    intro h
    have h' := congrFun h α
    rw [hdiff, dvec_apply, if_pos rfl, if_neg hαβ] at h'
    linarith
  have hkz : ∀ u, net.val.toZ.W c k * (if net.val.toZ.s k ≠ 0 ∧ fhat net.val.toZ k = u then
      |net.val.toZ.s k| else 0) = 0 := by
    intro u
    split_ifs
    · exact hω.1
    · exact mul_zero _
  have hΩa : Omega net.val.toZ c (fhat net.val.toZ a) = net.val.toZ.W c a * |net.val.toZ.s a| := by
    rw [hΩform, if_pos ⟨hsa, rfl⟩, if_neg (fun h => hfab h.2), hkz]
    ring
  have hΩb : Omega net.val.toZ c (fhat net.val.toZ b) = net.val.toZ.W c b * |net.val.toZ.s b| := by
    rw [hΩform, if_neg (fun h => hfab h.2.symm), if_pos ⟨hsb, rfl⟩, hkz]
    ring
  -- it suffices to kill `u_a`
  have hωa : net.val.toZ.W c a * |net.val.toZ.s a| = 0 := by
    by_contra hωa
    have hΩa0 : Omega net.val.toZ c (fhat net.val.toZ a) ≠ 0 := by
      rw [hΩa]
      exact hωa
    have hΩb0 : Omega net.val.toZ c (fhat net.val.toZ b) ≠ 0 := by
      rw [hΩb]
      intro h
      apply hωa
      linarith [hω.2]
    have hcl := (roles73_clauses hR).2.2
    obtain ⟨-, -, -, hS4, hS5, -, -, -⟩ := hSeg
    have hfa : ∀ x : Point 4, x α < x β →
        OnFacet net.val.toZ (fhat net.val.toZ a) (x + diag (lin (fhat net.val.toZ a) x)) := by
      intro x hx
      refine (hS4 x).2 (Or.inr ?_)
      rw [hdiff, lin_dvec]
      have := mul_neg_of_pos_of_neg hlam (sub_neg.2 hx)
      linarith
    have hfb : ∀ x : Point 4, x β < x α →
        OnFacet net.val.toZ (fhat net.val.toZ b) (x + diag (lin (fhat net.val.toZ b) x)) := by
      intro x hx
      refine (hS5 x).2 (Or.inr ?_)
      rw [hdiff, lin_dvec]
      have := mul_pos hlam (sub_pos.2 hx)
      linarith
    -- the one-sided clause at the vertex points
    have hva : fhat net.val.toZ a α = 0 := by
      by_contra h0
      apply hΩa0
      refine hcl (fhat net.val.toZ a) α (sum_fhat _ a hsa) ?_ h0
      have h := hfa (-unitVec α) (by
        show -(unitVec α α : ℝ) < -(unitVec α β)
        rw [uv_apply, uv_apply, if_pos rfl, if_neg hαβ.symm]
        norm_num)
      rwa [lin_neg_right, lin_unitVec] at h
    have hvb : fhat net.val.toZ b β = 0 := by
      by_contra h0
      apply hΩb0
      refine hcl (fhat net.val.toZ b) β (sum_fhat _ b hsb) ?_ h0
      have h := hfb (-unitVec β) (by
        show -(unitVec β β : ℝ) < -(unitVec β α)
        rw [uv_apply, uv_apply, if_pos rfl, if_neg hαβ]
        norm_num)
      rwa [lin_neg_right, lin_unitVec] at h
    have hbβ : fhat net.val.toZ b β = fhat net.val.toZ a β - lam := by
      rw [hdiff, dvec_apply, if_neg hαβ.symm, if_pos rfl]
      ring
    have hbα' : fhat net.val.toZ b α' = fhat net.val.toZ a α' := by
      rw [hdiff, dvec_apply, if_neg hαα'.symm, if_neg hα'β]
      ring
    have haβ : fhat net.val.toZ a β = lam := by linarith
    have hsum := hsumf a hsa
    -- root `(α', β')`
    have hR0 : ¬ WipNormal73z2.C73.FreePair net.val.toZ α' β' α β := by
      obtain ⟨j, hs, -, hA, hc, hd⟩ := crease_row73 hR (sum_fhat _ a hsa) hΩa0 hα' hβ'
        hα'β' hαα'.symm hα'β hαβ'.symm hββ'.symm hαβ
        (hpt_of (pt2 α β (-2) (-1)) (hfa _ (by rw [pt2_i, pt2_j hαβ.symm]; norm_num))
          (by rw [pt2_o hαα'.symm hα'β, pt2_o hαβ'.symm hββ'.symm])
          (by rw [pt2_i, pt2_o hαα'.symm hα'β]; norm_num)
          (by rw [pt2_j hαβ.symm, pt2_o hαα'.symm hα'β]; norm_num))
        (exc_of_coord hα'β.symm hββ' (by rw [haβ]; exact hlam.ne'))
      exact not_free_of_row hα'β' hαα'.symm hα'β hαβ'.symm hββ'.symm hαβ hs hA hc hd
    have hA'B' : fhat net.val.toZ a α' ≠ 0 ∨ fhat net.val.toZ a β' ≠ 0 := by
      by_contra h
      push_neg at h
      linarith [h.1, h.2]
    rcases hA'B' with hA' | hB'
    · -- root `(α, β')` from `u_b`
      have hR2 : ¬ WipNormal73z2.C73.FreePair net.val.toZ α β' α' β := by
        obtain ⟨j, hs, -, hA, hc, hd⟩ := crease_row73 hR (sum_fhat _ b hsb) hΩb0 hα hβ'
          hαβ' hαα' hαβ hα'β'.symm hββ'.symm hα'β
          (hpt_of (pt2 α' β (-1) (-1)) (hfb _ (by
              rw [pt2_j hα'β.symm, pt2_o hαα' hαβ]; norm_num))
            (by rw [pt2_o hαα' hαβ, pt2_o hα'β'.symm hββ'.symm])
            (by rw [pt2_i, pt2_o hαα' hαβ]; norm_num)
            (by rw [pt2_j hα'β.symm, pt2_o hαα' hαβ]; norm_num))
          (exc_of_coord hαα'.symm hα'β' (by rw [hbα']; exact hA'))
        exact not_free_of_row hαβ' hαα' hαβ hα'β'.symm hββ'.symm hα'β hs hA hc hd
      exact hns (star_of_roots hα hβ hα' hβ' hαα' hββ' hR0 (Or.inr hR2))
    · -- root `(α', β)` from `u_a`
      have hR1 : ¬ WipNormal73z2.C73.FreePair net.val.toZ α' β α β' := by
        obtain ⟨j, hs, -, hA, hc, hd⟩ := crease_row73 hR (sum_fhat _ a hsa) hΩa0 hα' hβ
          hα'β hαα'.symm hα'β' hαβ.symm hββ' hαβ'
          (hpt_of (pt2 α β' (-1) (-1)) (hfa _ (by
              rw [pt2_i, pt2_o hαβ.symm hββ']; norm_num))
            (by rw [pt2_o hαα'.symm hα'β', pt2_o hαβ.symm hββ'])
            (by rw [pt2_i, pt2_o hαα'.symm hα'β']; norm_num)
            (by rw [pt2_j hαβ'.symm, pt2_o hαα'.symm hα'β']; norm_num))
          (exc_of_coord hα'β'.symm hββ'.symm hB')
        exact not_free_of_row hα'β hαα'.symm hα'β' hαβ.symm hββ' hαβ' hs hA hc hd
      exact hns (star_of_roots hα hβ hα' hβ' hαα' hββ' hR0 (Or.inl hR1))
  -- conclusion: all weights vanish
  have hall : ∀ j, net.val.toZ.W c j * |net.val.toZ.s j| = 0 := by
    intro j
    by_cases hj : net.val.toZ.s j = 0
    · rw [hj, abs_zero, mul_zero]
    rcases hcov j hj with h | h | h <;> rw [h]
    · exact hωa
    · linarith [hω.2]
    · exact hω.1
  intro j0 _
  unfold Omega
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs
  · exact hall j
  · exact mul_zero _

/-- **The linked case.** Two distinct classes agree off the free cross pair `(α, β)`. -/
theorem z4_link {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hns : ¬ Star4 net.val.toZ p q r s)
    {a b k : Fin 7} (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k)
    (hsg : (0 < net.val.toZ.s a ∧ 0 < net.val.toZ.s b ∧ net.val.toZ.s k < 0) ∨
      (net.val.toZ.s a < 0 ∧ net.val.toZ.s b < 0 ∧ 0 < net.val.toZ.s k))
    (hcov : ∀ j, net.val.toZ.s j ≠ 0 → j = a ∨ j = b ∨ j = k)
    (hk : fhat net.val.toZ k ∈ segment ℝ (fhat net.val.toZ a) (fhat net.val.toZ b))
    (hSeg : SegFacets net.val.toZ (fhat net.val.toZ a) (fhat net.val.toZ b))
    {α β α' β' : Fin 4} (hα : α = p ∨ α = q) (hβ : β = r ∨ β = s) (hα' : α' = p ∨ α' = q)
    (hβ' : β' = r ∨ β' = s) (hαα' : α ≠ α') (hββ' : β ≠ β')
    (hfree : WipNormal73z2.C73.FreePair net.val.toZ α β α' β')
    {j1 j2 : Fin 7} (hs1 : net.val.toZ.s j1 ≠ 0) (hs2 : net.val.toZ.s j2 ≠ 0)
    (he1 : fhat net.val.toZ j1 α' = fhat net.val.toZ j2 α')
    (he2 : fhat net.val.toZ j1 β' = fhat net.val.toZ j2 β')
    (hne : fhat net.val.toZ j1 ≠ fhat net.val.toZ j2) :
    CorrZero73 net c := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hpr, hps, hqr, hqs, -, -, -⟩ := hR'
  have hαβ : α ≠ β := cross_ne hpr hps hqr hqs hα hβ
  have hαβ' : α ≠ β' := cross_ne hpr hps hqr hqs hα hβ'
  have hα'β : α' ≠ β := cross_ne hpr hps hqr hqs hα' hβ
  have hα'β' : α' ≠ β' := cross_ne hpr hps hqr hqs hα' hβ'
  have hsa : net.val.toZ.s a ≠ 0 := by
    rcases hsg with ⟨h, -, -⟩ | ⟨h, -, -⟩
    · exact h.ne'
    · exact h.ne
  have hsb : net.val.toZ.s b ≠ 0 := by
    rcases hsg with ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact h.ne'
    · exact h.ne
  have hrep : ∀ j, net.val.toZ.s j ≠ 0 → ∃ t : ℝ,
      fhat net.val.toZ j = fhat net.val.toZ a + t • (fhat net.val.toZ b - fhat net.val.toZ a) := by
    intro j hj
    rcases hcov j hj with h | h | h <;> rw [h]
    · exact ⟨0, by rw [zero_smul, add_zero]⟩
    · exact ⟨1, by rw [one_smul, add_sub_cancel'_right]⟩
    · obtain ⟨θ1, θ2, -, -, hθ, he⟩ := hk
      refine ⟨θ2, ?_⟩
      rw [← he]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [show θ1 = 1 - θ2 by linarith]
      ring
  obtain ⟨t1, ht1⟩ := hrep j1 hs1
  obtain ⟨t2, ht2⟩ := hrep j2 hs2
  have ht : t1 ≠ t2 := fun h => hne (by rw [ht1, ht2, h])
  have hw : ∀ i, fhat net.val.toZ j1 i - fhat net.val.toZ j2 i =
      (t1 - t2) * (fhat net.val.toZ b i - fhat net.val.toZ a i) := by
    intro i
    rw [ht1, ht2]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hzero : ∀ i, fhat net.val.toZ j1 i = fhat net.val.toZ j2 i →
      fhat net.val.toZ b i - fhat net.val.toZ a i = 0 := by
    intro i he
    have h := hw i
    rw [he, sub_self] at h
    rcases mul_eq_zero.1 h.symm with h' | h'
    · exact absurd (sub_eq_zero.1 h') ht
    · exact h'
  have hwα' := hzero α' he1
  have hwβ' := hzero β' he2
  have hsum0 : (fhat net.val.toZ b α - fhat net.val.toZ a α) +
      (fhat net.val.toZ b β - fhat net.val.toZ a β) = 0 := by
    have h1 := sum_fhat net.val.toZ a hsa
    have h2 := sum_fhat net.val.toZ b hsb
    rw [sum4 α β α' β' hαβ hαα' hαβ' hα'β.symm hββ' hα'β'] at h1 h2
    linarith
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = fhat net.val.toZ b α - fhat net.val.toZ a α :=
    ⟨_, rfl⟩
  have hlam0 : lam ≠ 0 := by
    intro h0
    apply hne
    have hw0 : fhat net.val.toZ b - fhat net.val.toZ a = 0 := by
      funext i
      show fhat net.val.toZ b i - fhat net.val.toZ a i = 0
      rcases cover4 α β α' β' hαβ hαα' hαβ' hα'β.symm hββ' hα'β' i with h | h | h | h <;> rw [h]
      · linarith
      · linarith
      · exact hwα'
      · exact hwβ'
    rw [ht1, ht2, hw0, smul_zero, smul_zero]
  have hdiff : fhat net.val.toZ b = fhat net.val.toZ a + lam • (unitVec α - unitVec β) := by
    funext i
    rw [dvec_apply]
    rcases cover4 α β α' β' hαβ hαα' hαβ' hα'β.symm hββ' hα'β' i with h | h | h | h <;> rw [h]
    · rw [if_pos rfl, if_neg hαβ]
      linarith
    · rw [if_neg hαβ.symm, if_pos rfl]
      linarith
    · rw [if_neg hαα'.symm, if_neg hα'β]
      linarith
    · rw [if_neg hαβ'.symm, if_neg hββ'.symm]
      linarith
  rcases lt_or_gt_of_ne hlam0 with hneg | hpos
  · -- swap `a` and `b`
    refine z4_link_core hR hnp hns hab.symm hbk hak ?_ ?_ ?_ (segFacets_symm hSeg) hα hβ hα' hβ'
      hαα' hββ' hfree (lam := -lam) (by linarith) ?_
    · rcases hsg with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h2, h1, h3⟩
      · exact Or.inr ⟨h2, h1, h3⟩
    · intro j hj
      rcases hcov j hj with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rw [segment_symm]
      exact hk
    · funext i
      have h := congrFun hdiff i
      rw [dvec_apply] at h ⊢
      linear_combination (-1 : ℝ) * h
  · exact z4_link_core hR hnp hns hab hak hbk hsg hcov hk hSeg hα hβ hα' hβ' hαα' hββ' hfree hpos
      hdiff

/-! ## The step theorem -/

/-- **`z = 4` without star roots** (step `a5a`): `Ω_c` vanishes on every class. -/
theorem z4_nonstar (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 4) (hns : ¬ Star4 net.val.toZ p q r s) : CorrZero73 net c := by
  obtain ⟨a, b, k, hab, hak, hbk, hsg, hcov, hk, hSeg⟩ := z4_facets net hz
  by_cases hlink : ∀ (a b c' d' : Fin 4) (j k : Fin 7), (a = p ∨ a = q) → (b = r ∨ b = s) →
      a ≠ b → a ≠ c' → a ≠ d' → b ≠ c' → b ≠ d' → c' ≠ d' →
      WipNormal73z2.C73.FreePair net.val.toZ a b c' d' → net.val.toZ.s j ≠ 0 →
      net.val.toZ.s k ≠ 0 → fhat net.val.toZ j c' = fhat net.val.toZ k c' →
      fhat net.val.toZ j d' = fhat net.val.toZ k d' → fhat net.val.toZ j = fhat net.val.toZ k
  · exact nolink73 hR hnp (cover_z4 hR hnp hz hns) hlink
  push_neg at hlink
  obtain ⟨α, β, c0, d0, j1, j2, hα, hβ, -, hαc, hαd, hβc, hβd, hcd, hfree, hs1, hs2, he1, he2,
    hne⟩ := hlink
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  rcases compl_split hpq hpr hps hqr hqs hrs hα hβ hαc hαd hβc hβd hcd with
    ⟨hc0, hd0⟩ | ⟨hd0, hc0⟩
  · exact z4_link hR hnp hns hab hak hbk hsg hcov hk hSeg hα hβ hc0 hd0 hαc hβd hfree hs1 hs2
      he1 he2 hne
  · exact z4_link hR hnp hns hab hak hbk hsg hcov hk hSeg hα hβ hd0 hc0 hαd hβc
      (freePair_swap34.1 hfree) hs1 hs2 he2 he1 hne

/-! ## Test: `ex4` -/

/-- **Test (nonvacuity).** The hypotheses of `z4_nonstar` hold for `ex4` with the role tuple
`0 1 2 | 0 1 2 3`. -/
theorem ex4_z4_nonstar : CorrZero73 ex4Fiber 2 :=
  z4_nonstar ex4Fiber ex4_roles73 ex4v_noProp ex4_z4 ex4_frame_test.2.2.2.2.1

end MaxCaterpillar.Fiber.WipRelay73

#print axioms MaxCaterpillar.Fiber.WipRelay73.z4_nonstar
#print axioms MaxCaterpillar.Fiber.WipRelay73.ex4_z4_nonstar
