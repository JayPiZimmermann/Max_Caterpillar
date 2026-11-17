import research.sN.wip_counts.normal73z2.Kink
import research.sN.wip_counts.normal73z2.Comb

/-! # All class weights of the correction term vanish

`cw nt k u` is the total weight `Σ W_kj |s_j|` of the nonzero-sum rows whose normalized form
is `u`; `supp nt k` is the set of normalized forms with nonzero class weight. Fiber
cancellation on the four cross tie cones gives the partner property (`partner_of_fiber`); with
at most five nonzero-sum rows, two of them inner, the finite lemma `comb_empty` shows that the
support is empty (`classes_vanish`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipNormal73z2

open BigOperators Classical MaxCaterpillar.Frontier

variable {h₁ : ℕ}

/-- The class weight of the normalized form `u` in neuron `k`. -/
noncomputable def cw (nt : ZNet 4 h₁ 3) (k : Fin 3) (u : Point 4) : ℝ :=
  ∑ j in Finset.univ.filter (fun j => nt.s j ≠ 0 ∧ fhat nt j = u), nt.W k j * |nt.s j|

/-- The normalized forms with nonzero class weight. -/
noncomputable def supp (nt : ZNet 4 h₁ 3) (k : Fin 3) : Finset (Point 4) :=
  (Finset.univ.filter (fun j => nt.s j ≠ 0 ∧ cw nt k (fhat nt j) ≠ 0)).image (fhat nt)

lemma partner_of_fiber (nt : ZNet 4 h₁ 3) (k : Fin 3) (c' d' : Fin 4)
    (hF : ∀ v : Point 4, (v c' < 0 ∨ v d' < 0) →
      ∑ j in Finset.univ.filter (InFib nt v c' d'), nt.W k j * |nt.s j| = 0)
    (u : Point 4) (hu : u ∈ supp nt k) : Partner (supp nt k) u c' d' := by
  intro hneg
  by_contra hno
  push_neg at hno
  obtain ⟨j0, hj0, hj0u⟩ := Finset.mem_image.1 hu
  obtain ⟨hs0, hcw0⟩ := (Finset.mem_filter.1 hj0).2
  have hF' := hF u hneg
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => fhat nt j = u)] at hF'
  have e1 : (Finset.univ.filter (InFib nt u c' d')).filter (fun j => fhat nt j = u) =
      Finset.univ.filter (fun j => nt.s j ≠ 0 ∧ fhat nt j = u) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun j _ => ?_
    constructor
    · rintro ⟨⟨hs, -, -⟩, he⟩
      exact ⟨hs, he⟩
    · rintro ⟨hs, he⟩
      exact ⟨⟨hs, by rw [he], by rw [he]⟩, he⟩
  rw [e1] at hF'
  set T := (Finset.univ.filter (InFib nt u c' d')).filter (fun j => ¬ fhat nt j = u) with hT
  have e2 : ∑ j in T, nt.W k j * |nt.s j| = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := T.image (fhat nt))
      (fun j hj => Finset.mem_image_of_mem _ hj)]
    refine Finset.sum_eq_zero fun w hw => ?_
    obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.1 hw
    rw [hT, Finset.mem_filter, Finset.mem_filter] at hj1
    obtain ⟨⟨-, hs1, hc1, hd1⟩, hne1⟩ := hj1
    have e3 : T.filter (fun j => fhat nt j = fhat nt j1) =
        Finset.univ.filter (fun j => nt.s j ≠ 0 ∧ fhat nt j = fhat nt j1) := by
      rw [hT, Finset.filter_filter, Finset.filter_filter]
      refine Finset.filter_congr fun j _ => ?_
      constructor
      · rintro ⟨⟨hs, -, -⟩, -, he⟩
        exact ⟨hs, he⟩
      · rintro ⟨hs, he⟩
        exact ⟨⟨hs, by rw [he, hc1], by rw [he, hd1]⟩, by rw [he]; exact hne1, he⟩
    rw [e3]
    by_contra hcw
    have hmem : fhat nt j1 ∈ supp nt k :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs1, hcw⟩)
    exact hno _ hmem hne1 hc1 hd1
  rw [e2, add_zero] at hF'
  apply hcw0
  rw [hj0u]
  exact hF'

/-- **All class weights vanish.** -/
theorem classes_vanish (nt : ZNet 4 h₁ 3) (k : Fin 3) (p q r s : Fin 4) (hpq : p ≠ q)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hFpr : ∀ v : Point 4, (v p < 0 ∨ v r < 0) →
      ∑ j in Finset.univ.filter (InFib nt v p r), nt.W k j * |nt.s j| = 0)
    (hFps : ∀ v : Point 4, (v p < 0 ∨ v s < 0) →
      ∑ j in Finset.univ.filter (InFib nt v p s), nt.W k j * |nt.s j| = 0)
    (hFqr : ∀ v : Point 4, (v q < 0 ∨ v r < 0) →
      ∑ j in Finset.univ.filter (InFib nt v q r), nt.W k j * |nt.s j| = 0)
    (hFqs : ∀ v : Point 4, (v q < 0 ∨ v s < 0) →
      ∑ j in Finset.univ.filter (InFib nt v q s), nt.W k j * |nt.s j| = 0)
    (hcard : (Finset.univ.filter fun j => nt.s j ≠ 0).card ≤ 5)
    (ia ib : Fin h₁) (hab : ia ≠ ib) (hsa : nt.s ia ≠ 0) (hsb : nt.s ib ≠ 0)
    (hia : nt.A ia p = 0 ∧ nt.A ia r = 0) (hib : nt.A ib p = 0 ∧ nt.A ib r = 0) :
    ∀ j, nt.s j ≠ 0 → cw nt k (fhat nt j) = 0 := by
  have hcov := R1S73.cover4 p q r s hpq hpr hps hqr hqs hrs
  have hS : supp nt k = ∅ := by
    refine comb_empty p q r s hpq hpr hps hqr hqs hrs hcov (supp nt k) ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu
      have := sum_fhat nt j (Finset.mem_filter.1 hj).2.1
      rw [R1S73.sum4 p q r s hpq hpr hps hqr hqs hrs] at this
      exact this
    · intro u hu
      exact ⟨partner_of_fiber nt k p r hFpr u hu, partner_of_fiber nt k p s hFps u hu,
        partner_of_fiber nt k q r hFqr u hu, partner_of_fiber nt k q s hFqs u hu⟩
    · refine le_trans Finset.card_image_le (le_trans (Finset.card_le_of_subset ?_) hcard)
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, hj.2.1⟩
    · have hsub : (supp nt k).filter (fun v => ¬ (v p = 0 ∧ v r = 0)) ⊆
          ((Finset.univ.filter fun j => nt.s j ≠ 0) \ {ia, ib}).image (fhat nt) := by
        intro u hu
        rw [Finset.mem_filter] at hu
        obtain ⟨hu1, hout⟩ := hu
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu1
        refine Finset.mem_image_of_mem _ ?_
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.1⟩, ?_⟩
        rintro (rfl | rfl)
        · exact hout ⟨by simp [fhat, hia.1], by simp [fhat, hia.2]⟩
        · exact hout ⟨by simp [fhat, hib.1], by simp [fhat, hib.2]⟩
      refine le_trans (Finset.card_le_of_subset hsub) (le_trans Finset.card_image_le ?_)
      have h2 : ({ia, ib} : Finset (Fin h₁)) ⊆ Finset.univ.filter fun j => nt.s j ≠ 0 := by
        intro j hj
        rw [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [Finset.mem_filter]
        rcases hj with rfl | rfl
        · exact ⟨Finset.mem_univ _, hsa⟩
        · exact ⟨Finset.mem_univ _, hsb⟩
      rw [Finset.card_sdiff h2, Finset.card_doubleton hab]
      exact Nat.sub_le_sub_right hcard 2
  intro j hj
  by_contra hcw
  have hmem : fhat nt j ∈ supp nt k :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, hcw⟩)
  rw [hS] at hmem
  exact Finset.not_mem_empty _ hmem

end MaxCaterpillar.Fiber.WipNormal73z2
