import MaxCaterpillar.Frontier.FirstWidth
import MaxCaterpillar.Frontier.FirstWidthN
import research.sN.first_nine.Defs

/-!
# First hidden width nine for `max₅`: the network-level assembly

This file reduces the statement

> every two-hidden-layer ReLU network computing the maximum of five numbers has first
> hidden width at least nine

to the three component statements of `research.sN.first_nine.Defs`:
`SixRowsClassification`, `CoverCardGeFive` and `BowtieRectangle`.  They are *hypotheses*
here; nothing about them is proved or assumed in this file.

Notation: `s j` is the coordinate sum of the first-layer row `A j`, and
`J+ = {s > 0}`, `J- = {s < 0}`, `J0 = {s = 0}`.

* `zrows net`: the rows `A j`, `j ∈ J0`, indexed by the subtype `{j // net.s j = 0}`.
* `coverFour_zrows`: C4 for the `J0` rows (from `ZNet.cover4`).
* `coverThree_zrows`: C3 for the `J0` rows.  At a generic point `q` that vanishes on a
  three-element set `T` and is `≤ -1` elsewhere, a `J0` row that is nonzero and whose
  support is not inside `T` does not vanish; if no nonzero `J0` row had support inside `T`,
  the tail `ZNet.rest` would be a one-hidden-layer function near `q`, hence locally odd-linear,
  contradicting `not_locOddLin_max`.
* `rest_eq_of_single`: `ZNet.max_eq_of_single` for the tail `ZNet.rest` alone, so that it also
  applies to `net.negIn`.
* `seven_le_of_tail`: if `max₅ x = ell·x + Σₖ dₖ pick(Tₖ, Wₖ·ρ(x), σ(Wₖ·ρ(x)))` then `|J0| ≥ 7`:
  otherwise `SixRowsClassification` makes the `J0` rows a bowtie and the identity, restricted
  to the points `(0, u, v, s, t)` in the bowtie labelling, contradicts `BowtieRectangle`.
* `seven_le_of_single_pos`, `seven_le_of_single_neg`: `|J+| = 1` or `|J-| = 1` forces `|J0| ≥ 7`.
* `ZNet.first_width_ge_nine_of`, `first_width_ge_nine_of`: the conclusion `9 ≤ h₁`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Frontier.FirstNine

open BigOperators

variable {N h₁ h₂ : ℕ}

/-! ## Small general facts -/

lemma lin_unitVec_left (i : Fin N) (x : Point N) : lin (unitVec i) x = x i := by
  simp [lin, unitVec]

lemma lin_unitVec_sub (a b : Fin N) (x : Point N) :
    lin (unitVec a - unitVec b) x = x a - x b := by
  rw [← lin_unitVec_left a x, ← lin_unitVec_left b x]
  simp only [lin, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- The three sign classes of a real family partition the index set. -/
lemma card_filter_three {ι : Type*} [Fintype ι] (s : ι → ℝ) :
    (Finset.univ.filter fun j => 0 < s j).card + (Finset.univ.filter fun j => s j < 0).card +
      (Finset.univ.filter fun j => s j = 0).card = Fintype.card ι := by
  classical
  have h1 := card_filter_split' s
  have h2 : (Finset.univ.filter fun j => s j ≤ 0) =
      (Finset.univ.filter fun j => s j < 0) ∪ (Finset.univ.filter fun j => s j = 0) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact le_iff_lt_or_eq
  have h3 : Disjoint (Finset.univ.filter fun j => s j < 0)
      (Finset.univ.filter fun j => s j = 0) := by
    rw [Finset.disjoint_filter]
    intro j _ hlt heq
    exact hlt.ne heq
  rw [h2, Finset.card_disjoint_union h3, ← add_assoc] at h1
  exact h1

/-! ## The tail identity with a single row of positive coordinate sum -/

/-- With a single row `p` in `J+`, the tail reads `rest x = κ (Aₚ·x) + Ψ(ρ(x))`.  This is
`ZNet.max_eq_of_single` without the hypothesis that the network computes the maximum, so
that it can also be used for `net.negIn`. -/
lemma rest_eq_of_single (net : ZNet N h₁ h₂) (p : Fin h₁) (hsp : 0 < net.s p)
    (hp : ∀ j, 0 < net.s j → j = p) (x : Point N) :
    net.rest x = (∑ k, net.d k * pick (net.Tp k) (net.W k p) 0) * lin (net.A p) x +
      net.Psi (net.rho x) := by
  have hG : ∀ k x, net.Gp k x = net.W k p * lin (net.A p) x + ∑ j, net.W k j * net.rho x j := by
    intro k x
    have : ∀ j, net.W k j * pick (net.s j) (lin (net.A j) x) (relu (lin (net.A j) x)) =
        (if p = j then net.W k p * lin (net.A p) x else 0) + net.W k j * net.rho x j := by
      intro j
      by_cases hj : p = j
      · subst hj; simp [pick, ZNet.rho, hsp, hsp.ne']
      · have hj' : ¬ 0 < net.s j := fun h' => hj (hp j h').symm
        rw [if_neg hj]
        unfold pick ZNet.rho
        rw [if_neg hj']
        by_cases hs : net.s j < 0
        · rw [if_pos hs, if_neg (ne_of_lt hs)]; ring
        · have : net.s j = 0 := le_antisymm (not_lt.1 hj') (not_lt.1 hs)
          rw [if_neg hs, if_pos this]; ring
    rw [ZNet.Gp, Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib,
      Finset.sum_ite_eq]
    simp
  have hT : ∀ k, net.Tp k = net.W k p * net.s p := by
    intro k
    rw [ZNet.Tp, Finset.sum_eq_single p (fun j _ hj => by
      have hj' : ¬ 0 < net.s j := fun h' => hj (hp j h')
      simp [pick, hj']) (by simp)]
    simp [pick, hsp]
  rw [ZNet.rest, ZNet.Psi, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hG]
  unfold pick
  split_ifs with h1 h2
  · ring
  · ring
  · have hW : net.W k p = 0 := by
      have : net.W k p * net.s p = 0 := by rw [← hT]; linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact h'
      · exact absurd h' hsp.ne'
    rw [hW, zero_mul, zero_add]
    ring

/-- The `J0` features of `net.negIn` at `-x` are the `J0` features of `net` at `x`. -/
lemma negIn_rho (net : ZNet N h₁ h₂) (x : Point N) : net.negIn.rho (-x) = net.rho x := by
  funext j
  have hs : net.negIn.s j = 0 ↔ net.s j = 0 := by rw [net.negIn_s, neg_eq_zero]
  have hl : lin (net.negIn.A j) (-x) = lin (net.A j) x := by
    show lin (-net.A j) (-x) = _
    rw [lin_neg_left, lin_neg_right, neg_neg]
  unfold ZNet.rho
  by_cases h0 : net.s j = 0
  · rw [if_pos h0, if_pos (hs.2 h0), hl]
  · rw [if_neg h0, if_neg fun h' => h0 (hs.1 h')]

/-! ## The translation-invariant rows and the conditions C3, C4 -/

/-- The translation-invariant first-layer rows: `A j` for `s j = 0`. -/
abbrev zrows (net : ZNet 5 h₁ h₂) (j : {j : Fin h₁ // net.s j = 0}) : Point 5 := net.A j

lemma zrows_sum (net : ZNet 5 h₁ h₂) (j : {j : Fin h₁ // net.s j = 0}) :
    ∑ i, zrows net j i = 0 := j.2

/-- **C4** for the translation-invariant rows of a network computing `max₅`. -/
theorem coverFour_zrows (net : ZNet 5 h₁ h₂) (h : ∀ x, net.eval x = Maximum 5 x) :
    CoverFour (zrows net) := by
  intro I hI a haI
  obtain ⟨j, hj, ha, hsub, -⟩ := net.cover4 h I hI a haI
  have hs : net.s j = 0 := by simpa using hj
  exact ⟨⟨j, hs⟩, ha, hsub⟩

/-- **C3** for the translation-invariant rows of a network computing `max₅`: every
three-element coordinate set contains the support of a nonzero translation-invariant row. -/
theorem coverThree_zrows (net : ZNet 5 h₁ h₂) (h : ∀ x, net.eval x = Maximum 5 x) :
    CoverThree (zrows net) := by
  intro T hT
  by_contra hc
  push_neg at hc
  obtain ⟨q, hq0, hq1, hgen⟩ := exists_generic_point net.A T
  -- every translation-invariant row is zero or does not vanish at `q`
  have hrow : ∀ j, net.s j = 0 → net.A j = 0 ∨ lin (net.A j) q ≠ 0 := by
    intro j hj
    by_cases hA : net.A j = 0
    · exact Or.inl hA
    · refine Or.inr fun hlin => hc ⟨j, hj⟩ hA fun i hi => ?_
      by_contra hiT
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi (hgen j hlin i hiT)
  -- every first-layer term of the tail is affine near `q`
  have hterm : ∀ j, LocAff
      (fun x => pick (net.s j) (lin (net.A j) x) (relu (lin (net.A j) x))) q := by
    intro j
    rcases lt_trichotomy (net.s j) 0 with hs | hs | hs
    · exact (locAff_const 0 q).congr fun x => by simp [pick, hs, not_lt.2 hs.le]
    · rcases hrow j hs with hA | hne
      · exact (locAff_const 0 q).congr fun x => by simp [pick, hs, hA, lin_zero_left, relu]
      · exact ((locAff_lin (net.A j) q).reluComp hne).congr fun x => by simp [pick, hs]
    · exact (locAff_lin (net.A j) q).congr fun x => by simp [pick, hs]
  have hG : ∀ k, LocAff (net.Gp k) q := fun k =>
    show LocAff (fun x => ∑ j, net.W k j *
      pick (net.s j) (lin (net.A j) x) (relu (lin (net.A j) x))) q from
      LocAff.sum _ fun j _ => (hterm j).const_mul _
  -- hence the tail is locally odd-linear at `q`
  have hrest : LocOddLin
      (fun x => ∑ k, net.d k * pick (net.Tp k) (net.Gp k x) (relu (net.Gp k x))) q := by
    refine LocOddLin.sum _ fun k _ => ?_
    rcases lt_trichotomy (net.Tp k) 0 with hT | hT | hT
    · exact (locOddLin_const 0 q).congr fun x => by simp [pick, hT, not_lt.2 hT.le]
    · simp only [pick, hT, lt_irrefl, if_false]
      exact (hG k).relu_locOddLin.const_mul _
    · simp only [pick, if_pos hT]
      exact (hG k).locOddLin.const_mul _
  have hloc : LocOddLin (Maximum 5) q :=
    hrest.congr fun x => ((net.max_plus h).2 x).symm
  exact not_locOddLin_max q T (by rw [hT]) hq0 hq1 hloc

/-! ## The bowtie restriction -/

/-- For an injective labelling `i` of the coordinates, the point with coordinates
`(0, u, v, s, t)` at `(i 0, i 1, i 2, i 3, i 4)` has maximum `max(0, u, v, s, t)`, vanishes at
the anchor `i 0`, and its bowtie rows have the ReLU features `bowtieFeat u v s t`. -/
lemma bowtie_point (i : Fin 5 → Fin 5) (hi : Function.Injective i) (u v s t : ℝ) :
    ∃ x : Point 5, Maximum 5 x = max 0 (max (max u v) (max s t)) ∧
      lin (unitVec (i 0)) x = 0 ∧
      ∀ m, relu (lin (bowtieShape i m) x) = bowtieFeat u v s t m := by
  let e : Fin 5 ≃ Fin 5 := Equiv.ofBijective i ⟨hi, Finite.injective_iff_surjective.1 hi⟩
  let y : Fin 5 → ℝ := ![0, u, v, s, t]
  let x : Point 5 := fun k => y (e.symm k)
  have hx : ∀ m, x (i m) = y m := fun m => by
    show y (e.symm (e m)) = y m
    rw [Equiv.symm_apply_apply]
  have h0 : x (i 0) = 0 := hx 0
  have h1 : x (i 1) = u := hx 1
  have h2 : x (i 2) = v := hx 2
  have h3 : x (i 3) = s := hx 3
  have h4 : x (i 4) = t := hx 4
  refine ⟨x, le_antisymm ?_ ?_, ?_, ?_⟩
  · rw [Maximum_le_iff]
    intro k
    obtain ⟨m, rfl⟩ := e.surjective k
    show x (i m) ≤ _
    fin_cases m
    · exact h0.le.trans (le_max_left _ _)
    · exact h1.le.trans (le_max_of_le_right (le_max_of_le_left (le_max_left _ _)))
    · exact h2.le.trans (le_max_of_le_right (le_max_of_le_left (le_max_right _ _)))
    · exact h3.le.trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    · exact h4.le.trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  · refine max_le ?_ (max_le (max_le ?_ ?_) (max_le ?_ ?_))
    · exact h0.ge.trans (le_Maximum x (i 0))
    · exact h1.ge.trans (le_Maximum x (i 1))
    · exact h2.ge.trans (le_Maximum x (i 2))
    · exact h3.ge.trans (le_Maximum x (i 3))
    · exact h4.ge.trans (le_Maximum x (i 4))
  · rw [lin_unitVec_left, h0]
  · intro m
    fin_cases m
    · show relu (lin (unitVec (i 1) - unitVec (i 0)) x) = relu u
      rw [lin_unitVec_sub, h1, h0, sub_zero]
    · show relu (lin (unitVec (i 2) - unitVec (i 0)) x) = relu v
      rw [lin_unitVec_sub, h2, h0, sub_zero]
    · show relu (lin (unitVec (i 3) - unitVec (i 0)) x) = relu s
      rw [lin_unitVec_sub, h3, h0, sub_zero]
    · show relu (lin (unitVec (i 4) - unitVec (i 0)) x) = relu t
      rw [lin_unitVec_sub, h4, h0, sub_zero]
    · show relu (lin (unitVec (i 1) - unitVec (i 2)) x) = relu (u - v)
      rw [lin_unitVec_sub, h1, h2]
    · show relu (lin (unitVec (i 3) - unitVec (i 4)) x) = relu (s - t)
      rw [lin_unitVec_sub, h3, h4]

/-- A second-hidden-layer input, written through an enumeration `jj` of the
translation-invariant rows. -/
lemma sum_rho_eq {κ : Type*} [Fintype κ] (net : ZNet N h₁ h₂) (w : Fin h₁ → ℝ) (x : Point N)
    (jj : κ → {j : Fin h₁ // net.s j = 0}) (hjj : Function.Bijective jj) :
    ∑ j, w j * net.rho x j = ∑ m, w (jj m) * relu (lin (net.A (jj m)) x) := by
  have e1 : ∑ m, w (jj m) * relu (lin (net.A (jj m)) x) =
      ∑ j : {j : Fin h₁ // net.s j = 0}, w j * relu (lin (net.A j) x) :=
    hjj.sum_comp (fun j : {j : Fin h₁ // net.s j = 0} => w j * relu (lin (net.A j) x))
  have e2 : ∑ j in Finset.univ.filter (fun j => net.s j = 0), w j * relu (lin (net.A j) x) =
      ∑ j : {j : Fin h₁ // net.s j = 0}, w j * relu (lin (net.A j) x) :=
    Finset.sum_subtype _ (fun j => by simp) _
  rw [e1, ← e2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold ZNet.rho
  split_ifs <;> simp

/-- Splitting `Σₖ dₖ pick(Tₖ, Sₖ, σ(Sₖ))` with `Sₖ = Σₘ Wₖₘ cₘ fₘ` into a linear form in the
features `f` plus a signed sum of ReLUs of linear forms in `f`. -/
lemma psi_split {κ : Type*} [Fintype κ] (T d : κ → ℝ) (W : κ → Fin 6 → ℝ) (c f : Fin 6 → ℝ) :
    ∑ k, d k * pick (T k) (∑ m, W k m * (c m * f m)) (relu (∑ m, W k m * (c m * f m))) =
      (∑ m, (∑ k, if 0 < T k then d k * (W k m * c m) else 0) * f m) +
        ∑ k, (if T k = 0 then d k else 0) * relu (∑ m, W k m * c m * f m) := by
  have hS : ∀ k, ∑ m, W k m * (c m * f m) = ∑ m, W k m * c m * f m := fun k =>
    Finset.sum_congr rfl fun m _ => (mul_assoc _ _ _).symm
  have h1 : ∀ k, d k * pick (T k) (∑ m, W k m * (c m * f m))
        (relu (∑ m, W k m * (c m * f m))) =
      (∑ m, (if 0 < T k then d k * (W k m * c m) else 0) * f m) +
        (if T k = 0 then d k else 0) * relu (∑ m, W k m * c m * f m) := by
    intro k
    rw [hS k]
    unfold pick
    rcases lt_trichotomy (T k) 0 with hT | hT | hT
    · rw [if_neg (not_lt.2 hT.le), if_pos hT, if_neg hT.ne]
      simp [not_lt.2 hT.le]
    · rw [hT]; simp
    · rw [if_pos hT, if_neg hT.ne']
      simp only [if_pos hT, zero_mul, add_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]

/-! ## Seven translation-invariant rows next to a singleton sign class -/

/-- If `max₅ x = ell·x + Σₖ dₖ pick(Tₖ, Wₖ·ρ(x), σ(Wₖ·ρ(x)))`, where `ρ(x)` collects the
ReLU features of the translation-invariant rows, then there are at least seven such rows. -/
theorem seven_le_of_tail (hCT : SixRowsClassification) (hRect : BowtieRectangle)
    (net : ZNet 5 h₁ h₂) (hC3 : CoverThree (zrows net)) (hC4 : CoverFour (zrows net))
    (ell : Point 5) (T : Fin h₂ → ℝ)
    (hmax : ∀ x, Maximum 5 x = lin ell x + ∑ k, net.d k *
      pick (T k) (∑ j, net.W k j * net.rho x j) (relu (∑ j, net.W k j * net.rho x j))) :
    7 ≤ Fintype.card {j : Fin h₁ // net.s j = 0} := by
  by_contra hlt
  have hcard : Fintype.card {j : Fin h₁ // net.s j = 0} ≤ 6 := by omega
  have hF : Factors (zrows net) ell := by
    intro x x' hxx
    have hρ : net.rho x = net.rho x' := by
      funext j
      unfold ZNet.rho
      split_ifs with hj
      · exact hxx ⟨j, hj⟩
      · rfl
    rw [hmax x, hmax x', hρ]; ring
  obtain ⟨i, jj, c, hi, hjj, hc, hell, hr⟩ :=
    hCT _ (zrows net) ell hcard (zrows_sum net) hC3 hC4 hF
  refine hRect (Fin h₂)
    (fun m => ∑ k, if 0 < T k then net.d k * (net.W k (jj m) * c m) else 0)
    (fun k => if T k = 0 then net.d k else 0) (fun k m => net.W k (jj m) * c m)
    fun u v s t => ?_
  obtain ⟨x, hmaxx, hlin0, hshape⟩ := bowtie_point i hi u v s t
  have hfeat : ∀ m, relu (lin (net.A (jj m)) x) = c m * bowtieFeat u v s t m := by
    intro m
    rw [show net.A (jj m) = c m • bowtieShape i m from hr m, lin_smul_left,
      relu_mul_pos (hc m), hshape]
  rw [← hmaxx, hmax x, hell, hlin0, zero_add]
  simp only [sum_rho_eq net _ x jj hjj, hfeat]
  exact psi_split T net.d (fun k m => net.W k (jj m)) c (bowtieFeat u v s t)

/-- **Singleton on the positive side.** Exactly one row with `s > 0` forces at least seven
translation-invariant rows. -/
theorem seven_le_of_single_pos (hCT : SixRowsClassification) (hRect : BowtieRectangle)
    (net : ZNet 5 h₁ h₂) (h : ∀ x, net.eval x = Maximum 5 x)
    (hC3 : CoverThree (zrows net)) (hC4 : CoverFour (zrows net))
    (hp1 : (Finset.univ.filter fun j => 0 < net.s j).card = 1) :
    7 ≤ Fintype.card {j : Fin h₁ // net.s j = 0} := by
  obtain ⟨p, hpset⟩ := Finset.card_eq_one.1 hp1
  have hsp : 0 < net.s p := by
    have : p ∈ Finset.univ.filter fun j => 0 < net.s j := by rw [hpset]; simp
    simpa using this
  have hp : ∀ j, 0 < net.s j → j = p := fun j hj => by
    have : j ∈ Finset.univ.filter fun j => 0 < net.s j := by simp [hj]
    rw [hpset] at this; simpa using this
  refine seven_le_of_tail hCT hRect net hC3 hC4
    ((∑ k, net.d k * pick (net.Tp k) (net.W k p) 0) • net.A p) net.Tp fun x => ?_
  rw [(net.max_plus h).2 x, rest_eq_of_single net p hsp hp x, lin_smul_left]
  rfl

/-- **Singleton on the negative side.** Exactly one row with `s < 0` forces at least seven
translation-invariant rows. -/
theorem seven_le_of_single_neg (hCT : SixRowsClassification) (hRect : BowtieRectangle)
    (net : ZNet 5 h₁ h₂) (h : ∀ x, net.eval x = Maximum 5 x)
    (hC3 : CoverThree (zrows net)) (hC4 : CoverFour (zrows net))
    (hn1 : (Finset.univ.filter fun j => net.s j < 0).card = 1) :
    7 ≤ Fintype.card {j : Fin h₁ // net.s j = 0} := by
  obtain ⟨p, hpset⟩ := Finset.card_eq_one.1 hn1
  have hsp : net.s p < 0 := by
    have : p ∈ Finset.univ.filter fun j => net.s j < 0 := by rw [hpset]; simp
    simpa using this
  have hp : ∀ j, net.s j < 0 → j = p := fun j hj => by
    have : j ∈ Finset.univ.filter fun j => net.s j < 0 := by simp [hj]
    rw [hpset] at this; simpa using this
  have hsp' : 0 < net.negIn.s p := by rw [net.negIn_s]; linarith
  have hp' : ∀ j, 0 < net.negIn.s j → j = p := fun j hj => by
    rw [net.negIn_s] at hj; exact hp j (by linarith)
  refine seven_le_of_tail hCT hRect net hC3 hC4
    ((∑ k, net.negIn.d k * pick (net.negIn.Tp k) (net.negIn.W k p) 0) • net.A p)
    net.negIn.Tp fun x => ?_
  rw [(net.max_minus h).2 x, rest_eq_of_single net.negIn p hsp' hp' (-x), negIn_rho,
    lin_smul_left]
  show _ * lin (-net.A p) (-x) + _ = _
  rw [lin_neg_left, lin_neg_right, neg_neg]
  rfl

/-! ## The first hidden width is at least nine -/

/-- **First width nine, bias-free form.** Assuming the three component statements, every
bias-free two-hidden-layer ReLU network computing `max₅` has first hidden width `≥ 9`. -/
theorem ZNet.first_width_ge_nine_of (hCT : SixRowsClassification) (hCov : CoverCardGeFive)
    (hRect : BowtieRectangle) {h₁ h₂ : ℕ} (net : ZNet 5 h₁ h₂)
    (h : ∀ x, net.eval x = Maximum 5 x) : 9 ≤ h₁ := by
  by_contra hlt
  rw [not_le] at hlt
  have hC3 := coverThree_zrows net h
  have hC4 := coverFour_zrows net h
  have h5 : 5 ≤ Fintype.card {j : Fin h₁ // net.s j = 0} :=
    hCov _ (zrows net) (zrows_sum net) hC3 hC4
  have h7p := seven_le_of_single_pos hCT hRect net h hC3 hC4
  have h7n := seven_le_of_single_neg hCT hRect net h hC3 hC4
  rw [Fintype.card_subtype] at h5 h7p h7n
  obtain ⟨jp, hjp⟩ := net.exists_pos h
  obtain ⟨jn, hjn⟩ := net.exists_neg h
  have a3 : 1 ≤ (Finset.univ.filter fun j => net.s j < 0).card :=
    Finset.card_pos.2 ⟨jn, by simp [hjn]⟩
  have a4 : 1 ≤ (Finset.univ.filter fun j => 0 < net.s j).card :=
    Finset.card_pos.2 ⟨jp, by simp [hjp]⟩
  have hsplit := card_filter_three net.s
  rw [Fintype.card_fin] at hsplit
  by_cases hp1 : (Finset.univ.filter fun j => 0 < net.s j).card = 1
  · have := h7p hp1; omega
  · by_cases hn1 : (Finset.univ.filter fun j => net.s j < 0).card = 1
    · have := h7n hn1; omega
    · omega

/-- **First width nine.** Assuming the three component statements, every ordinary
two-hidden-layer ReLU network (arbitrary real weights and biases) that computes the maximum
of five inputs on every real input has first hidden width `≥ 9`. -/
theorem first_width_ge_nine_of (hCT : SixRowsClassification) (hCov : CoverCardGeFive)
    (hRect : BowtieRectangle) {h₁ h₂ : ℕ} (net : Network 5 h₁ h₂)
    (h : ∀ x, net.eval x = Maximum 5 x) : 9 ≤ h₁ :=
  ZNet.first_width_ge_nine_of hCT hCov hRect net.toZ (net.toZ_eval_of_max h)

#check @ZNet.first_width_ge_nine_of
#check @first_width_ge_nine_of
#print axioms ZNet.first_width_ge_nine_of
#print axioms first_width_ge_nine_of

end MaxCaterpillar.Frontier.FirstNine
