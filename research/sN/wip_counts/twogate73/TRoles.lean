import research.sN.wip_counts.twogate73.Witness
import research.sN.wip_counts.relay73.Roles
import research.sN.wip_counts.relay73.Facets
import research.sN.wip_counts.relay73.Frame
import research.sN.wip_counts.z5.OG2
import Mathlib.Data.Polynomial.RingDivision

/-! # twogate73 / TRoles: the role package of the main case `|κ| = 1` and its linear part

Step `b2e_troles` of lane B.

* `TRoles net n m c p q r s`: roles `n, m, c` (`τ_n > 0 < d_n`, `β_m > 0 > d_m`, `τ_m = τ_c = 0`,
  `d_c > 0`), a matching `p q | r s`, the comparator `d_c Gp_c = max(x_p,x_q) - max(x_r,x_s)`
  and `d_n Gp_n + d_m σ(Gp_m) = max(x_r,x_s)` (the `+∞` identity with the comparator removed).
* `PairZ net p q`: two distinct proportional zero-sum rows whose `(p+q)`-coordinate sum is
  nonzero. `TwoPairs net`: two positive rows each sharing its class with a negative row.
* `troles_of_comparator`: the main-case data with `|κ| = 1` give `TRoles` for `p q | r s`
  (`κ = 1`) or `r s | p q` (`κ = -1`); `β_m > 0` from `C73.max4_7_3_roles` and
  `neg_neuron_unique`; the last clause from `σ(A - B) = max(A,B) - B`.
* `hinge_unique`: pairwise non-proportional nonzero hinges `σ(a_i·x)` and a linear function are
  linearly independent. Proof: restriction to a generic line (`exists_generic`, moment curve
  `(1, λ, λ², λ³)` and `Polynomial.finite_setOf_isRoot`) and the one-variable statement
  `hinge1` (second difference at a kink, distinct kinks).
* `not_pairZ_z3`: at `z = 3` the zero-sum rows are the two frame rows (`frame_core`) and one more
  row, so no proportional pair has nonzero `(p+q)`-sum.
* `troles_linear_part`: under `¬ PairZ`, restricting the comparator identity to a generic line
  `y + t(e_p + e_q)` kills every zero-sum hinge that varies along it (`hinge1`), so
  `d_c((L_c)_p + (L_c)_q) = 1` (`linPart_pq`), `L_c = Σ_{s_j>0} W_cj A_j`. The strata
  (`z3_crossing`, `z4_collinear`) leave two positive rows `j1, j2` (one positive row would give
  `L_c = 0` by `τ_c = 0`), and `L_c = W_{c j1} s_{j1} (fhat j2 - fhat j1)`.

`NoProp` is not used in `troles_linear_part` (kept from the step statement).

Tests (in `TRolesTest.lean`, receipt `Check_b2e.lean`): `tg_troles` (the two-gate witness `tg` satisfies `TRoles tgFiber 0 1 2 0 1 2 3`; there
`PairZ tgFiber 0 1` holds, rows `x₁ - x₃`, `x₃ - x₁`, `tg_pairZ`), `exo_troles`, `exo_noProp`,
`exo_linear_part` (`troles_linear_part` on `exoFiber w`, `0 ≤ w ≤ 1`, with explicit witnesses:
rows `x₁` and `v = w x₂ + (1-w) x₃`, `W_{c,3} s_3 = 1`, `(p+q)`-sum `1`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber

/-! ## Definitions (verbatim from the step text) -/

def TRoles (net : ExactFiber 4 7 3) (n m c : Fin 3) (p q r s : Fin 4) : Prop := n ≠ m ∧ n ≠ c ∧ m ≠ c ∧ 0 < net.val.toZ.Tp n ∧ 0 < net.val.w₃ n ∧ 0 < net.val.toZ.negIn.Tp m ∧ net.val.w₃ m < 0 ∧ net.val.toZ.Tp m = 0 ∧ net.val.toZ.Tp c = 0 ∧ 0 < net.val.w₃ c ∧ p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧ (∀ x, net.val.w₃ c * net.val.toZ.Gp c x = max (x p) (x q) - max (x r) (x s)) ∧ (∀ x, net.val.w₃ n * net.val.toZ.Gp n x + net.val.w₃ m * relu (net.val.toZ.Gp m x) = max (x r) (x s))

def PairZ (net : ExactFiber 4 7 3) (p q : Fin 4) : Prop := ∃ j j' : Fin 7, j ≠ j' ∧ net.val.toZ.s j = 0 ∧ net.val.toZ.s j' = 0 ∧ (∃ t : ℝ, ∀ i, net.val.toZ.A j' i = t * net.val.toZ.A j i) ∧ net.val.toZ.A j p + net.val.toZ.A j q ≠ 0

def TwoPairs (net : ExactFiber 4 7 3) : Prop := ∃ j1 j2 k1 k2 : Fin 7, j1 ≠ j2 ∧ k1 ≠ k2 ∧ 0 < net.val.toZ.s j1 ∧ 0 < net.val.toZ.s j2 ∧ net.val.toZ.s k1 < 0 ∧ net.val.toZ.s k2 < 0 ∧ WipNormal73z2.fhat net.val.toZ k1 = WipNormal73z2.fhat net.val.toZ j1 ∧ WipNormal73z2.fhat net.val.toZ k2 = WipNormal73z2.fhat net.val.toZ j2

/-! ## From the main-case comparator to `TRoles` -/

theorem troles_of_comparator (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hTn : 0 < net.val.toZ.Tp n) (hdn : 0 < net.val.w₃ n) (hdm : net.val.w₃ m < 0) (hdc : 0 < net.val.w₃ c) (hTm : net.val.toZ.Tp m = 0) (hTc : net.val.toZ.Tp c = 0) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (hid : ∀ x : Point 4, Maximum 4 x = net.val.w₃ n * net.val.toZ.Gp n x + net.val.w₃ m * relu (net.val.toZ.Gp m x) + net.val.w₃ c * relu (net.val.toZ.Gp c x)) {κ : ℝ} (hκ : |κ| = 1) (hcomp : ∀ x : Point 4, net.val.w₃ c * net.val.toZ.Gp c x = κ * (max (x p) (x q) - max (x r) (x s))) : TRoles net n m c p q r s ∨ TRoles net n m c r s p q := by
  have hβ : 0 < net.val.toZ.negIn.Tp m := by
    obtain ⟨-, m', -, -, -, -, -, -, hβ', hdm', -⟩ :=
      WipNormal73z2.C73.max4_7_3_roles net.val (exactFiber_eval net)
    rw [neg_neuron_unique net hdm hdm']
    exact hβ'
  have hrc : ∀ x : Point 4, net.val.w₃ c * relu (net.val.toZ.Gp c x) =
      relu (κ * (max (x p) (x q) - max (x r) (x s))) := by
    intro x
    rw [← hcomp x, relu_mul_pos hdc]
  have hmax : ∀ x : Point 4, Maximum 4 x = max (max (x p) (x q)) (max (x r) (x s)) :=
    fun x => WipZ5.max4_pqrs p q r s hpq hpr hps hqr hqs hrs x
  rcases (abs_eq zero_le_one).1 hκ with h1 | h1
  · left
    refine ⟨hnm, hnc, hmc, hTn, hdn, hβ, hdm, hTm, hTc, hdc, hpq, hpr, hps, hqr, hqs, hrs,
      fun x => ?_, fun x => ?_⟩
    · rw [hcomp x, h1, one_mul]
    · have e := hid x
      rw [hrc x, h1, one_mul, hmax x] at e
      have e2 := relu_sub_add (max (x r) (x s)) (max (x p) (x q))
      rw [max_comm (max (x r) (x s))] at e2
      linarith
  · right
    refine ⟨hnm, hnc, hmc, hTn, hdn, hβ, hdm, hTm, hTc, hdc, hrs, hpr.symm, hqr.symm, hps.symm,
      hqs.symm, hpq, fun x => ?_, fun x => ?_⟩
    · rw [hcomp x, h1]
      ring
    · have e := hid x
      have e3 : (-1 : ℝ) * (max (x p) (x q) - max (x r) (x s)) =
          max (x r) (x s) - max (x p) (x q) := by ring
      rw [hrc x, h1, e3, hmax x] at e
      have e2 := relu_sub_add (max (x p) (x q)) (max (x r) (x s))
      linarith

/-! ## Generic points -/

lemma cubic_finite (b : Point 4) (hb : b ≠ 0) :
    Set.Finite {l : ℝ | b 0 + b 1 * l + b 2 * l ^ 2 + b 3 * l ^ 3 = 0} := by
  set P : Polynomial ℝ := Polynomial.C (b 0) + Polynomial.C (b 1) * Polynomial.X +
    Polynomial.C (b 2) * Polynomial.X ^ 2 + Polynomial.C (b 3) * Polynomial.X ^ 3 with hP
  have hcoeff : ∀ i : Fin 4, P.coeff (i : ℕ) = b i := by
    intro i
    fin_cases i <;>
      simp [hP, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] <;> rfl
  have hP0 : P ≠ 0 := by
    intro h0
    apply hb
    funext i
    rw [← hcoeff i, h0, Polynomial.coeff_zero]
    rfl
  refine (Polynomial.finite_setOf_isRoot hP0).subset ?_
  intro l hl
  simp only [Set.mem_setOf_eq] at hl ⊢
  simp only [Polynomial.IsRoot, hP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  exact hl

/-- Finitely many nonzero linear forms have a common non-zero point. -/
lemma exists_generic {κ : Type*} [Fintype κ] (b : κ → Point 4) :
    ∃ y : Point 4, ∀ k, b k ≠ 0 → lin (b k) y ≠ 0 := by
  have hf : ∀ k, Set.Finite {l : ℝ | b k ≠ 0 ∧
      b k 0 + b k 1 * l + b k 2 * l ^ 2 + b k 3 * l ^ 3 = 0} := by
    intro k
    by_cases hk : b k = 0
    · refine Set.finite_empty.subset ?_
      intro l hl
      exact (hl.1 hk).elim
    · exact (cubic_finite (b k) hk).subset fun l hl => hl.2
  obtain ⟨l, hl⟩ := (Set.finite_iUnion hf).exists_not_mem
  refine ⟨![1, l, l ^ 2, l ^ 3], fun k hk h0 => hl (Set.mem_iUnion.2 ⟨k, hk, ?_⟩)⟩
  rw [← h0]
  have e0 : (![1, l, l ^ 2, l ^ 3] : Point 4) 0 = 1 := rfl
  have e1 : (![1, l, l ^ 2, l ^ 3] : Point 4) 1 = l := rfl
  have e2 : (![1, l, l ^ 2, l ^ 3] : Point 4) 2 = l ^ 2 := rfl
  have e3 : (![1, l, l ^ 2, l ^ 3] : Point 4) 3 = l ^ 3 := rfl
  simp only [lin, Fin.sum_univ_four, e0, e1, e2, e3]
  ring

/-! ## One-variable hinge uniqueness -/

lemma relu_add_relu_neg_pos {u : ℝ} (hu : u ≠ 0) : 0 < relu u + relu (-u) := by
  rcases lt_or_gt_of_ne hu with h | h
  · rw [relu_of_nonpos h.le, relu_of_nonneg (by linarith)]
    linarith
  · rw [relu_of_nonneg h.le, relu_of_nonpos (by linarith)]
    linarith

/-- **One-variable hinge uniqueness.** Hinges `σ(a_i + t c_i)` with nonzero slopes and pairwise
distinct kinks, plus an affine function: if the sum vanishes, all weights and the slope vanish. -/
lemma hinge1 {ι : Type*} [Fintype ι] (a c w : ι → ℝ) (α β : ℝ)
    (hc : ∀ i, w i ≠ 0 → c i ≠ 0)
    (hd : ∀ i i', i ≠ i' → w i ≠ 0 → w i' ≠ 0 → a i * c i' ≠ a i' * c i)
    (h : ∀ t : ℝ, ∑ i, w i * relu (a i + t * c i) + α * t + β = 0) :
    (∀ i, w i = 0) ∧ α = 0 := by
  classical
  have hw : ∀ i, w i = 0 := by
    intro i
    by_contra hwi
    have hci := hc i hwi
    set t0 : ℝ := -a i / c i with ht0
    have hai : a i + t0 * c i = 0 := by
      rw [ht0]
      field_simp
    have hu : ∀ i', i' ≠ i → w i' ≠ 0 → a i' + t0 * c i' ≠ 0 := by
      intro i' hne hwi' h0
      apply hd i i' (Ne.symm hne) hwi hwi'
      have e1 : a i' = -(t0 * c i') := by linarith
      have e2 : a i = -(t0 * c i) := by linarith
      rw [e1, e2]
      ring
    have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i', i' = i ∨ w i' = 0 ∨
        |δ * c i'| < |a i' + t0 * c i'| := by
      refine Filter.eventually_all.2 fun i' => ?_
      by_cases h1 : i' = i
      · exact Filter.eventually_of_forall fun _ => Or.inl h1
      by_cases h2 : w i' = 0
      · exact Filter.eventually_of_forall fun _ => Or.inr (Or.inl h2)
      have hpos : 0 < |a i' + t0 * c i'| := abs_pos.2 (hu i' h1 h2)
      have hcont : Continuous fun δ : ℝ => |δ * c i'| :=
        (continuous_id.mul continuous_const).abs
      have ht := hcont.tendsto 0
      simp only [zero_mul, abs_zero] at ht
      exact (ht.eventually (gt_mem_nhds hpos)).mono fun δ hδ => Or.inr (Or.inr hδ)
    have hposf : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ, hδ, hδpos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and hposf).exists
    have hterm : ∀ i', w i' * relu (a i' + (t0 + δ) * c i') +
        w i' * relu (a i' + (t0 - δ) * c i') - 2 * (w i' * relu (a i' + t0 * c i')) =
        if i' = i then w i * (relu (δ * c i) + relu (-(δ * c i))) else 0 := by
      intro i'
      by_cases h1 : i' = i
      · rw [if_pos h1, h1]
        have q1 : a i + (t0 + δ) * c i = δ * c i := by linarith
        have q2 : a i + (t0 - δ) * c i = -(δ * c i) := by linarith
        rw [q1, q2, hai, relu_of_nonpos le_rfl]
        ring
      · rw [if_neg h1]
        rcases hδ i' with h3 | h3 | h3
        · exact (h1 h3).elim
        · rw [h3]
          ring
        · have q1 : a i' + (t0 + δ) * c i' = (a i' + t0 * c i') + δ * c i' := by ring
          have q2 : a i' + (t0 - δ) * c i' = (a i' + t0 * c i') - δ * c i' := by ring
          rw [q1, q2, ← mul_add, WipNormal73z2.C73.relu_second_diff_zero (Or.inl h3)]
          ring
    have hsum : ∑ i', (w i' * relu (a i' + (t0 + δ) * c i') +
        w i' * relu (a i' + (t0 - δ) * c i') - 2 * (w i' * relu (a i' + t0 * c i'))) =
        w i * (relu (δ * c i) + relu (-(δ * c i))) := by
      rw [Finset.sum_congr rfl fun i' _ => hterm i', Finset.sum_ite_eq' Finset.univ i]
      simp
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have e1 := h (t0 + δ)
    have e2 := h (t0 - δ)
    have e0 := h t0
    have hz : w i * (relu (δ * c i) + relu (-(δ * c i))) = 0 := by
      rw [← hsum]
      linear_combination e1 + e2 - 2 * e0
    have hp := relu_add_relu_neg_pos (mul_ne_zero hδpos.ne' hci)
    rcases mul_eq_zero.1 hz with h4 | h4
    · exact hwi h4
    · linarith
  refine ⟨hw, ?_⟩
  have e0 := h 0
  have e1 := h 1
  simp only [hw, zero_mul, Finset.sum_const_zero, zero_add] at e0 e1
  linarith

/-! ## Hinge uniqueness in `ℝ⁴` -/

theorem hinge_unique {ι : Type*} [Fintype ι] (a : ι → Point 4) (w : ι → ℝ) (ℓ : Point 4) (ha : ∀ i, a i ≠ 0) (hind : ∀ i i', i ≠ i' → ∀ t : ℝ, a i' ≠ t • a i) (h : ∀ x : Point 4, ∑ i, w i * relu (lin (a i) x) + lin ℓ x = 0) : (∀ i, w i = 0) ∧ ℓ = 0 := by
  classical
  obtain ⟨u, hu⟩ := exists_generic a
  have hcu : ∀ i, lin (a i) u ≠ 0 := fun i => hu i (ha i)
  obtain ⟨y, hy⟩ := exists_generic
    (fun k : ι × ι => lin (a k.2) u • a k.1 + (-(lin (a k.1) u)) • a k.2)
  have hw : ∀ i, w i = 0 := by
    refine (hinge1 (fun i => lin (a i) y) (fun i => lin (a i) u) w (lin ℓ u) (lin ℓ y)
      (fun i _ => hcu i) ?_ ?_).1
    · intro i i' hne _ _ heq
      have hb : lin (a i') u • a i + (-(lin (a i) u)) • a i' ≠ 0 := by
        intro h0
        apply hind i i' hne (lin (a i') u / lin (a i) u)
        funext k
        have e := congrFun h0 k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp [hcu i]
        linarith
      apply hy (i, i') hb
      simp only [lin_add_left, lin_smul_left]
      simp only at heq
      linarith
    · intro t
      have e := h (y + t • u)
      simp only [lin_add_right, lin_smul_right] at e
      linear_combination e
  refine ⟨hw, ?_⟩
  funext k
  have e := h (unitVec k)
  simp only [hw, zero_mul, Finset.sum_const_zero, zero_add, lin_unitVec] at e
  exact e

/-! ## No proportional zero-sum pair at `z = 3` -/

theorem not_pairZ_z3 {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4} (hR : TRoles net n m c p q r s) (hz : (Finset.univ.filter fun j => net.val.toZ.s j = 0).card = 3) : ¬ PairZ net p q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, hcomp, -⟩ := hR
  obtain ⟨j0, hs0, -, κ0, hκ0, hA0⟩ :=
    WipRelay73.frame_core net.val.toZ c (net.val.w₃ c) hpq hpr hps hqr hqs hrs hcomp
  obtain ⟨k0, hsk0, -, κ1, hκ1, hA1⟩ :=
    WipRelay73.frame_core net.val.toZ c (-net.val.w₃ c) hrs hpr.symm hqr.symm hps.symm
      hqs.symm hpq (fun x => by rw [neg_mul, hcomp x]; ring)
  rintro ⟨j, j', hne, hsj, hsj', ⟨t, ht⟩, hpqj⟩
  have v0p : net.val.toZ.A j0 p = κ0 := by
    rw [hA0, WipRelay73.pairVec_apply, if_pos rfl, if_neg hpq]
    ring
  have v0q : net.val.toZ.A j0 q = -κ0 := by
    rw [hA0, WipRelay73.pairVec_apply, if_neg hpq.symm, if_pos rfl]
    ring
  have v1p : net.val.toZ.A k0 p = 0 := by
    rw [hA1, WipRelay73.pairVec_apply, if_neg hpr, if_neg hps]
    ring
  have v1q : net.val.toZ.A k0 q = 0 := by
    rw [hA1, WipRelay73.pairVec_apply, if_neg hqr, if_neg hqs]
    ring
  have v1r : net.val.toZ.A k0 r = κ1 := by
    rw [hA1, WipRelay73.pairVec_apply, if_pos rfl, if_neg hrs]
    ring
  have h01 : j0 ≠ k0 := by
    intro e
    rw [e, v1p] at v0p
    exact hκ0 v0p.symm
  have h0j : j0 ≠ j := by
    intro e
    rw [← e, v0p, v0q] at hpqj
    exact hpqj (by ring)
  have h1j : k0 ≠ j := by
    intro e
    rw [← e, v1p, v1q] at hpqj
    exact hpqj (by ring)
  have h0j' : j0 ≠ j' := by
    intro e
    rw [← e] at ht
    have tp := ht p
    have tq := ht q
    rw [v0p] at tp
    rw [v0q] at tq
    have htne : t ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at tp
      exact hκ0 tp
    apply hpqj
    have : t * (net.val.toZ.A j p + net.val.toZ.A j q) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact (htne h).elim
    · exact h
  have h1j' : k0 ≠ j' := by
    intro e
    rw [← e] at ht
    have tp := ht p
    have tq := ht q
    have tr := ht r
    rw [v1p] at tp
    rw [v1q] at tq
    rw [v1r] at tr
    have htne : t ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at tr
      exact hκ1 tr
    apply hpqj
    have : t * (net.val.toZ.A j p + net.val.toZ.A j q) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact (htne h).elim
    · exact h
  have h4 := WipRelay73.four_le_card hs0 hsk0 hsj hsj' h01 h0j h0j' h1j h1j' hne
  rw [hz] at h4
  norm_num at h4

/-! ## The `(p+q)`-sum of the linear part -/

/-- **Linear-part bookkeeping.** Under `¬ PairZ`, the comparator identity forces
`d_c ((L_c)_p + (L_c)_q) = 1`. -/
theorem linPart_pq (net : ExactFiber 4 7 3) {c : Fin 3} {p q r s : Fin 4} (hpq : p ≠ q)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
    (hcomp : ∀ x : Point 4, net.val.w₃ c * net.val.toZ.Gp c x = max (x p) (x q) - max (x r) (x s))
    (hT : ¬ PairZ net p q) :
    net.val.w₃ c * (WipRelay73.linPart net.val.toZ c p + WipRelay73.linPart net.val.toZ c q) = 1 := by
  classical
  set nt := net.val.toZ
  set d := net.val.w₃ c
  set L := WipRelay73.linPart nt c
  set v : Point 4 := unitVec p + unitVec q with hv
  set cc : Fin 7 → ℝ := fun j => lin (nt.A j) v with hcc_def
  have hcc : ∀ j, cc j = nt.A j p + nt.A j q := by
    intro j
    simp only [hcc_def, hv, lin_add_right, lin_unitVec]
  have hLv : lin L v = L p + L q := by
    simp only [hv, lin_add_right, lin_unitVec]
  obtain ⟨y, hy⟩ := exists_generic
    (fun k : Fin 7 × Fin 7 => cc k.2 • nt.A k.1 + (-(cc k.1)) • nt.A k.2)
  set a : Fin 7 → ℝ := fun j => lin (nt.A j) y with ha_def
  set w : Fin 7 → ℝ := fun j => if cc j = 0 then 0 else d * WipRelay73.zeroW nt c j with hw_def
  set K : ℝ := ∑ j, (if cc j = 0 then d * WipRelay73.zeroW nt c j * relu (a j) else 0) with hK
  have hvp : v p = 1 := by
    simp only [hv, Pi.add_apply, unitVec_apply, if_pos rfl, if_neg hpq]
    norm_num
  have hvq : v q = 1 := by
    simp only [hv, Pi.add_apply, unitVec_apply, if_pos rfl, if_neg hpq.symm]
    norm_num
  have hvr : v r = 0 := by
    simp only [hv, Pi.add_apply, unitVec_apply, if_neg hpr.symm, if_neg hqr.symm]
    norm_num
  have hvs : v s = 0 := by
    simp only [hv, Pi.add_apply, unitVec_apply, if_neg hps.symm, if_neg hqs.symm]
    norm_num
  have hsplit : ∀ t : ℝ, d * WipZ5.hs nt.A (WipRelay73.zeroW nt c) (y + t • v) =
      ∑ j, w j * relu (a j + t * cc j) + K := by
    intro t
    unfold WipZ5.hs
    rw [hK, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lin_add_right, lin_smul_right]
    simp only [hw_def, ha_def, hcc_def]
    by_cases h0 : lin (nt.A j) v = 0
    · rw [if_pos h0, if_pos h0, h0, mul_zero, add_zero]
      ring
    · rw [if_neg h0, if_neg h0]
      ring
  have key := hinge1 a cc w (d * lin L v - 1)
    (d * lin L y + K - max (y p) (y q) + max (y r) (y s)) ?_ ?_ ?_
  · rw [← hLv]
    linarith [key.2]
  · intro j hj h0
    apply hj
    simp only [hw_def]
    rw [if_pos h0]
  · intro j j' hne hj hj' heq
    have hcj : cc j ≠ 0 := by
      intro h0
      apply hj
      simp only [hw_def]
      rw [if_pos h0]
    have hcj' : cc j' ≠ 0 := by
      intro h0
      apply hj'
      simp only [hw_def]
      rw [if_pos h0]
    have hsj : nt.s j = 0 := by
      by_contra hs
      apply hj
      simp only [hw_def, WipRelay73.zeroW]
      rw [if_neg hcj, if_neg hs, mul_zero]
    have hsj' : nt.s j' = 0 := by
      by_contra hs
      apply hj'
      simp only [hw_def, WipRelay73.zeroW]
      rw [if_neg hcj', if_neg hs, mul_zero]
    have hb : cc j' • nt.A j + (-(cc j)) • nt.A j' ≠ 0 := by
      intro h0
      apply hT
      refine ⟨j, j', hne, hsj, hsj', ⟨cc j' / cc j, fun i => ?_⟩, ?_⟩
      · have e := congrFun h0 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
        field_simp
        linarith
      · rw [← hcc j]
        exact hcj
    apply hy (j, j') hb
    simp only [lin_add_left, lin_smul_left]
    simp only [ha_def] at heq
    linarith
  · intro t
    have e := hcomp (y + t • v)
    rw [WipRelay73.Gp_split nt c (y + t • v), mul_add, hsplit t, lin_add_right,
      lin_smul_right] at e
    have ep : (y + t • v) p = y p + t := by
      show y p + t * v p = _
      rw [hvp, mul_one]
    have eq : (y + t • v) q = y q + t := by
      show y q + t * v q = _
      rw [hvq, mul_one]
    have er : (y + t • v) r = y r := by
      show y r + t * v r = _
      rw [hvr, mul_zero, add_zero]
    have es : (y + t • v) s = y s := by
      show y s + t * v s = _
      rw [hvs, mul_zero, add_zero]
    rw [ep, eq, er, es, max_add_add_right] at e
    linear_combination e

/-! ## The strata -/

lemma tp_two (nt : ZNet 4 7 3) (c : Fin 3) {j1 j2 : Fin 7} (h12 : j1 ≠ j2)
    (hpos : ∀ j, 0 < nt.s j → j = j1 ∨ j = j2) (h1 : 0 < nt.s j1) (h2 : 0 < nt.s j2) :
    nt.Tp c = nt.W c j1 * nt.s j1 + nt.W c j2 * nt.s j2 ∧
      ∀ i, WipRelay73.linPart nt c i = nt.W c j1 * nt.A j1 i + nt.W c j2 * nt.A j2 i := by
  constructor
  · unfold ZNet.Tp
    rw [Fintype.sum_eq_add j1 j2 h12]
    · simp only [pick, if_pos h1, if_pos h2]
    · intro j hj
      have hle : ¬ 0 < nt.s j := fun hp => by
        rcases hpos j hp with e | e
        · exact hj.1 e
        · exact hj.2 e
      unfold pick
      rw [if_neg hle]
      split_ifs <;> ring
  · intro i
    unfold WipRelay73.linPart
    rw [Fintype.sum_eq_add j1 j2 h12]
    · rw [if_pos h1, if_pos h2]
    · intro j hj
      have hle : ¬ 0 < nt.s j := fun hp => by
        rcases hpos j hp with e | e
        · exact hj.1 e
        · exact hj.2 e
      rw [if_neg hle, mul_zero]

lemma tp_one (nt : ZNet 4 7 3) (c : Fin 3) {k : Fin 7} (hpos : ∀ j, 0 < nt.s j → j = k) :
    nt.Tp c = nt.W c k * pick (nt.s k) (nt.s k) 0 ∧
      ∀ i, WipRelay73.linPart nt c i = nt.W c k * (if 0 < nt.s k then nt.A k i else 0) := by
  constructor
  · unfold ZNet.Tp
    rw [Fintype.sum_eq_single k]
    intro j hj
    have hle : ¬ 0 < nt.s j := fun hp => hj (hpos j hp)
    unfold pick
    rw [if_neg hle]
    split_ifs <;> ring
  · intro i
    unfold WipRelay73.linPart
    rw [Fintype.sum_eq_single k]
    intro j hj
    have hle : ¬ 0 < nt.s j := fun hp => hj (hpos j hp)
    rw [if_neg hle, mul_zero]

lemma two_rows_conclusion (nt : ZNet 4 7 3) (c : Fin 3) (d : ℝ) {p q : Fin 4} {j1 j2 : Fin 7}
    (h12 : j1 ≠ j2) (hpos : ∀ j, 0 < nt.s j → j = j1 ∨ j = j2) (h1 : 0 < nt.s j1)
    (h2 : 0 < nt.s j2) (hTc : nt.Tp c = 0)
    (hA : d * (WipRelay73.linPart nt c p + WipRelay73.linPart nt c q) = 1) :
    nt.W c j1 * nt.s j1 + nt.W c j2 * nt.s j2 = 0 ∧
      d * (nt.W c j1 * nt.s j1) * (WipNormal73z2.fhat nt j2 p - WipNormal73z2.fhat nt j1 p +
        (WipNormal73z2.fhat nt j2 q - WipNormal73z2.fhat nt j1 q)) = 1 := by
  obtain ⟨hT, hL⟩ := tp_two nt c h12 hpos h1 h2
  have hsum : nt.W c j1 * nt.s j1 + nt.W c j2 * nt.s j2 = 0 := by rw [← hT, hTc]
  refine ⟨hsum, ?_⟩
  rw [hL p, hL q] at hA
  have hW2 : nt.W c j2 = -(nt.W c j1 * nt.s j1) / nt.s j2 := by
    field_simp
    linarith
  rw [← hA, hW2]
  unfold WipNormal73z2.fhat
  field_simp
  ring

theorem troles_linear_part (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ) (hz : (Finset.univ.filter fun j => net.val.toZ.s j = 0).card = 3 ∨ (Finset.univ.filter fun j => net.val.toZ.s j = 0).card = 4) (hT : ¬ PairZ net p q) : ∃ j1 j2 : Fin 7, j1 ≠ j2 ∧ 0 < net.val.toZ.s j1 ∧ 0 < net.val.toZ.s j2 ∧ net.val.toZ.W c j1 * net.val.toZ.s j1 + net.val.toZ.W c j2 * net.val.toZ.s j2 = 0 ∧ net.val.w₃ c * (net.val.toZ.W c j1 * net.val.toZ.s j1) * (WipNormal73z2.fhat net.val.toZ j2 p - WipNormal73z2.fhat net.val.toZ j1 p + (WipNormal73z2.fhat net.val.toZ j2 q - WipNormal73z2.fhat net.val.toZ j1 q)) = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, hTc, -, hpq, hpr, hps, hqr, hqs, -, hcomp, -⟩ := hR
  have hA := linPart_pq net hpq hpr hps hqr hqs hcomp hT
  rcases hz with hz3 | hz4
  · obtain ⟨p1, p2, n1, n2, hp12, -, hs1, hs2, hn1, hn2, hall, -⟩ :=
      WipRelay73.z3_crossing net hz3
    have hpos : ∀ j, 0 < net.val.toZ.s j → j = p1 ∨ j = p2 := by
      intro j hj
      rcases hall j hj.ne' with e | e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · rw [e] at hj
        linarith
      · rw [e] at hj
        linarith
    obtain ⟨h1, h2⟩ := two_rows_conclusion net.val.toZ c (net.val.w₃ c) hp12 hpos hs1 hs2 hTc hA
    exact ⟨p1, p2, hp12, hs1, hs2, h1, h2⟩
  · obtain ⟨a, b, k, hab, -, -, hsg, hall, -⟩ := WipRelay73.z4_collinear net hz4
    rcases hsg with ⟨ha, hb, hk⟩ | ⟨ha, hb, hk⟩
    · have hpos : ∀ j, 0 < net.val.toZ.s j → j = a ∨ j = b := by
        intro j hj
        rcases hall j hj.ne' with e | e | e
        · exact Or.inl e
        · exact Or.inr e
        · rw [e] at hj
          linarith
      obtain ⟨h1, h2⟩ := two_rows_conclusion net.val.toZ c (net.val.w₃ c) hab hpos ha hb hTc hA
      exact ⟨a, b, hab, ha, hb, h1, h2⟩
    · exfalso
      have hpos : ∀ j, 0 < net.val.toZ.s j → j = k := by
        intro j hj
        rcases hall j hj.ne' with e | e | e
        · rw [e] at hj
          linarith
        · rw [e] at hj
          linarith
        · exact e
      obtain ⟨hT1, hL1⟩ := tp_one net.val.toZ c hpos
      have hW : net.val.toZ.W c k = 0 := by
        have e : net.val.toZ.W c k * net.val.toZ.s k = 0 := by
          rw [hTc] at hT1
          simp only [pick, if_pos hk] at hT1
          linarith
        rcases mul_eq_zero.1 e with h | h
        · exact h
        · linarith
      rw [hL1 p, hL1 q, hW, zero_mul, zero_mul, add_zero, mul_zero] at hA
      norm_num at hA

end MaxCaterpillar.Fiber.WipTwoGate73

#print axioms MaxCaterpillar.Fiber.WipTwoGate73.troles_of_comparator
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.hinge_unique
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.not_pairZ_z3
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.troles_linear_part
