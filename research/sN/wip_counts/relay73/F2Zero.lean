import research.sN.wip_counts.z4.DiagKink
import research.sN.wip_counts.normal73z2.Kink
import research.sN.wip_counts.relay73.Defs

/-! # relay73 / F2Zero: facet balance including the zero case (step `a1_f2zero`)

Generalizes `WipZ4.diag_kink` (`z4/DiagKink.lean`) to points at which some
second-hidden-layer preactivation vanishes.

General widths (`diag_kink_zero`). For a bias-free exact network and any point `y`, let
`P_k = preact k y`, and let `dPlus k y`, `dMinus k y` be the right derivatives at `0` of
`t ↦ preact k (y + t·1)` and `t ↦ preact k (y - t·1)`. The second difference of the output
along the diagonal vanishes, which gives
`Σ_k d_k J_k = 0`, `J_k = kinkJ P_k (dPlus k y) (dMinus k y)`, where
`kinkJ P a b = [P > 0] (a + b)` if `P ≠ 0` and `kinkJ 0 a b = σ(a) + σ(b)`.

Facets (`ZNet 4 h₁ 3`). `OnFacet nt u y`: `u·y = 0` and every nonzero-sum row `j` has class
`fhat_j = u` or `fhat_j·y < 0` (a point of the open `K+`-facet of the class `u`).
`Omega nt k u = Σ_{s_j ≠ 0, fhat_j = u} W_kj |s_j|` is the weight `Ω_k(u)`. Then
(`facet_slopes`, `facet_one_sided`) `preact k y = Gp_k(y)`, the right diagonal slope of
`preact k` at `y` is `τ_k = Tp k` and the left one is `τ_k - Ω_k(u)`; and (`facet_balance`)
`Σ_k d_k J_k = 0` with `J_k = facetJ nt u y k`:
`J_k = [Gp_k(y) > 0] Ω_k(u)` if `Gp_k(y) ≠ 0`, `J_k = σ(τ_k) + σ(Ω_k(u) - τ_k)` if `Gp_k(y) = 0`.

`(7,3)` roles (`facet_balance73`): for every exact `(7,3)` network, with the roles `n, m, c`
of `C73.max4_7_3_roles`, `d_n J_n + d_m J_m + d_c J_c = 0` on every open facet.

Test (`exo_facet_zero_case`, `exo_naive_fails`): on `exo w` at `y = (0, 1, 1-w, -w)` (class
`u = (0, 0, -w, -(1-w))`) the neuron `m` vanishes, `Gp_m(y) = 0`, `τ_m = 0`, `Ω_m(u) = 1`, so
`J_m = 1`; for `0 ≤ w < 1` the sum without the zero case is `1 ≠ 0`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipRelay73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2 MaxCaterpillar.Fiber.WipNormal73z2.R1S73

variable {N h₁ h₂ : ℕ}

/-! ## One-sided diagonal slopes and the general kink balance -/

/-- Right derivative at `0` of `t ↦ preact k (y + t·1)`. -/
noncomputable def dPlus (nt : ZNet N h₁ h₂) (k : Fin h₂) (y : Point N) : ℝ :=
  ∑ j, nt.W k j * (if 0 < lin (nt.A j) y then nt.s j
    else if lin (nt.A j) y = 0 then relu (nt.s j) else 0)

/-- Right derivative at `0` of `t ↦ preact k (y - t·1)` (minus the left slope). -/
noncomputable def dMinus (nt : ZNet N h₁ h₂) (k : Fin h₂) (y : Point N) : ℝ :=
  ∑ j, nt.W k j * (if 0 < lin (nt.A j) y then -nt.s j
    else if lin (nt.A j) y = 0 then relu (-nt.s j) else 0)

/-- Kink weight of `σ` at a value `P` with one-sided rates `a` (forward), `b` (backward). -/
noncomputable def kinkJ (P a b : ℝ) : ℝ :=
  if P = 0 then relu a + relu b else if 0 < P then a + b else 0

lemma eventually_rows (nt : ZNet N h₁ h₂) (y : Point N) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, lin (nt.A j) y ≠ 0 → |t * nt.s j| < |lin (nt.A j) y| := by
  refine Filter.eventually_all.2 fun j => ?_
  by_cases hj : lin (nt.A j) y = 0
  · exact Filter.eventually_of_forall fun t h0 => absurd hj h0
  · exact (eventually_small (nt.s j) (abs_pos.2 hj)).mono fun t ht _ => ht

lemma preact_add_diag (nt : ZNet N h₁ h₂) (y : Point N) {t : ℝ} (ht : 0 < t)
    (hr : ∀ j, lin (nt.A j) y ≠ 0 → |t * nt.s j| < |lin (nt.A j) y|) (k : Fin h₂) :
    preact nt k (y + diag t) = preact nt k y + t * dPlus nt k y := by
  unfold preact dPlus
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nt.lin_add_diag, WipZ4.relu_step _ _ _ ht (hr j)]
  ring

lemma preact_sub_diag (nt : ZNet N h₁ h₂) (y : Point N) {t : ℝ} (ht : 0 < t)
    (hr : ∀ j, lin (nt.A j) y ≠ 0 → |t * nt.s j| < |lin (nt.A j) y|) (k : Fin h₂) :
    preact nt k (y + diag (-t)) = preact nt k y + t * dMinus nt k y := by
  unfold preact dMinus
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nt.lin_add_diag, show -t * nt.s j = t * (-nt.s j) by ring,
    WipZ4.relu_step _ _ _ ht (fun hj => by rw [mul_neg, abs_neg]; exact hr j hj)]
  ring

lemma relu_second_diff (P a b t : ℝ) (ht : 0 < t)
    (ha : P ≠ 0 → |t * a| < |P|) (hb : P ≠ 0 → |t * b| < |P|) :
    relu (P + t * a) + relu (P + t * b) - 2 * relu P = t * kinkJ P a b := by
  unfold kinkJ
  by_cases hP : P = 0
  · subst hP
    rw [if_pos (rfl : (0 : ℝ) = 0), zero_add, zero_add, relu_mul_pos ht, relu_mul_pos ht,
      relu_of_nonneg (le_refl (0 : ℝ))]
    ring
  · rw [if_neg hP, WipZ4.relu_near _ _ _ hP (ha hP), WipZ4.relu_near _ _ _ hP (hb hP)]
    by_cases hp : 0 < P
    · rw [if_pos hp, if_pos hp, if_pos hp, relu_of_nonneg hp.le]
      ring
    · rw [if_neg hp, if_neg hp, if_neg hp, relu_of_nonpos (le_of_not_lt hp)]
      ring

/-- **Kink balance along the diagonal, including vanishing preactivations** (any widths).
At every point `y`, `Σ_k d_k kinkJ (preact k y) (dPlus k y) (dMinus k y) = 0`. -/
theorem diag_kink_zero [NeZero N] (nt : ZNet N h₁ h₂) (h : ∀ x, nt.eval x = Maximum N x)
    (y : Point N) :
    ∑ k, nt.d k * kinkJ (preact nt k y) (dPlus nt k y) (dMinus nt k y) = 0 := by
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, preact nt k y ≠ 0 →
      |t * dPlus nt k y| < |preact nt k y| := by
    refine Filter.eventually_all.2 fun k => ?_
    by_cases hk : preact nt k y = 0
    · exact Filter.eventually_of_forall fun t h0 => absurd hk h0
    · exact (eventually_small _ (abs_pos.2 hk)).mono fun t ht _ => ht
  have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, preact nt k y ≠ 0 →
      |t * dMinus nt k y| < |preact nt k y| := by
    refine Filter.eventually_all.2 fun k => ?_
    by_cases hk : preact nt k y = 0
    · exact Filter.eventually_of_forall fun t h0 => absurd hk h0
    · exact (eventually_small _ (abs_pos.2 hk)).mono fun t ht _ => ht
  obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, ht⟩ :=
    ((((eventually_rows nt y).and hp).and hm).and self_mem_nhdsWithin).exists
  have ht0 : (0 : ℝ) < t := ht
  have hsd : nt.eval (y + diag t) + nt.eval (y + diag (-t)) = 2 * nt.eval y := by
    rw [h, h, h, Maximum_add_diag, Maximum_add_diag]
    ring
  rw [eval_eq_preact, eval_eq_preact, eval_eq_preact] at hsd
  simp only [preact_add_diag nt y ht0 h1, preact_sub_diag nt y ht0 h1] at hsd
  have hterm : ∀ k, nt.d k * relu (preact nt k y + t * dPlus nt k y) +
      nt.d k * relu (preact nt k y + t * dMinus nt k y) - 2 * (nt.d k * relu (preact nt k y)) =
      t * (nt.d k * kinkJ (preact nt k y) (dPlus nt k y) (dMinus nt k y)) := by
    intro k
    have e := relu_second_diff (preact nt k y) (dPlus nt k y) (dMinus nt k y) t ht0 (h2 k) (h3 k)
    linear_combination nt.d k * e
  have e1 : ∑ k, (nt.d k * relu (preact nt k y + t * dPlus nt k y) +
      nt.d k * relu (preact nt k y + t * dMinus nt k y) -
      2 * (nt.d k * relu (preact nt k y))) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have e2 : ∑ k, (nt.d k * relu (preact nt k y + t * dPlus nt k y) +
      nt.d k * relu (preact nt k y + t * dMinus nt k y) -
      2 * (nt.d k * relu (preact nt k y))) =
      t * ∑ k, nt.d k * kinkJ (preact nt k y) (dPlus nt k y) (dMinus nt k y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hterm k
  have htot : t * ∑ k, nt.d k * kinkJ (preact nt k y) (dPlus nt k y) (dMinus nt k y) = 0 := by
    rw [← e2, e1]
  exact (mul_eq_zero.1 htot).resolve_left ht0.ne'

/-! ## Facets of a class -/

/-- `Ω_k(u) = Σ_{s_j ≠ 0, fhat_j = u} W_kj |s_j|`: the weight of the class `u` in neuron `k`. -/
noncomputable def Omega (nt : ZNet 4 h₁ 3) (k : Fin 3) (u : Point 4) : ℝ :=
  ∑ j, nt.W k j * (if nt.s j ≠ 0 ∧ fhat nt j = u then |nt.s j| else 0)

/-- `y` lies on the open `K+`-facet of the class `u`: `u·y = 0`, and every nonzero-sum row has
class `u` or a class that is negative at `y`. -/
def OnFacet (nt : ZNet 4 h₁ 3) (u y : Point 4) : Prop :=
  lin u y = 0 ∧ ∀ j, nt.s j ≠ 0 → fhat nt j = u ∨ lin (fhat nt j) y < 0

/-- The facet kink weight `J_k`: `[Gp_k(y) > 0] Ω_k(u)` if `Gp_k(y) ≠ 0`, and
`σ(τ_k) + σ(Ω_k(u) - τ_k)` if `Gp_k(y) = 0`. -/
noncomputable def facetJ (nt : ZNet 4 h₁ 3) (u y : Point 4) (k : Fin 3) : ℝ :=
  if nt.Gp k y = 0 then relu (nt.Tp k) + relu (Omega nt k u - nt.Tp k)
  else if 0 < nt.Gp k y then Omega nt k u else 0

lemma facetJ_of_ne (nt : ZNet 4 h₁ 3) (u y : Point 4) (k : Fin 3) (hk : nt.Gp k y ≠ 0) :
    facetJ nt u y k = if 0 < nt.Gp k y then Omega nt k u else 0 := by
  unfold facetJ
  rw [if_neg hk]

lemma facetJ_of_eq (nt : ZNet 4 h₁ 3) (u y : Point 4) (k : Fin 3) (hk : nt.Gp k y = 0) :
    facetJ nt u y k = relu (nt.Tp k) + relu (Omega nt k u - nt.Tp k) := by
  unfold facetJ
  rw [if_pos hk]

lemma lin_A_eq_zero_of_class (nt : ZNet 4 h₁ 3) {u y : Point 4} (hu : lin u y = 0) {j : Fin h₁}
    (hs : nt.s j ≠ 0) (he : fhat nt j = u) : lin (nt.A j) y = 0 := by
  have h := lin_fhat nt j y
  rw [he, hu] at h
  have h' := (div_eq_zero_iff.1 h.symm).resolve_right hs
  linarith

lemma sign_of_neg_class (nt : ZNet 4 h₁ 3) {y : Point 4} {j : Fin h₁}
    (h : lin (fhat nt j) y < 0) :
    (0 < nt.s j → 0 < lin (nt.A j) y) ∧ (nt.s j < 0 → lin (nt.A j) y < 0) := by
  rw [lin_fhat, neg_div, neg_lt_zero] at h
  rcases div_pos_iff.1 h with ⟨ha, hs'⟩ | ⟨ha, hs'⟩
  · exact ⟨fun _ => ha, fun hn => absurd hn (not_lt.2 hs'.le)⟩
  · exact ⟨fun hp => absurd hp (not_lt.2 hs'.le), fun _ => ha⟩

/-- Row-wise facet identities. -/
lemma facet_row (nt : ZNet 4 h₁ 3) {u y : Point 4} (hf : OnFacet nt u y) (j : Fin h₁) :
    relu (lin (nt.A j) y) = pick (nt.s j) (lin (nt.A j) y) (relu (lin (nt.A j) y)) ∧
    (if 0 < lin (nt.A j) y then nt.s j
      else if lin (nt.A j) y = 0 then relu (nt.s j) else 0) = pick (nt.s j) (nt.s j) 0 ∧
    (if 0 < lin (nt.A j) y then -nt.s j
      else if lin (nt.A j) y = 0 then relu (-nt.s j) else 0) =
      (if nt.s j ≠ 0 ∧ fhat nt j = u then |nt.s j| else 0) - pick (nt.s j) (nt.s j) 0 := by
  obtain ⟨hu, hcl⟩ := hf
  have r0 : relu (0 : ℝ) = 0 := relu_of_nonneg (le_refl 0)
  have l0 : ¬ (0 : ℝ) < 0 := lt_irrefl 0
  have e0 : (0 : ℝ) = 0 := rfl
  rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
  · rw [pick_neg hs, pick_neg hs]
    rcases hcl j hs.ne with he | hlt
    · have ha := lin_A_eq_zero_of_class nt hu hs.ne he
      have hc : nt.s j ≠ 0 ∧ fhat nt j = u := And.intro hs.ne he
      rw [ha, if_neg l0, if_neg l0, if_pos e0, if_pos e0, if_pos hc, r0, relu_of_nonpos hs.le,
        relu_of_nonneg (neg_nonneg.2 hs.le), abs_of_neg hs]
      exact ⟨rfl, rfl, by ring⟩
    · have hne : fhat nt j ≠ u := fun he => by rw [he, hu] at hlt; exact lt_irrefl 0 hlt
      have hc : ¬ (nt.s j ≠ 0 ∧ fhat nt j = u) := fun hc => hne hc.2
      have ha := (sign_of_neg_class nt hlt).2 hs
      rw [if_neg (not_lt.2 ha.le), if_neg (not_lt.2 ha.le), if_neg ha.ne, if_neg ha.ne,
        if_neg hc, relu_of_nonpos ha.le]
      exact ⟨rfl, rfl, by ring⟩
  · have hz : ¬ (nt.s j ≠ 0 ∧ fhat nt j = u) := fun hc => hc.1 hs
    rw [pick_zero hs, pick_zero hs, if_neg hz, hs]
    refine ⟨rfl, ?_, ?_⟩
    · split_ifs <;> simp [r0]
    · split_ifs <;> simp [r0]
  · rw [pick_pos hs, pick_pos hs]
    rcases hcl j hs.ne' with he | hlt
    · have ha := lin_A_eq_zero_of_class nt hu hs.ne' he
      have hc : nt.s j ≠ 0 ∧ fhat nt j = u := And.intro hs.ne' he
      rw [ha, if_neg l0, if_neg l0, if_pos e0, if_pos e0, if_pos hc, r0, relu_of_nonneg hs.le,
        relu_of_nonpos (neg_nonpos.2 hs.le), abs_of_pos hs]
      exact ⟨rfl, rfl, by ring⟩
    · have hne : fhat nt j ≠ u := fun he => by rw [he, hu] at hlt; exact lt_irrefl 0 hlt
      have hc : ¬ (nt.s j ≠ 0 ∧ fhat nt j = u) := fun hc => hne hc.2
      have ha := (sign_of_neg_class nt hlt).1 hs
      rw [if_pos ha, if_pos ha, if_neg hc, relu_of_nonneg ha.le]
      exact ⟨rfl, rfl, by ring⟩

/-- **Facet slopes.** On the open facet of a class `u`: `preact k y = Gp_k(y)`, the right
diagonal slope is `τ_k` and the backward rate is `Ω_k(u) - τ_k` (left slope `τ_k - Ω_k(u)`). -/
theorem facet_slopes (nt : ZNet 4 h₁ 3) {u y : Point 4} (hf : OnFacet nt u y) (k : Fin 3) :
    preact nt k y = nt.Gp k y ∧ dPlus nt k y = nt.Tp k ∧
      dMinus nt k y = Omega nt k u - nt.Tp k := by
  refine ⟨?_, ?_, ?_⟩
  · unfold preact ZNet.Gp
    exact Finset.sum_congr rfl fun j _ => congrArg (nt.W k j * ·) (facet_row nt hf j).1
  · unfold dPlus ZNet.Tp
    exact Finset.sum_congr rfl fun j _ => by rw [(facet_row nt hf j).2.1]
  · unfold dMinus Omega ZNet.Tp
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [(facet_row nt hf j).2.2, mul_sub]

/-- **One-sided diagonal slopes at a facet point**: for small `t > 0`,
`preact k (y + t·1) = Gp_k(y) + t τ_k` and `preact k (y - t·1) = Gp_k(y) - t (τ_k - Ω_k(u))`. -/
theorem facet_one_sided (nt : ZNet 4 h₁ 3) {u y : Point 4} (hf : OnFacet nt u y) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, preact nt k (y + diag t) = nt.Gp k y + t * nt.Tp k ∧
      preact nt k (y + diag (-t)) = nt.Gp k y - t * (nt.Tp k - Omega nt k u) := by
  filter_upwards [eventually_rows nt y, self_mem_nhdsWithin] with t hr ht
  intro k
  obtain ⟨e1, e2, e3⟩ := facet_slopes nt hf k
  refine ⟨?_, ?_⟩
  · rw [preact_add_diag nt y ht hr, e1, e2]
  · rw [preact_sub_diag nt y ht hr, e1, e3]
    ring

/-- **F2 facet balance including the zero case** (any first width, three second neurons). -/
theorem facet_balance (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {u y : Point 4}
    (hf : OnFacet nt u y) : ∑ k, nt.d k * facetJ nt u y k = 0 := by
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (diag_kink_zero nt h y)
  obtain ⟨e1, e2, e3⟩ := facet_slopes nt hf k
  rw [e1, e2, e3]
  unfold facetJ kinkJ
  congr 1
  split_ifs <;> ring

/-- The facet balance written with three distinct roles. -/
theorem facet_balance_roles (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x)
    {n m c : Fin 3} (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) {u y : Point 4}
    (hf : OnFacet nt u y) :
    nt.d n * facetJ nt u y n + nt.d m * facetJ nt u y m + nt.d c * facetJ nt u y c = 0 := by
  have e := facet_balance nt h hf
  rw [sum3 _ hnm hnc hmc] at e
  exact e

/-- **F2 facet balance for exact `(7,3)` networks with the roles `n, m, c`.** For the roles of
`C73.max4_7_3_roles` (`τ_n > 0 < d_n`; `β_m > 0 > d_m`; `τ_c = 0 < d_c`) and every point `y`
of the open facet of a class `u`: the one-sided diagonal slopes of every neuron `k` at `y` are
`τ_k` (right) and `τ_k - Ω_k(u)` (left), with `preact k y = Gp_k(y)`, and
`d_n J_n + d_m J_m + d_c J_c = 0`, where `J_k = [Gp_k(y) > 0] Ω_k(u)` if `Gp_k(y) ≠ 0` and
`J_k = σ(τ_k) + σ(Ω_k(u) - τ_k)` if `Gp_k(y) = 0`. -/
theorem facet_balance73 (net : ExactFiber 4 7 3) :
    ∃ n m c : Fin 3, n ≠ m ∧ n ≠ c ∧ m ≠ c ∧
      0 < net.val.toZ.Tp n ∧ 0 < net.val.w₃ n ∧
      0 < net.val.toZ.negIn.Tp m ∧ net.val.w₃ m < 0 ∧
      net.val.toZ.Tp c = 0 ∧ 0 < net.val.w₃ c ∧
      ∀ u y : Point 4, OnFacet net.val.toZ u y →
        (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k,
          preact net.val.toZ k (y + diag t) = net.val.toZ.Gp k y + t * net.val.toZ.Tp k ∧
          preact net.val.toZ k (y + diag (-t)) =
            net.val.toZ.Gp k y - t * (net.val.toZ.Tp k - Omega net.val.toZ k u)) ∧
        net.val.w₃ n * facetJ net.val.toZ u y n + net.val.w₃ m * facetJ net.val.toZ u y m +
          net.val.w₃ c * facetJ net.val.toZ u y c = 0 := by
  obtain ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, -⟩ :=
    WipNormal73z2.C73.max4_7_3_roles net.val net.property
  have hz : ∀ x, net.val.toZ.eval x = Maximum 4 x := net.val.toZ_eval_of_max net.property
  refine ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, fun u y hf =>
    ⟨facet_one_sided net.val.toZ hf, ?_⟩⟩
  exact facet_balance_roles net.val.toZ hz hnm hnc hmc hf

/-! ## Test: `exo w` (the zero case occurs and is needed) -/

/-- Facet point of the `exo w` test. -/
noncomputable def exoY (w : ℝ) : Point 4 := ![0, 1, 1 - w, -w]

/-- Class `-(w e₂ + (1-w) e₃)` of the rows `5, 6` of `exo w`. -/
noncomputable def exoU (w : ℝ) : Point 4 := ![0, 0, -w, -(1 - w)]

lemma exo_fhat5 (w : ℝ) : fhat (exo w).toZ 5 = exoU w := by
  have hs : (exo w).toZ.s 5 = 1 := (exo_sums w).2.2.2.2.2.1
  funext i
  unfold fhat
  rw [hs, div_one]
  fin_cases i
  · show -(0 : ℝ) = 0
    norm_num
  · show -(0 : ℝ) = 0
    norm_num
  · rfl
  · rfl

lemma exo_fhat6 (w : ℝ) : fhat (exo w).toZ 6 = exoU w := by
  have hs : (exo w).toZ.s 6 = -1 := (exo_sums w).2.2.2.2.2.2
  funext i
  unfold fhat
  rw [hs, div_neg, div_one, neg_neg]
  fin_cases i <;> rfl

lemma exo_lin_fhat34 (w : ℝ) :
    lin (fhat (exo w).toZ 3) (exoY w) = -1 ∧ lin (fhat (exo w).toZ 4) (exoY w) = -1 := by
  have hs3 : (exo w).toZ.s 3 = 1 := (exo_sums w).2.2.2.1
  have hs4 : (exo w).toZ.s 4 = -1 := (exo_sums w).2.2.2.2.1
  rw [lin_fhat, lin_fhat, hs3, hs4]
  constructor
  · show -(∑ i, (exo w).W₁ 3 i * exoY w i) / 1 = -1
    rw [Fin.sum_univ_four]
    show -((0 : ℝ) * 0 + 1 * 1 + 0 * (1 - w) + 0 * -w) / 1 = -1
    ring
  · show -(∑ i, (exo w).W₁ 4 i * exoY w i) / -1 = -1
    rw [Fin.sum_univ_four]
    show -((0 : ℝ) * 0 + -1 * 1 + 0 * (1 - w) + 0 * -w) / -1 = -1
    ring

/-- `y = (0, 1, 1-w, -w)` lies on the open facet of the class `u = (0, 0, -w, -(1-w))`. -/
theorem exo_onFacet (w : ℝ) : OnFacet (exo w).toZ (exoU w) (exoY w) := by
  obtain ⟨s0, s1, s2, -, -, -, -⟩ := exo_sums w
  obtain ⟨l3, l4⟩ := exo_lin_fhat34 w
  refine ⟨?_, ?_⟩
  · show ∑ i, exoU w i * exoY w i = 0
    rw [Fin.sum_univ_four]
    show (0 : ℝ) * 0 + 0 * 1 + -w * (1 - w) + -(1 - w) * -w = 0
    ring
  · intro j hj
    fin_cases j
    · exact absurd s0 hj
    · exact absurd s1 hj
    · exact absurd s2 hj
    · exact Or.inr (lt_of_eq_of_lt l3 (by norm_num))
    · exact Or.inr (lt_of_eq_of_lt l4 (by norm_num))
    · exact Or.inl (exo_fhat5 w)
    · exact Or.inl (exo_fhat6 w)

lemma exo_Omega_m (w : ℝ) : Omega (exo w).toZ 1 (exoU w) = 1 := by
  have hs : (exo w).toZ.s 6 = -1 := (exo_sums w).2.2.2.2.2.2
  have p6 : (exo w).toZ.s 6 ≠ 0 ∧ fhat (exo w).toZ 6 = exoU w :=
    ⟨by rw [hs]; norm_num, exo_fhat6 w⟩
  unfold Omega
  rw [Finset.sum_eq_single (6 : Fin 7)]
  · rw [if_pos p6, hs]
    show (1 : ℝ) * |(-1 : ℝ)| = 1
    norm_num
  · intro j _ hj
    have hW : (exo w).toZ.W 1 j = 0 := by
      fin_cases j <;> first | rfl | exact absurd rfl hj
    rw [hW, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma exo_Omega_n (w : ℝ) : Omega (exo w).toZ 0 (exoU w) = 1 := by
  obtain ⟨-, s1, s2, -, -, s5, -⟩ := exo_sums w
  have h5 : (exo w).toZ.s 5 = 1 := s5
  have p5 : (exo w).toZ.s 5 ≠ 0 ∧ fhat (exo w).toZ 5 = exoU w :=
    ⟨by rw [h5]; norm_num, exo_fhat5 w⟩
  have z1 : ¬ ((exo w).toZ.s 1 ≠ 0 ∧ fhat (exo w).toZ 1 = exoU w) := fun hc => hc.1 s1
  have z2 : ¬ ((exo w).toZ.s 2 ≠ 0 ∧ fhat (exo w).toZ 2 = exoU w) := fun hc => hc.1 s2
  unfold Omega
  rw [Finset.sum_eq_single (5 : Fin 7)]
  · rw [if_pos p5, h5]
    show (1 : ℝ) * |(1 : ℝ)| = 1
    norm_num
  · intro j _ hj
    fin_cases j
    · exact zero_mul _
    · exact mul_eq_zero_of_right _ (if_neg z1)
    · exact mul_eq_zero_of_right _ (if_neg z2)
    · exact zero_mul _
    · exact zero_mul _
    · exact absurd rfl hj
    · exact zero_mul _
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma exo_Omega_c (w : ℝ) : Omega (exo w).toZ 2 (exoU w) = 0 := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := exo_sums w
  have h3 : (exo w).toZ.s 3 = 1 := s3
  have h4 : (exo w).toZ.s 4 = -1 := s4
  have h5 : (exo w).toZ.s 5 = 1 := s5
  have h6 : (exo w).toZ.s 6 = -1 := s6
  have n3 : fhat (exo w).toZ 3 ≠ exoU w := by
    intro he
    have h' := congrFun he 1
    unfold fhat at h'
    rw [h3] at h'
    have h'' : -(1 : ℝ) / 1 = 0 := h'
    norm_num at h''
  have n4 : fhat (exo w).toZ 4 ≠ exoU w := by
    intro he
    have h' := congrFun he 1
    unfold fhat at h'
    rw [h4] at h'
    have h'' : -(-1 : ℝ) / -1 = 0 := h'
    norm_num at h''
  have z0 : ¬ ((exo w).toZ.s 0 ≠ 0 ∧ fhat (exo w).toZ 0 = exoU w) := fun hc => hc.1 s0
  have z1 : ¬ ((exo w).toZ.s 1 ≠ 0 ∧ fhat (exo w).toZ 1 = exoU w) := fun hc => hc.1 s1
  have z2 : ¬ ((exo w).toZ.s 2 ≠ 0 ∧ fhat (exo w).toZ 2 = exoU w) := fun hc => hc.1 s2
  have z3 : ¬ ((exo w).toZ.s 3 ≠ 0 ∧ fhat (exo w).toZ 3 = exoU w) := fun hc => n3 hc.2
  have z4 : ¬ ((exo w).toZ.s 4 ≠ 0 ∧ fhat (exo w).toZ 4 = exoU w) := fun hc => n4 hc.2
  have p5 : (exo w).toZ.s 5 ≠ 0 ∧ fhat (exo w).toZ 5 = exoU w :=
    ⟨by rw [h5]; norm_num, exo_fhat5 w⟩
  have p6 : (exo w).toZ.s 6 ≠ 0 ∧ fhat (exo w).toZ 6 = exoU w :=
    ⟨by rw [h6]; norm_num, exo_fhat6 w⟩
  unfold Omega
  rw [Finset.sum_eq_add (5 : Fin 7) 6 (by decide)]
  · rw [if_pos p5, if_pos p6, h5, h6]
    show (-1 : ℝ) * |(1 : ℝ)| + 1 * |(-1 : ℝ)| = 0
    norm_num
  · intro j _ hj
    fin_cases j
    · exact mul_eq_zero_of_right _ (if_neg z0)
    · exact mul_eq_zero_of_right _ (if_neg z1)
    · exact mul_eq_zero_of_right _ (if_neg z2)
    · exact mul_eq_zero_of_right _ (if_neg z3)
    · exact mul_eq_zero_of_right _ (if_neg z4)
    · exact absurd rfl hj.1
    · exact absurd rfl hj.2
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma exo_Gp_n (w : ℝ) : (exo w).toZ.Gp 0 (exoY w) = 1 - w := by
  rw [← (facet_slopes (exo w).toZ (exo_onFacet w) 0).1]
  have e : preact (exo w).toZ 0 (exoY w) =
      (1 - w) * relu (exoY w 2 - exoY w 3) + w * relu (exoY w 3 - exoY w 2) +
        relu (w * exoY w 2 + (1 - w) * exoY w 3) := by
    simp only [preact, Network.toZ, exo, lin, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_succ,
      Matrix.cons_val_two, Matrix.tail_cons]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have e3 : (Fin.succ 2 : Fin 4) = 3 := rfl
    simp only [e3]
    ring_nf
  rw [e]
  have y2 : exoY w 2 = 1 - w := rfl
  have y3 : exoY w 3 = -w := rfl
  rw [y2, y3, show 1 - w - -w = (1 : ℝ) by ring, show -w - (1 - w) = (-1 : ℝ) by ring,
    show w * (1 - w) + (1 - w) * -w = (0 : ℝ) by ring, relu_of_nonneg (zero_le_one' ℝ),
    relu_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0), relu_of_nonneg (le_refl (0 : ℝ))]
  ring

/-- **Test on `exo w`: the zero case occurs.** At `y = (0, 1, 1-w, -w)` on the open facet of
`u = (0, 0, -w, -(1-w))`, the neuron `m` (index 1) has `Gp_m(y) = 0`, `τ_m = 0`,
`Ω_m(u) = 1`, hence `J_m = σ(0) + σ(1) = 1`, while `[Gp_m(y) > 0] Ω_m(u) = 0`. -/
theorem exo_facet_zero_case (w : ℝ) :
    OnFacet (exo w).toZ (exoU w) (exoY w) ∧ (exo w).toZ.Gp 1 (exoY w) = 0 ∧
      (exo w).toZ.Tp 1 = 0 ∧ Omega (exo w).toZ 1 (exoU w) = 1 ∧
      facetJ (exo w).toZ (exoU w) (exoY w) 1 = 1 := by
  obtain ⟨hT, hG⟩ := exo_m_dead w
  have hO := exo_Omega_m w
  refine ⟨exo_onFacet w, hG _, hT, hO, ?_⟩
  rw [facetJ_of_eq _ _ _ _ (hG _), hT, hO, sub_zero, relu_of_nonneg (le_refl (0 : ℝ)),
    relu_of_nonneg (zero_le_one' ℝ), zero_add]

/-- **Test on `exo w`: the zero case is needed.** For `0 ≤ w < 1` the balance without the zero
case (`J_k = [Gp_k(y) > 0] Ω_k(u)` for every `k`) fails at the facet point of
`exo_facet_zero_case`: the sum is `1`. -/
theorem exo_naive_fails (w : ℝ) (h0 : 0 ≤ w) (h1 : w < 1) :
    ∑ k, (exo w).toZ.d k * (if 0 < (exo w).toZ.Gp k (exoY w) then
      Omega (exo w).toZ k (exoU w) else 0) = 1 ∧
    ∑ k, (exo w).toZ.d k * facetJ (exo w).toZ (exoU w) (exoY w) k = 0 := by
  refine ⟨?_, facet_balance (exo w).toZ ((exo w).toZ_eval_of_max (exo_eval w h0 h1.le))
    (exo_onFacet w)⟩
  obtain ⟨-, hG⟩ := exo_m_dead w
  have hw : (0 : ℝ) < 1 - w := by linarith
  rw [sum3 _ (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide)
    (show (1 : Fin 3) ≠ 2 by decide), exo_Gp_n, hG, if_pos hw, if_neg (lt_irrefl (0 : ℝ)),
    exo_Omega_n, exo_Omega_c, ite_self]
  show (1 : ℝ) * 1 + -1 * 0 + 1 * 0 = 1
  norm_num

#print axioms diag_kink_zero
#print axioms facet_slopes
#print axioms facet_one_sided
#print axioms facet_balance
#print axioms facet_balance_roles
#print axioms facet_balance73
#print axioms exo_facet_zero_case
#print axioms exo_naive_fails

end MaxCaterpillar.Fiber.WipRelay73
