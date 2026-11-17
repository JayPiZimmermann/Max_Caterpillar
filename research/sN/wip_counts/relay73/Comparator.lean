import research.sN.wip_counts.relay73.Facets
import research.sN.wip_counts.z5.Far5

/-! # relay73 / Comparator: the `+∞` comparator under `OneGateEnd` (sub-step `a3a` of F3)

For a bias-free network `nt` and a second-hidden-layer neuron `k`, the `+∞` far field splits as
`Gp_k x = L_k·x + Σ_{s_j = 0} W_kj σ(A_j·x)` with the linear part `L_k = Σ_{s_j > 0} W_kj A_j`
(`linPart`, `Gp_split`); the coordinate sum of `L_k` is `τ_k = Tp k` (`sum_linPart`).

`comparator73`: for an exact `(7,3)` network with `OneGateEnd`, with the roles `n, m, c` of
`C73.max4_7_3_roles`,
* `d_c Gp_c = max(x_p,x_q) - max(x_r,x_s)` for a perfect matching `{p,q},{r,s}`, and
* `d_n Gp_n + d_m π_m(Gp_m) = max(x_r,x_s)`, where `π_m(G) = pick τ_m G σ(G)` is the
  contribution of `m` to the `+∞` far-field identity.

Proof: `OneGateAt m` makes `π_m(Gp_m) = e·Gp_m` with `e ∈ {0,1}`, so the far-field identity
`max = d_n Gp_n + d_m π_m(Gp_m) + d_c σ(Gp_c)` (`max_eq_plus`) is a one-gate identity whose gate
`d_c Gp_c` is a hinge sum over zero-sum rows: the zero-sum rows of `c` and the two rows `±L_c`
(`τ_c = 0`). `WipZ5.one_gate_comparator` classifies the gate.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipRelay73

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73

variable {h₁ : ℕ}

/-! ## Splitting the far field into its linear part and its zero-sum hinges -/

/-- The linear part `L_k = Σ_{s_j > 0} W_kj A_j` of `Gp_k`. -/
noncomputable def linPart (nt : ZNet 4 h₁ 3) (k : Fin 3) : Point 4 :=
  fun i => ∑ j, nt.W k j * (if 0 < nt.s j then nt.A j i else 0)

/-- The weights of `k` on the zero-sum rows. -/
noncomputable def zeroW (nt : ZNet 4 h₁ 3) (k : Fin 3) : Fin h₁ → ℝ :=
  fun j => if nt.s j = 0 then nt.W k j else 0

lemma lin_linPart (nt : ZNet 4 h₁ 3) (k : Fin 3) (x : Point 4) :
    lin (linPart nt k) x = ∑ j, nt.W k j * (if 0 < nt.s j then lin (nt.A j) x else 0) := by
  unfold lin linPart
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : 0 < nt.s j
  · simp only [if_pos h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [if_neg h, mul_zero, zero_mul, Finset.sum_const_zero]

lemma sum_linPart (nt : ZNet 4 h₁ 3) (k : Fin 3) : ∑ i, linPart nt k i = nt.Tp k := by
  unfold linPart ZNet.Tp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
  · rw [pick_neg hs]
    simp only [if_neg (not_lt.2 hs.le), Finset.sum_const_zero]
  · rw [pick_zero hs]
    simp only [if_neg (show ¬ (0 : ℝ) < nt.s j by rw [hs]; exact lt_irrefl 0),
      Finset.sum_const_zero]
  · rw [pick_pos hs]
    simp only [if_pos hs]
    rfl

lemma pick_split (W s l : ℝ) :
    W * pick s l (relu l) = W * (if 0 < s then l else 0) + (if s = 0 then W else 0) * relu l := by
  rcases lt_trichotomy s 0 with hs | hs | hs
  · rw [pick_neg hs, if_neg (not_lt.2 hs.le), if_neg hs.ne]
    ring
  · rw [pick_zero hs, if_neg (by rw [hs]; exact lt_irrefl 0), if_pos hs]
    ring
  · rw [pick_pos hs, if_pos hs, if_neg hs.ne']
    ring

/-- `Gp_k x = L_k·x + Σ_{s_j = 0} W_kj σ(A_j·x)`. -/
lemma Gp_split (nt : ZNet 4 h₁ 3) (k : Fin 3) (x : Point 4) :
    nt.Gp k x = lin (linPart nt k) x + WipZ5.hs nt.A (zeroW nt k) x := by
  rw [lin_linPart]
  unfold ZNet.Gp WipZ5.hs zeroW
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => pick_split _ _ _

/-! ## The one-gate form of the `+∞` far field -/

/-- Gate rows: the first-layer rows and `±L_c`. -/
noncomputable def gateA (nt : ZNet 4 7 3) (c : Fin 3) : Fin (7 + 2) → Point 4 :=
  Fin.append nt.A ![linPart nt c, -linPart nt c]

/-- Gate weights: `d_c` times the zero-sum weights of `c`, and `±d_c` on `±L_c`. -/
noncomputable def gateW (nt : ZNet 4 7 3) (c : Fin 3) (dc : ℝ) : Fin (7 + 2) → ℝ :=
  Fin.append (fun j => dc * zeroW nt c j) ![dc, -dc]

/-- Shallow weights, padded by zeros on `±L_c`. -/
noncomputable def padV (V : Fin 7 → ℝ) : Fin (7 + 2) → ℝ := Fin.append V ![0, 0]

lemma hs_gate (nt : ZNet 4 7 3) (c : Fin 3) (dc : ℝ) (x : Point 4) :
    WipZ5.hs (gateA nt c) (gateW nt c dc) x = dc * nt.Gp c x := by
  unfold WipZ5.hs gateA gateW
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, lin_neg_left]
  rw [Gp_split nt c x]
  have hu := relu_sub_relu_neg (lin (linPart nt c) x)
  have e : ∑ j : Fin 7, dc * zeroW nt c j * relu (lin (nt.A j) x) =
      dc * WipZ5.hs nt.A (zeroW nt c) x := by
    unfold WipZ5.hs
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  linear_combination dc * hu

lemma hs_pad (nt : ZNet 4 7 3) (c : Fin 3) (V : Fin 7 → ℝ) (x : Point 4) :
    WipZ5.hs (gateA nt c) (padV V) x = WipZ5.hs nt.A V x := by
  unfold WipZ5.hs gateA padV
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, zero_mul, add_zero]

lemma gate_rows_zero_sum (nt : ZNet 4 7 3) (c : Fin 3) (hTc : nt.Tp c = 0) (dc : ℝ) :
    ∀ j, gateW nt c dc j ≠ 0 → ∑ i, gateA nt c j i = 0 := by
  intro j
  refine Fin.addCases (fun j hj => ?_) (fun i hi => ?_) j
  · unfold gateW at hj
    unfold gateA
    rw [Fin.append_left] at hj ⊢
    unfold zeroW at hj
    by_cases hs : nt.s j = 0
    · exact hs
    · rw [if_neg hs, mul_zero] at hj
      exact absurd rfl hj
  · unfold gateA
    rw [Fin.append_right]
    fin_cases i
    · show ∑ i, linPart nt c i = 0
      rw [sum_linPart, hTc]
    · show ∑ i, (-linPart nt c) i = 0
      simp only [Pi.neg_apply, Finset.sum_neg_distrib]
      rw [sum_linPart, hTc, neg_zero]

/-- Under `OneGateAt m` the contribution `π_m(Gp_m) = pick τ_m Gp_m σ(Gp_m)` of `m` to the
`+∞` far-field identity is `e·Gp_m` with `e ∈ {0, 1}`. -/
lemma pick_eq_smul_of_oneGateAt (nt : ZNet 4 7 3) (m : Fin 3) (h : OneGateAt nt m) :
    ∃ e : ℝ, (e = 0 ∨ e = 1) ∧
      ∀ x, pick (nt.Tp m) (nt.Gp m x) (relu (nt.Gp m x)) = e * nt.Gp m x := by
  rcases h with hT | ⟨hT, hpos | hneg⟩
  · rcases lt_or_gt_of_ne hT with h | h
    · exact ⟨0, Or.inl rfl, fun x => by rw [pick_neg h, zero_mul]⟩
    · exact ⟨1, Or.inr rfl, fun x => by rw [pick_pos h, one_mul]⟩
  · exact ⟨1, Or.inr rfl, fun x => by rw [pick_zero hT, relu_of_nonneg (hpos x), one_mul]⟩
  · exact ⟨0, Or.inl rfl, fun x => by rw [pick_zero hT, relu_of_nonpos (hneg x), zero_mul]⟩

/-- **F3, comparator part (`a3a`).** For an exact `(7,3)` network with `OneGateEnd`, with the
roles `n, m, c` of `C73.max4_7_3_roles`: `d_c Gp_c = max(x_p,x_q) - max(x_r,x_s)` for a perfect
matching, and `d_n Gp_n + d_m π_m(Gp_m) = max(x_r,x_s)`. -/
theorem comparator73 (net : ExactFiber 4 7 3) (h1 : OneGateEnd net) :
    ∃ n m c : Fin 3, n ≠ m ∧ n ≠ c ∧ m ≠ c ∧
      0 < net.val.toZ.Tp n ∧ 0 < net.val.w₃ n ∧
      0 < net.val.toZ.negIn.Tp m ∧ net.val.w₃ m < 0 ∧
      net.val.toZ.Tp c = 0 ∧ 0 < net.val.w₃ c ∧ OneGateAt net.val.toZ m ∧
      ∃ p q r s : Fin 4, p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
        (∀ x, net.val.w₃ c * net.val.toZ.Gp c x = max (x p) (x q) - max (x r) (x s)) ∧
        (∀ x, net.val.w₃ n * net.val.toZ.Gp n x + net.val.w₃ m *
          pick (net.val.toZ.Tp m) (net.val.toZ.Gp m x) (relu (net.val.toZ.Gp m x)) =
          max (x r) (x s)) := by
  obtain ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, -⟩ :=
    WipNormal73z2.C73.max4_7_3_roles net.val net.property
  set nt := net.val.toZ
  have hz : ∀ x, nt.eval x = Maximum 4 x := net.val.toZ_eval_of_max net.property
  have hog : OneGateAt nt m := h1 m hdm
  have hdc' : 0 < nt.d c := hdc
  obtain ⟨e, -, he⟩ := pick_eq_smul_of_oneGateAt nt m hog
  have hplus : ∀ x, Maximum 4 x = nt.d n * nt.Gp n x +
      nt.d m * pick (nt.Tp m) (nt.Gp m x) (relu (nt.Gp m x)) + nt.d c * relu (nt.Gp c x) :=
    max_eq_plus nt hz hnm hnc hmc hTn hTc
  let V : Fin 7 → ℝ := fun j => nt.d n * zeroW nt n j + nt.d m * e * zeroW nt m j
  have hV : ∀ x, WipZ5.hs nt.A V x = nt.d n * WipZ5.hs nt.A (zeroW nt n) x +
      nt.d m * e * WipZ5.hs nt.A (zeroW nt m) x := by
    intro x
    unfold WipZ5.hs
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hOG : WipZ5.OneGate (gateA nt c) (gateW nt c (nt.d c)) (padV V)
      (nt.d n • linPart nt n + (nt.d m * e) • linPart nt m) := by
    intro x
    rw [hs_gate, hs_pad, hV, relu_mul_pos hdc', hplus x, he x, Gp_split nt n x,
      Gp_split nt m x, lin_add_left, lin_smul_left, lin_smul_left]
    ring
  obtain ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, hΦ⟩ :=
    WipZ5.one_gate_comparator hOG (gate_rows_zero_sum nt c hTc (nt.d c))
  have hcomp : ∀ x, nt.d c * nt.Gp c x = max (x p) (x q) - max (x r) (x s) := fun x => by
    rw [← hs_gate]
    exact hΦ x
  refine ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, hog, p, q, r, s, hpq, hpr, hps,
    hqr, hqs, hrs, hcomp, fun x => ?_⟩
  have e1 := hplus x
  rw [← relu_mul_pos hdc', hcomp x, WipZ5.max4_pqrs p q r s hpq hpr hps hqr hqs hrs x,
    WipZ5.max_eq_relu_add' (max (x p) (x q)) (max (x r) (x s))] at e1
  show nt.d n * nt.Gp n x + nt.d m * pick (nt.Tp m) (nt.Gp m x) (relu (nt.Gp m x)) =
    max (x r) (x s)
  linarith

/-! ## Test: `exo w` -/

/-- The comparator of `exo w` (index `c = 2`): `Gp_c = max(x₀,x₁) - max(x₂,x₃)`. -/
theorem exo_comparator (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    ∃ n m c : Fin 3, n ≠ m ∧ n ≠ c ∧ m ≠ c ∧
      0 < (exo w).toZ.Tp n ∧ 0 < (exo w).w₃ n ∧
      0 < (exo w).toZ.negIn.Tp m ∧ (exo w).w₃ m < 0 ∧
      (exo w).toZ.Tp c = 0 ∧ 0 < (exo w).w₃ c ∧ OneGateAt (exo w).toZ m ∧
      ∃ p q r s : Fin 4, p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
        (∀ x, (exo w).w₃ c * (exo w).toZ.Gp c x = max (x p) (x q) - max (x r) (x s)) :=
  by
    obtain ⟨n, m, c, hnm, hnc, hmc, a1, a2, a3, a4, a5, a6, a7, p, q, r, s, b1, b2, b3, b4, b5, b6,
      hc, -⟩ := comparator73 (exoFiber w h0 h1) (exo_oneGateEnd w h0 h1)
    exact ⟨n, m, c, hnm, hnc, hmc, a1, a2, a3, a4, a5, a6, a7, p, q, r, s, b1, b2, b3, b4, b5, b6,
      hc⟩

end MaxCaterpillar.Fiber.WipRelay73

#print axioms MaxCaterpillar.Fiber.WipRelay73.Gp_split
#print axioms MaxCaterpillar.Fiber.WipRelay73.comparator73
#print axioms MaxCaterpillar.Fiber.WipRelay73.exo_comparator
