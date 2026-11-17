import research.sN.wip_counts.z5.Far5

/-! # z5 / Comp5: the comparison neuron of an exact network in the stratum `(1,5,1)`

`z5_comparator` : the comparison neuron `c` has zero weight on both carrier rows and
`d_c · G_c = max(x_p,x_q) - max(x_r,x_s)` for a perfect matching `{p,q},{r,s}`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73

/-- Shallow functions over the rows of `nt`. -/
def Sh (nt : ZNet 4 7 3) (f : Point 4 → ℝ) : Prop :=
  ∃ (c0 : Point 4) (V : Fin 7 → ℝ), ∀ x, f x = lin c0 x + hs nt.A V x

section Sh

variable {nt : ZNet 4 7 3}

lemma Sh.add {f g : Point 4 → ℝ} (hf : Sh nt f) (hg : Sh nt g) : Sh nt (fun x => f x + g x) := by
  obtain ⟨c1, V1, h1⟩ := hf
  obtain ⟨c2, V2, h2⟩ := hg
  refine ⟨c1 + c2, fun j => V1 j + V2 j, fun x => ?_⟩
  show f x + g x = _
  rw [h1, h2, lin_add_left, hs_add]
  ring

lemma Sh.smul {f : Point 4 → ℝ} (hf : Sh nt f) (a : ℝ) : Sh nt (fun x => a * f x) := by
  obtain ⟨c1, V1, h1⟩ := hf
  refine ⟨a • c1, fun j => a * V1 j, fun x => ?_⟩
  show a * f x = _
  rw [h1, lin_smul_left, hs_smul]
  ring

lemma Sh.zero : Sh nt (fun _ => 0) := ⟨0, fun _ => 0, fun x => by rw [lin_zero_left, hs_zero]; ring⟩

lemma Sh.congr {f g : Point 4 → ℝ} (hf : Sh nt f) (h : ∀ x, f x = g x) : Sh nt g := by
  obtain ⟨c1, V1, h1⟩ := hf
  exact ⟨c1, V1, fun x => by rw [← h, h1]⟩

lemma Sh_lin (c : Point 4) : Sh nt (lin c) := ⟨c, fun _ => 0, fun x => by rw [hs_zero]; ring⟩

lemma Sh_hs (V : Fin 7 → ℝ) : Sh nt (hs nt.A V) := ⟨0, V, fun x => by rw [lin_zero_left]; ring⟩

end Sh

variable {nt : ZNet 4 7 3} (D : Z5Data nt)

lemma Sh_Gp (k : Fin 3) : Sh nt (nt.Gp k) :=
  ((Sh_lin (nt.W k D.a • nt.A D.a)).add (Sh_hs (zW nt k))).congr fun x => by
    rw [Gp_decomp D, lin_smul_left]

lemma Sh_Gm (k : Fin 3) : Sh nt (Gm nt k) :=
  ((Sh_lin (nt.W k D.b • nt.A D.b)).add (Sh_hs (zW nt k))).congr fun x => by
    rw [Gm_decomp D, lin_smul_left]

lemma Sh_pick {G : Point 4 → ℝ} (hG : Sh nt G) {T : ℝ} (hT : T ≠ 0) (d : ℝ) :
    Sh nt (fun x => d * pick T (G x) (relu (G x))) := by
  rcases lt_or_gt_of_ne hT with h | h
  · exact Sh.zero.congr fun x => by rw [pick_neg h, mul_zero]
  · exact (hG.smul d).congr fun x => by rw [pick_pos h]

/-- From a shallow part plus a positive multiple of the comparison gate to the gate. -/
theorem gate_of_sh {f : Point 4 → ℝ} (hf : Sh nt f) {dc : ℝ} (hdc : 0 < dc) (k : Fin 3)
    (hid : ∀ x, Maximum 4 x = f x + dc * relu (hs nt.A (zW nt k) x)) :
    ∃ p q r s : Fin 4, p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
      ∀ x, dc * hs nt.A (zW nt k) x = max (x p) (x q) - max (x r) (x s) := by
  obtain ⟨c0, V, hV⟩ := hf
  have hog : OneGate nt.A (fun j => dc * zW nt k j) V c0 := by
    intro x
    rw [hid x, hV x, hs_smul, relu_mul_pos hdc]
  obtain ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, hΦ⟩ :=
    one_gate_comparator hog (zW_sum nt k dc)
  exact ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, fun x => by rw [← hs_smul]; exact hΦ x⟩

lemma Gp_diag (k : Fin 3) (x : Point 4) (t : ℝ) :
    nt.Gp k (x + diag t) = nt.Gp k x + t * nt.Tp k := by
  rw [Gp_decomp D, Gp_decomp D, hs_zW_diag, lin_diag_a D, Tp_eq D]
  ring

lemma eval_pos' (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3} (hnm : n ≠ m)
    (hnc : n ≠ c) (hmc : m ≠ c) (x : Point 4) (hx : 0 < lin (nt.A D.a) x) :
    Maximum 4 x = nt.d n * relu (nt.Gp n x) + nt.d m * relu (nt.Gp m x) +
      nt.d c * relu (nt.Gp c x) := by
  rw [← h x, eval_eq_preact, sum3 _ hnm hnc hmc, preact_pos D n x hx, preact_pos D m x hx,
    preact_pos D c x hx]

lemma eval_neg' (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3} (hnm : n ≠ m)
    (hnc : n ≠ c) (hmc : m ≠ c) (x : Point 4) (hx : lin (nt.A D.a) x < 0) :
    Maximum 4 x = nt.d n * relu (Gm nt n x) + nt.d m * relu (Gm nt m x) +
      nt.d c * relu (Gm nt c x) := by
  rw [← h x, eval_eq_preact, sum3 _ hnm hnc hmc, preact_neg D n x hx, preact_neg D m x hx,
    preact_neg D c x hx]

/-- **Kink condition.** If `Tp m ≥ 0`, then `Gp n ≥ 0` on the half-space `a·x > 0`. -/
lemma Gp_n_nonneg (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3} (hnm : n ≠ m)
    (hnc : n ≠ c) (hmc : m ≠ c) (hTn : 0 < nt.Tp n) (hdn : 0 < nt.d n) (hdm : nt.d m < 0)
    (hTc : nt.Tp c = 0) (hTm : 0 ≤ nt.Tp m) (x : Point 4) (hx : 0 < lin (nt.A D.a) x) :
    0 ≤ nt.Gp n x := by
  have key : ∀ t : ℝ, 0 ≤ t → nt.d n * relu (nt.Gp n x + t * nt.Tp n) +
      nt.d m * relu (nt.Gp m x + t * nt.Tp m) =
      nt.d n * (nt.Gp n x + t * nt.Tp n) +
      nt.d m * pick (nt.Tp m) (nt.Gp m x + t * nt.Tp m) (relu (nt.Gp m x + t * nt.Tp m)) := by
    intro t ht
    have hx' : 0 < lin (nt.A D.a) (x + diag t) := by
      rw [lin_diag_a D]; nlinarith [D.hsa]
    have e1 := eval_pos' D h hnm hnc hmc (x + diag t) hx'
    have e2 := max_eq_plus nt h hnm hnc hmc hTn hTc (x + diag t)
    rw [Gp_diag D, Gp_diag D, Gp_diag D, hTc, mul_zero, add_zero] at e1 e2
    linarith
  have hslope : nt.d n * nt.Tp n + nt.d m * pick (nt.Tp m) (nt.Tp m) 0 = 1 := by
    have hs := (nt.max_plus h).1
    unfold ZNet.slope at hs
    rw [sum3 (fun k => nt.d k * pick (nt.Tp k) (nt.Tp k) 0) hnm hnc hmc] at hs
    rw [pick_pos hTn, hTc, pick_zero rfl, mul_zero, add_zero] at hs
    exact hs
  by_contra hneg
  push_neg at hneg
  rcases lt_or_eq_of_le hTm with hTm' | hTm'
  · -- `Tp m > 0`
    rw [pick_pos hTm'] at hslope
    have k0 := key 0 le_rfl
    simp only [zero_mul, add_zero] at k0
    rw [pick_pos hTm', relu_of_nonpos hneg.le] at k0
    have hgm : nt.Gp m x < 0 := by
      by_contra hgm
      push_neg at hgm
      rw [relu_of_nonneg hgm] at k0
      have : nt.d n * nt.Gp n x < 0 := mul_neg_of_pos_of_neg hdn hneg
      linarith
    rw [relu_of_nonpos hgm.le] at k0
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (-nt.Gp n x / (2 * nt.Tp n))
        (-nt.Gp m x / (2 * nt.Tp m)) := ⟨_, rfl⟩
    have hδ1 : δ ≤ -nt.Gp n x / (2 * nt.Tp n) := by rw [hδ]; exact min_le_left _ _
    have hδ2 : δ ≤ -nt.Gp m x / (2 * nt.Tp m) := by rw [hδ]; exact min_le_right _ _
    have hδ0 : 0 < δ := by
      rw [hδ]
      exact lt_min (div_pos (by linarith) (by linarith)) (div_pos (by linarith) (by linarith))
    have b1 : nt.Gp n x + δ * nt.Tp n < 0 := by
      have := (le_div_iff (by linarith : (0 : ℝ) < 2 * nt.Tp n)).1 hδ1
      nlinarith
    have b2 : nt.Gp m x + δ * nt.Tp m < 0 := by
      have := (le_div_iff (by linarith : (0 : ℝ) < 2 * nt.Tp m)).1 hδ2
      nlinarith
    have k1 := key δ hδ0.le
    rw [pick_pos hTm', relu_of_nonpos b1.le, relu_of_nonpos b2.le] at k1
    have : δ * (nt.d n * nt.Tp n + nt.d m * nt.Tp m) = 0 := by linarith
    rw [hslope, mul_one] at this
    linarith
  · -- `Tp m = 0`
    have k0 := key 0 le_rfl
    simp only [zero_mul, add_zero] at k0
    rw [← hTm', pick_zero rfl, relu_of_nonpos hneg.le] at k0
    have : nt.d n * nt.Gp n x < 0 := mul_neg_of_pos_of_neg hdn hneg
    linarith

/-- **Kink condition, hinge form.** -/
lemma hinge_n_nonneg (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3} (hnm : n ≠ m)
    (hnc : n ≠ c) (hmc : m ≠ c) (hTn : 0 < nt.Tp n) (hdn : 0 < nt.d n) (hdm : nt.d m < 0)
    (hTc : nt.Tp c = 0) (hTm : 0 ≤ nt.Tp m) (x : Point 4) : 0 ≤ hs nt.A (zW nt n) x := by
  by_contra hZ
  push_neg at hZ
  have hW : 0 < nt.W n D.a := by
    rw [Tp_eq D n] at hTn
    by_contra hW
    push_neg at hW
    have := mul_nonpos_of_nonpos_of_nonneg hW D.hsa.le
    linarith
  set Z := hs nt.A (zW nt n) x with hZdef
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (-Z / (2 * nt.W n D.a) - lin (nt.A D.a) x) / nt.s D.a :=
    ⟨_, rfl⟩
  have hl : lin (nt.A D.a) (x + diag t) = -Z / (2 * nt.W n D.a) := by
    rw [lin_diag_a D, ht, div_mul_cancel _ D.hsa.ne']
    ring
  have hpos : 0 < lin (nt.A D.a) (x + diag t) := by
    rw [hl]
    exact div_pos (by linarith) (by linarith)
  have hg := Gp_n_nonneg D h hnm hnc hmc hTn hdn hdm hTc hTm (x + diag t) hpos
  rw [Gp_decomp D, hs_zW_diag, hl, ← hZdef] at hg
  have : nt.W n D.a * (-Z / (2 * nt.W n D.a)) = -Z / 2 := by
    field_simp
    ring
  linarith

end MaxCaterpillar.Fiber.WipZ5
