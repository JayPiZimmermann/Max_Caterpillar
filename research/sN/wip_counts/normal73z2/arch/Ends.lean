import research.sN.wip_counts.normal73z2.arch.TwoRows

/-! # The two far-field identities of an exact network with three second-hidden-layer neurons

For a bias-free network `nt` and a second-hidden-layer neuron `k`:

* `nt.Gp k x` (library) is the intercept of the `k`-th preactivation along `x + t·1`,
  `t → +∞` (positive-sum rows linear, negative-sum rows dead, zero-sum rows unchanged);
* `Gm nt k x := nt.negIn.Gp k (-x)` is the intercept along `x - t·1`, `t → +∞`
  (negative-sum rows linear, positive-sum rows dead), `Gm_eq`.

Results:
* `max_eq_plus`, `max_eq_minus` : for an exact network with the three roles
  (`n`: `Tp n > 0`; `c`: `Tp c = 0`; `m`: `negIn.Tp m > 0`) the maximum equals the explicit
  three-term far-field expressions at `+∞` and at `-∞`.
* `Gp_sub_Gm` : `Gp k - Gm k` is a linear form (`ellD`).
* `preact_eq_Gp_add`, `preact_eq_Gm_add` : the full preactivation is `Gp k` (resp. `Gm k`) plus
  relus of forms whose coordinate sum is negative (resp. positive).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipNormal73z2.R1S73

open BigOperators
open MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipNormal73z2.C73

variable {N h₁ h₂ : ℕ}

/-- Far-field intercept at `-∞`, as a function of `x`. -/
noncomputable def Gm (nt : ZNet N h₁ h₂) (k : Fin h₂) (x : Point N) : ℝ := nt.negIn.Gp k (-x)

lemma Gm_eq (nt : ZNet N h₁ h₂) (k : Fin h₂) (x : Point N) :
    Gm nt k x = ∑ j, nt.W k j * pick (-nt.s j) (lin (nt.A j) x) (relu (lin (nt.A j) x)) := by
  unfold Gm ZNet.Gp
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : lin (nt.negIn.A j) (-x) = lin (nt.A j) x := by
    show lin (-nt.A j) (-x) = _
    rw [lin_neg_left, lin_neg_right, neg_neg]
  rw [h1, nt.negIn_s]
  rfl

/-- The full second-hidden-layer preactivation of a bias-free network. -/
noncomputable def preact (nt : ZNet N h₁ h₂) (k : Fin h₂) (x : Point N) : ℝ :=
  ∑ j, nt.W k j * relu (lin (nt.A j) x)

lemma eval_eq_preact (nt : ZNet N h₁ h₂) (x : Point N) :
    nt.eval x = ∑ k, nt.d k * relu (preact nt k x) := rfl

lemma univ_eq3 : ∀ n m c : Fin 3, n ≠ m → n ≠ c → m ≠ c →
    (Finset.univ : Finset (Fin 3)) = {n, m, c} := by
  decide

lemma sum3 (f : Fin 3 → ℝ) {n m c : Fin 3} (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) :
    ∑ k, f k = f n + f m + f c := by
  have h1 : n ∉ ({m, c} : Finset (Fin 3)) := by simp [hnm, hnc]
  rw [univ_eq3 n m c hnm hnc hmc, Finset.sum_insert h1, Finset.sum_pair hmc]
  ring

lemma pick_pos {s : ℝ} (hs : 0 < s) (u v : ℝ) : pick s u v = u := by
  simp [pick, hs]

lemma pick_zero {s : ℝ} (hs : s = 0) (u v : ℝ) : pick s u v = v := by
  simp [pick, hs]

lemma pick_neg {s : ℝ} (hs : s < 0) (u v : ℝ) : pick s u v = 0 := by
  simp [pick, hs, not_lt.2 hs.le]

/-- **Far field at `+∞`** for an exact network with the roles `n` (`Tp n > 0`) and `c`
(`Tp c = 0`); the third neuron `m` contributes according to the sign of `Tp m`. -/
theorem max_eq_plus (net : ZNet 4 h₁ 3) (h : ∀ x, net.eval x = Maximum 4 x)
    {n m c : Fin 3} (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c)
    (hTn : 0 < net.Tp n) (hTc : net.Tp c = 0) (x : Point 4) :
    Maximum 4 x = net.d n * net.Gp n x +
      net.d m * pick (net.Tp m) (net.Gp m x) (relu (net.Gp m x)) +
      net.d c * relu (net.Gp c x) := by
  rw [(net.max_plus h).2 x]
  unfold ZNet.rest
  have e := sum3 (fun k => net.d k * pick (net.Tp k) (net.Gp k x) (relu (net.Gp k x)))
    hnm hnc hmc
  dsimp only at e
  rw [e, pick_pos hTn, pick_zero hTc]

/-- **Far field at `-∞`** for an exact network with the role `m` (`negIn.Tp m > 0`). -/
theorem max_eq_minus (net : ZNet 4 h₁ 3) (h : ∀ x, net.eval x = Maximum 4 x)
    {n m c : Fin 3} (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c)
    (hTm : 0 < net.negIn.Tp m) (x : Point 4) :
    Maximum 4 x = net.d n * pick (net.negIn.Tp n) (Gm net n x) (relu (Gm net n x)) +
      net.d m * Gm net m x +
      net.d c * pick (net.negIn.Tp c) (Gm net c x) (relu (Gm net c x)) := by
  rw [(net.max_minus h).2 x]
  unfold ZNet.rest
  have e := sum3 (fun k => net.negIn.d k * pick (net.negIn.Tp k) (net.negIn.Gp k (-x))
    (relu (net.negIn.Gp k (-x)))) hnm hnc hmc
  dsimp only at e
  rw [e, pick_pos hTm]
  rfl

/-- The sign selector: `1`, `-1`, `0` for positive, negative, zero coordinate sum. -/
noncomputable def sgnSel (s : ℝ) : ℝ := pick s 1 0 - pick (-s) 1 0

/-- The linear form `Gp k - Gm k`. -/
noncomputable def ellD (nt : ZNet N h₁ h₂) (k : Fin h₂) : Point N :=
  fun i => ∑ j, nt.W k j * sgnSel (nt.s j) * nt.A j i

lemma pick_sub_pick_neg (s l r : ℝ) :
    pick s l r - pick (-s) l r = sgnSel s * l := by
  rcases lt_trichotomy s 0 with hs | hs | hs
  · rw [sgnSel, pick_neg hs, pick_neg hs, pick_pos (neg_pos.2 hs), pick_pos (neg_pos.2 hs)]
    ring
  · have hs' : -s = 0 := by rw [hs, neg_zero]
    rw [sgnSel, pick_zero hs, pick_zero hs, pick_zero hs', pick_zero hs']
    ring
  · rw [sgnSel, pick_pos hs, pick_pos hs, pick_neg (neg_neg_of_pos hs),
      pick_neg (neg_neg_of_pos hs)]
    ring

/-- **The two far-field intercepts differ by a linear form.** -/
theorem Gp_sub_Gm (nt : ZNet N h₁ h₂) (k : Fin h₂) (x : Point N) :
    nt.Gp k x - Gm nt k x = lin (ellD nt k) x := by
  rw [Gm_eq]
  unfold ZNet.Gp
  rw [← Finset.sum_sub_distrib]
  have hr : lin (ellD nt k) x = ∑ j, nt.W k j * (sgnSel (nt.s j) * lin (nt.A j) x) := by
    unfold lin ellD
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hr]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub, pick_sub_pick_neg]

/-- **Decomposition at `+∞`**: preactivation = `Gp` + relus of negative-sum forms. -/
theorem preact_eq_Gp_add (nt : ZNet N h₁ h₂) (k : Fin h₂) (x : Point N) :
    preact nt k x = nt.Gp k x + ∑ j, nt.W k j *
      (pick (nt.s j) (relu (-lin (nt.A j) x)) 0 + pick (-nt.s j) (relu (lin (nt.A j) x)) 0) := by
  unfold preact ZNet.Gp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hu := relu_sub_relu_neg (lin (nt.A j) x)
  rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
  · rw [pick_neg hs, pick_neg hs, pick_pos (neg_pos.2 hs)]
    ring
  · have hs' : -nt.s j = 0 := by rw [hs, neg_zero]
    rw [pick_zero hs, pick_zero hs, pick_zero hs']
    ring
  · rw [pick_pos hs, pick_pos hs, pick_neg (neg_neg_of_pos hs)]
    linear_combination nt.W k j * hu

/-- **Decomposition at `-∞`**: preactivation = `Gm` + relus of positive-sum forms. -/
theorem preact_eq_Gm_add (nt : ZNet N h₁ h₂) (k : Fin h₂) (x : Point N) :
    preact nt k x = Gm nt k x + ∑ j, nt.W k j *
      (pick (-nt.s j) (relu (-lin (nt.A j) x)) 0 + pick (nt.s j) (relu (lin (nt.A j) x)) 0) := by
  rw [Gm_eq]
  unfold preact
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hu := relu_sub_relu_neg (lin (nt.A j) x)
  rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
  · rw [pick_neg hs, pick_pos (neg_pos.2 hs), pick_pos (neg_pos.2 hs)]
    linear_combination nt.W k j * hu
  · have hs' : -nt.s j = 0 := by rw [hs, neg_zero]
    rw [pick_zero hs, pick_zero hs', pick_zero hs']
    ring
  · rw [pick_pos hs, pick_neg (neg_neg_of_pos hs), pick_neg (neg_neg_of_pos hs)]
    ring

end MaxCaterpillar.Fiber.WipNormal73z2.R1S73
