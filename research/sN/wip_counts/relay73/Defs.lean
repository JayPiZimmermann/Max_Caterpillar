import research.sN.wip_counts.normal73z2.arch.Roles
import MaxCaterpillar.Frontier.Constructions
import MaxCaterpillar.Fiber.Basic

/-! # relay73 / Defs: shared definitions of the `(7,3)` relay, lane A

* `CForm` : the comparator form (shared interface, copied verbatim).
* `OneGateAt nt m` : for a bias-free network `nt` and a second-hidden-layer neuron `m`, the
  diagonal slope `τ_m = nt.Tp m` at `+∞` is nonzero, or it is zero and the `+∞` far field
  `Gp_m = nt.Gp m` has constant sign.
* `OneGateEnd net` ("effective one-gate `+∞` end") : `OneGateAt net.val.toZ m` for every
  second-hidden-layer neuron `m` with negative output weight. In an exact `(7,3)` network this
  neuron is unique and it is the role `m` of `C73.max4_7_3_roles` (`exists_unique_neg_weight`,
  `oneGateEnd_iff_role`), so the definition does not depend on a choice of roles.
  Its negation is the residual R1 ("genuine two-gate") of `z4/NOTES.md`.
* Test networks:
  - `exo w` (`0 ≤ w ≤ 1`, ported from the `z34` probe): three zero-sum first rows; its neuron
    `m` (index 1) reads only the negative-sum row `-(w x₂ + (1-w) x₃)`, so `τ_m = 0` and
    `Gp_m ≡ 0`. Hence `exo w` satisfies `OneGateEnd` for every `w` (`exo_oneGateEnd`); it is
    NOT an instance of `¬ OneGateEnd`. It is already in comparator form (`exo_cform`).
  - `ex4`: the `z = 4` example with first rows `x₀-x₁, x₂-x₃, x₁-x₃, x₃-x₁, x₃, -x₃, x₀` and
    `c = σ(x₀-x₁) + σ(x₁-x₃) - σ(x₃-x₁) - σ(x₂-x₃)`, `n = σ(x₂-x₃) + σ(x₃)`, `m = σ(-x₃)`.
    It is exact (`ex4_eval`), has four zero-sum rows (`ex4_z4`), satisfies `OneGateEnd`
    (`ex4_oneGateEnd`) and is in comparator form (`ex4_cform`).
* `defs_check` bundles the well-definedness statement and the example facts.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipRelay73

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber

def CForm (net : Network 4 7 3) : Prop :=
  net.HasZeroBiases ∧ ∃ (c : Fin 3) (j0 k0 : Fin 7) (ca cb μ : ℝ), 0 < ca ∧ 0 < cb ∧ 0 < μ ∧
    net.W₁ j0 = ![ca, -ca, 0, 0] ∧ net.W₁ k0 = ![0, 0, cb, -cb] ∧ net.w₃ c * μ = 1 ∧
    ∀ x : Fin 4 → ℝ, (∑ j, net.W₂ c j * relu (∑ i, net.W₁ j i * x i)) =
      μ * (max (x 0) (x 1) - max (x 2) (x 3))

/-! ## The effective one-gate `+∞` end -/

/-- The one-gate condition at a second-hidden-layer neuron `m` of a bias-free network:
`τ_m ≠ 0`, or `τ_m = 0` and the `+∞` far field `Gp_m` has constant sign. -/
def OneGateAt (nt : ZNet 4 7 3) (m : Fin 3) : Prop :=
  nt.Tp m ≠ 0 ∨ (nt.Tp m = 0 ∧ ((∀ x, 0 ≤ nt.Gp m x) ∨ (∀ x, nt.Gp m x ≤ 0)))

/-- **Effective one-gate `+∞` end**: the one-gate condition holds at the neuron of negative
output weight (the role `m`), computed in the bias-free form `net.val.toZ`. -/
def OneGateEnd (net : ExactFiber 4 7 3) : Prop :=
  ∀ m : Fin 3, net.val.w₃ m < 0 → OneGateAt net.val.toZ m

/-- With two positive output weights at `n ≠ k`, every neuron of negative output weight is the
third neuron `m`. -/
theorem neg_weight_eq (net : Network 4 7 3) {n m k : Fin 3} (hnm : n ≠ m) (hnk : n ≠ k)
    (hmk : m ≠ k) (hdn : 0 < net.w₃ n) (hdk : 0 < net.w₃ k) {m' : Fin 3}
    (h : net.w₃ m' < 0) : m' = m := by
  rcases WipNormal73z2.C73.fin3_cases n m k m' hnm hnk hmk with e | e | e
  · rw [e] at h
    exact absurd h (not_lt.2 hdn.le)
  · exact e
  · rw [e] at h
    exact absurd h (not_lt.2 hdk.le)

/-- **Uniqueness of the role `m`.** An exact `(7,3)` network has exactly one
second-hidden-layer neuron with negative output weight, and it is the role `m` of
`C73.max4_7_3_roles`. -/
theorem exists_unique_neg_weight (net : ExactFiber 4 7 3) :
    ∃ m : Fin 3, net.val.w₃ m < 0 ∧ 0 < net.val.toZ.negIn.Tp m ∧
      ∀ m' : Fin 3, net.val.w₃ m' < 0 → m' = m := by
  obtain ⟨n, m, k, hnm, hnk, hmk, -, hdn, hTm, hdm, -, hdk, -⟩ :=
    WipNormal73z2.C73.max4_7_3_roles net.val net.property
  exact ⟨m, hdm, hTm, fun m' h => neg_weight_eq net.val hnm hnk hmk hdn hdk h⟩

/-- `OneGateEnd` through an existential choice of the neuron of negative output weight. -/
theorem oneGateEnd_iff_exists (net : ExactFiber 4 7 3) :
    OneGateEnd net ↔ ∃ m : Fin 3, net.val.w₃ m < 0 ∧ OneGateAt net.val.toZ m := by
  obtain ⟨m, hm, -, huniq⟩ := exists_unique_neg_weight net
  constructor
  · intro h
    exact ⟨m, hm, h m hm⟩
  · rintro ⟨m', hm', h⟩ m'' hm''
    rw [huniq m'' hm'', ← huniq m' hm']
    exact h

/-- **Well-definedness.** For every role assignment `n, m, k` of the kind produced by
`C73.max4_7_3_roles` (indeed only the output-weight signs are used), `OneGateEnd` is the
one-gate condition at the role `m`. -/
theorem oneGateEnd_iff_role (net : ExactFiber 4 7 3) {n m k : Fin 3} (hnm : n ≠ m)
    (hnk : n ≠ k) (hmk : m ≠ k) (hdn : 0 < net.val.w₃ n) (hdm : net.val.w₃ m < 0)
    (hdk : 0 < net.val.w₃ k) :
    OneGateEnd net ↔ OneGateAt net.val.toZ m := by
  constructor
  · intro h
    exact h m hdm
  · intro h m' hm'
    rw [neg_weight_eq net.val hnm hnk hmk hdn hdk hm']
    exact h

lemma pick_of_neg {s : ℝ} (hs : s < 0) (u v : ℝ) : pick s u v = 0 := by
  rw [pick, if_neg (not_lt.2 hs.le), if_pos hs]

/-- A neuron that reads only negative-sum first rows is dead at `+∞`: `τ_m = 0` and
`Gp_m ≡ 0`. -/
theorem dead_plus (nt : ZNet 4 7 3) (m : Fin 3) (h : ∀ j, nt.W m j = 0 ∨ nt.s j < 0) :
    nt.Tp m = 0 ∧ ∀ x, nt.Gp m x = 0 := by
  constructor
  · unfold ZNet.Tp
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases h j with h0 | h0
    · rw [h0, zero_mul]
    · rw [pick_of_neg h0, mul_zero]
  · intro x
    unfold ZNet.Gp
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases h j with h0 | h0
    · rw [h0, zero_mul]
    · rw [pick_of_neg h0, mul_zero]

theorem oneGateAt_of_dead (nt : ZNet 4 7 3) (m : Fin 3) (h : ∀ j, nt.W m j = 0 ∨ nt.s j < 0) :
    OneGateAt nt m := by
  obtain ⟨hT, hG⟩ := dead_plus nt m h
  exact Or.inr ⟨hT, Or.inl fun x => (hG x).symm.le⟩

/-! ## The exotic family `exo w` (ported from the `z34` probe) -/

noncomputable def exo (w : ℝ) : Network 4 7 3 where
  W₁ := ![![1, -1, 0, 0], ![0, 0, 1, -1], ![0, 0, -1, 1], ![0, 1, 0, 0], ![0, -1, 0, 0],
    ![0, 0, w, 1 - w], ![0, 0, -w, -(1 - w)]]
  b₁ := 0
  W₂ := ![![0, 1 - w, w, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1],
    ![1, -(1 - w), -w, 1, -1, -1, 1]]
  b₂ := 0
  w₃ := ![1, -1, 1]
  b₃ := 0

lemma exo_pre (w : ℝ) (x : Point 4) :
    (exo w).eval x =
      relu ((1 - w) * relu (x 2 - x 3) + w * relu (x 3 - x 2) +
          relu (w * x 2 + (1 - w) * x 3)) -
        relu (relu (-(w * x 2 + (1 - w) * x 3))) +
        relu (relu (x 0 - x 1) - (1 - w) * relu (x 2 - x 3) - w * relu (x 3 - x 2) +
          relu (x 1) - relu (-x 1) - relu (w * x 2 + (1 - w) * x 3) +
          relu (-(w * x 2 + (1 - w) * x 3))) := by
  simp only [Network.eval, exo, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_succ,
    Matrix.cons_val_two, Matrix.tail_cons, Pi.zero_apply]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have e3 : (Fin.succ 2 : Fin 4) = 3 := rfl
  simp only [e3]
  ring_nf

/-- The comparison neuron of `exo w`, written out. -/
lemma exo_cpre (w : ℝ) (x : Point 4) :
    (∑ j, (exo w).W₂ 2 j * relu (∑ i, (exo w).W₁ j i * x i)) =
      relu (x 0 - x 1) - (1 - w) * relu (x 2 - x 3) - w * relu (x 3 - x 2) +
        relu (x 1) - relu (-x 1) - relu (w * x 2 + (1 - w) * x 3) +
        relu (-(w * x 2 + (1 - w) * x 3)) := by
  simp only [exo, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_succ,
    Matrix.cons_val_two, Matrix.tail_cons]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have e3 : (Fin.succ 2 : Fin 4) = 3 := rfl
  simp only [e3]
  ring_nf

lemma max_rel' (p q : ℝ) : max p q = relu (p - q) + q := by
  have := relu_sub_add q p
  rw [max_comm] at this
  linarith

lemma exo_cid (w : ℝ) (x : Point 4) :
    relu (x 0 - x 1) - (1 - w) * relu (x 2 - x 3) - w * relu (x 3 - x 2) +
        relu (x 1) - relu (-x 1) - relu (w * x 2 + (1 - w) * x 3) +
        relu (-(w * x 2 + (1 - w) * x 3)) = max (x 0) (x 1) - max (x 2) (x 3) := by
  have hy := relu_sub_relu_neg (x 2 - x 3)
  have hv' := relu_sub_relu_neg (w * x 2 + (1 - w) * x 3)
  have h1' := relu_sub_relu_neg (x 1)
  have hn : relu (x 3 - x 2) = relu (-(x 2 - x 3)) := by ring_nf
  rw [max_rel' (x 0), max_rel' (x 2), hn]
  linear_combination w * hy + h1' - hv'

theorem exo_eval (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) (x : Point 4) :
    (exo w).eval x = Maximum 4 x := by
  rw [exo_pre, Maximum_four, exo_cid]
  set v := w * x 2 + (1 - w) * x 3
  have hG : 0 ≤ (1 - w) * relu (x 2 - x 3) + w * relu (x 3 - x 2) + relu v :=
    add_nonneg (add_nonneg (mul_nonneg (by linarith) (relu_nonneg _))
      (mul_nonneg h0 (relu_nonneg _))) (relu_nonneg _)
  rw [relu_of_nonneg hG, relu_relu]
  have hy := relu_sub_relu_neg (x 2 - x 3)
  have hv' := relu_sub_relu_neg v
  have hn : relu (x 3 - x 2) = relu (-(x 2 - x 3)) := by ring_nf
  have hD : (1 - w) * relu (x 2 - x 3) + w * relu (x 3 - x 2) + relu v - relu (-v) =
      max (x 2) (x 3) := by
    rw [max_rel' (x 2), hn]
    linear_combination (-w) * hy + hv'
  have hM := relu_sub_add (max (x 2) (x 3)) (max (x 0) (x 1))
  rw [max_comm (max (x 2) (x 3))] at hM
  linarith

/-- The exotic networks lie in the exact fiber. -/
noncomputable def exoFiber (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) : ExactFiber 4 7 3 :=
  ⟨exo w, exo_eval w h0 h1⟩

lemma exo_sums (w : ℝ) :
    (∑ i, (exo w).W₁ 0 i) = 0 ∧ (∑ i, (exo w).W₁ 1 i) = 0 ∧ (∑ i, (exo w).W₁ 2 i) = 0 ∧
      (∑ i, (exo w).W₁ 3 i) = 1 ∧ (∑ i, (exo w).W₁ 4 i) = -1 ∧
      (∑ i, (exo w).W₁ 5 i) = 1 ∧ (∑ i, (exo w).W₁ 6 i) = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Fin.sum_univ_four]
  · show (1 : ℝ) + -1 + 0 + 0 = 0; norm_num
  · show (0 : ℝ) + 0 + 1 + -1 = 0; norm_num
  · show (0 : ℝ) + 0 + -1 + 1 = 0; norm_num
  · show (0 : ℝ) + 1 + 0 + 0 = 1; norm_num
  · show (0 : ℝ) + -1 + 0 + 0 = -1; norm_num
  · show (0 : ℝ) + 0 + w + (1 - w) = 1; ring
  · show (0 : ℝ) + 0 + -w + -(1 - w) = -1; ring

/-- `exo w` has exactly three zero-sum first rows. -/
theorem exo_z3 (w : ℝ) :
    (Finset.univ.filter fun j => (∑ i, (exo w).W₁ j i) = 0).card = 3 := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := exo_sums w
  have hset : (Finset.univ.filter fun j : Fin 7 => (∑ i, (exo w).W₁ j i) = 0) = {0, 1, 2} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases j
    · show (∑ i, (exo w).W₁ 0 i) = 0 ↔ ((0 : Fin 7) = 0 ∨ (0 : Fin 7) = 1 ∨ (0 : Fin 7) = 2)
      rw [s0]; exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
    · show (∑ i, (exo w).W₁ 1 i) = 0 ↔ ((1 : Fin 7) = 0 ∨ (1 : Fin 7) = 1 ∨ (1 : Fin 7) = 2)
      rw [s1]; exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => rfl⟩
    · show (∑ i, (exo w).W₁ 2 i) = 0 ↔ ((2 : Fin 7) = 0 ∨ (2 : Fin 7) = 1 ∨ (2 : Fin 7) = 2)
      rw [s2]; exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => rfl⟩
    · show (∑ i, (exo w).W₁ 3 i) = 0 ↔ ((3 : Fin 7) = 0 ∨ (3 : Fin 7) = 1 ∨ (3 : Fin 7) = 2)
      rw [s3]; exact ⟨fun h => absurd h one_ne_zero, fun h => absurd h (by decide)⟩
    · show (∑ i, (exo w).W₁ 4 i) = 0 ↔ ((4 : Fin 7) = 0 ∨ (4 : Fin 7) = 1 ∨ (4 : Fin 7) = 2)
      rw [s4]; exact ⟨fun h => absurd h (by norm_num), fun h => absurd h (by decide)⟩
    · show (∑ i, (exo w).W₁ 5 i) = 0 ↔ ((5 : Fin 7) = 0 ∨ (5 : Fin 7) = 1 ∨ (5 : Fin 7) = 2)
      rw [s5]; exact ⟨fun h => absurd h one_ne_zero, fun h => absurd h (by decide)⟩
    · show (∑ i, (exo w).W₁ 6 i) = 0 ↔ ((6 : Fin 7) = 0 ∨ (6 : Fin 7) = 1 ∨ (6 : Fin 7) = 2)
      rw [s6]; exact ⟨fun h => absurd h (by norm_num), fun h => absurd h (by decide)⟩
  rw [hset]
  decide

/-- The neuron `m` (index 1) of `exo w` reads only the negative-sum row 6. -/
lemma exo_dead (w : ℝ) : ∀ j, (exo w).toZ.W 1 j = 0 ∨ (exo w).toZ.s j < 0 := by
  intro j
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · right
    show (∑ i, (exo w).W₁ 6 i) < 0
    rw [(exo_sums w).2.2.2.2.2.2]
    norm_num

/-- `τ_m = 0` and `Gp_m ≡ 0` for `exo w`. -/
theorem exo_m_dead (w : ℝ) : (exo w).toZ.Tp 1 = 0 ∧ ∀ x, (exo w).toZ.Gp 1 x = 0 :=
  dead_plus _ 1 (exo_dead w)

/-- **`exo w` satisfies `OneGateEnd`** (for every `0 ≤ w ≤ 1`): it is not an instance of the
two-gate residual R1. -/
theorem exo_oneGateEnd (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) : OneGateEnd (exoFiber w h0 h1) := by
  intro m hm
  fin_cases m
  · change (1 : ℝ) < 0 at hm
    norm_num at hm
  · exact oneGateAt_of_dead _ 1 (exo_dead w)
  · change (1 : ℝ) < 0 at hm
    norm_num at hm

/-- **`exo w` is already in comparator form** (`c = 2`, frame rows `0, 1`, `μ = 1`). -/
theorem exo_cform (w : ℝ) : CForm (exo w) := by
  refine ⟨⟨rfl, rfl, rfl⟩, 2, 0, 1, 1, 1, 1, one_pos, one_pos, one_pos, rfl, rfl, ?_, ?_⟩
  · show (1 : ℝ) * 1 = 1
    norm_num
  · intro x
    rw [exo_cpre, exo_cid, one_mul]

/-! ## The `z = 4` example -/

/-- First rows `x₀-x₁, x₂-x₃, x₁-x₃, x₃-x₁, x₃, -x₃, x₀`; neurons
`n = σ(x₂-x₃) + σ(x₃)`, `m = σ(-x₃)`, `c = σ(x₀-x₁) - σ(x₂-x₃) + σ(x₁-x₃) - σ(x₃-x₁)`;
output weights `1, -1, 1`. -/
noncomputable def ex4 : Network 4 7 3 where
  W₁ := ![![1, -1, 0, 0], ![0, 0, 1, -1], ![0, 1, 0, -1], ![0, -1, 0, 1], ![0, 0, 0, 1],
    ![0, 0, 0, -1], ![1, 0, 0, 0]]
  b₁ := 0
  W₂ := ![![0, 1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![1, -1, 1, -1, 0, 0, 0]]
  b₂ := 0
  w₃ := ![1, -1, 1]
  b₃ := 0

lemma ex4_pre (x : Point 4) :
    ex4.eval x =
      relu (relu (x 2 - x 3) + relu (x 3)) - relu (relu (-x 3)) +
        relu (relu (x 0 - x 1) - relu (x 2 - x 3) + relu (x 1 - x 3) - relu (x 3 - x 1)) := by
  simp only [Network.eval, ex4, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_succ,
    Matrix.cons_val_two, Matrix.tail_cons, Pi.zero_apply]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have e3 : (Fin.succ 2 : Fin 4) = 3 := rfl
  simp only [e3]
  ring_nf

lemma ex4_cpre (x : Point 4) :
    (∑ j, ex4.W₂ 2 j * relu (∑ i, ex4.W₁ j i * x i)) =
      relu (x 0 - x 1) - relu (x 2 - x 3) + relu (x 1 - x 3) - relu (x 3 - x 1) := by
  simp only [ex4, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_succ,
    Matrix.cons_val_two, Matrix.tail_cons]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have e3 : (Fin.succ 2 : Fin 4) = 3 := rfl
  simp only [e3]
  ring_nf

lemma ex4_cid (x : Point 4) :
    relu (x 0 - x 1) - relu (x 2 - x 3) + relu (x 1 - x 3) - relu (x 3 - x 1) =
      max (x 0) (x 1) - max (x 2) (x 3) := by
  have h13 := relu_sub_relu_neg (x 1 - x 3)
  have hn : relu (x 3 - x 1) = relu (-(x 1 - x 3)) := by ring_nf
  rw [max_rel' (x 0), max_rel' (x 2), hn]
  linear_combination h13

theorem ex4_eval (x : Point 4) : ex4.eval x = Maximum 4 x := by
  rw [ex4_pre, Maximum_four, ex4_cid]
  have hG : 0 ≤ relu (x 2 - x 3) + relu (x 3) := add_nonneg (relu_nonneg _) (relu_nonneg _)
  rw [relu_of_nonneg hG, relu_relu]
  have h3 := relu_sub_relu_neg (x 3)
  have hB := max_rel' (x 2) (x 3)
  have hM := relu_sub_add (max (x 2) (x 3)) (max (x 0) (x 1))
  rw [max_comm (max (x 2) (x 3))] at hM
  linarith

/-- The `z = 4` example lies in the exact fiber. -/
noncomputable def ex4Fiber : ExactFiber 4 7 3 := ⟨ex4, ex4_eval⟩

lemma ex4_sums :
    (∑ i, ex4.W₁ 0 i) = 0 ∧ (∑ i, ex4.W₁ 1 i) = 0 ∧ (∑ i, ex4.W₁ 2 i) = 0 ∧
      (∑ i, ex4.W₁ 3 i) = 0 ∧ (∑ i, ex4.W₁ 4 i) = 1 ∧
      (∑ i, ex4.W₁ 5 i) = -1 ∧ (∑ i, ex4.W₁ 6 i) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Fin.sum_univ_four]
  · show (1 : ℝ) + -1 + 0 + 0 = 0; norm_num
  · show (0 : ℝ) + 0 + 1 + -1 = 0; norm_num
  · show (0 : ℝ) + 1 + 0 + -1 = 0; norm_num
  · show (0 : ℝ) + -1 + 0 + 1 = 0; norm_num
  · show (0 : ℝ) + 0 + 0 + 1 = 1; norm_num
  · show (0 : ℝ) + 0 + 0 + -1 = -1; norm_num
  · show (1 : ℝ) + 0 + 0 + 0 = 1; norm_num

/-- The `z = 4` example has exactly four zero-sum first rows. -/
theorem ex4_z4 :
    (Finset.univ.filter fun j => (∑ i, ex4.W₁ j i) = 0).card = 4 := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := ex4_sums
  have hset : (Finset.univ.filter fun j : Fin 7 => (∑ i, ex4.W₁ j i) = 0) = {0, 1, 2, 3} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases j
    · show (∑ i, ex4.W₁ 0 i) = 0 ↔
        ((0 : Fin 7) = 0 ∨ (0 : Fin 7) = 1 ∨ (0 : Fin 7) = 2 ∨ (0 : Fin 7) = 3)
      rw [s0]; exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
    · show (∑ i, ex4.W₁ 1 i) = 0 ↔
        ((1 : Fin 7) = 0 ∨ (1 : Fin 7) = 1 ∨ (1 : Fin 7) = 2 ∨ (1 : Fin 7) = 3)
      rw [s1]; exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => rfl⟩
    · show (∑ i, ex4.W₁ 2 i) = 0 ↔
        ((2 : Fin 7) = 0 ∨ (2 : Fin 7) = 1 ∨ (2 : Fin 7) = 2 ∨ (2 : Fin 7) = 3)
      rw [s2]; exact ⟨fun _ => Or.inr (Or.inr (Or.inl rfl)), fun _ => rfl⟩
    · show (∑ i, ex4.W₁ 3 i) = 0 ↔
        ((3 : Fin 7) = 0 ∨ (3 : Fin 7) = 1 ∨ (3 : Fin 7) = 2 ∨ (3 : Fin 7) = 3)
      rw [s3]; exact ⟨fun _ => Or.inr (Or.inr (Or.inr rfl)), fun _ => rfl⟩
    · show (∑ i, ex4.W₁ 4 i) = 0 ↔
        ((4 : Fin 7) = 0 ∨ (4 : Fin 7) = 1 ∨ (4 : Fin 7) = 2 ∨ (4 : Fin 7) = 3)
      rw [s4]; exact ⟨fun h => absurd h one_ne_zero, fun h => absurd h (by decide)⟩
    · show (∑ i, ex4.W₁ 5 i) = 0 ↔
        ((5 : Fin 7) = 0 ∨ (5 : Fin 7) = 1 ∨ (5 : Fin 7) = 2 ∨ (5 : Fin 7) = 3)
      rw [s5]; exact ⟨fun h => absurd h (by norm_num), fun h => absurd h (by decide)⟩
    · show (∑ i, ex4.W₁ 6 i) = 0 ↔
        ((6 : Fin 7) = 0 ∨ (6 : Fin 7) = 1 ∨ (6 : Fin 7) = 2 ∨ (6 : Fin 7) = 3)
      rw [s6]; exact ⟨fun h => absurd h one_ne_zero, fun h => absurd h (by decide)⟩
  rw [hset]
  decide

/-- The neuron `m` (index 1) of the `z = 4` example reads only the negative-sum row 5. -/
lemma ex4_dead : ∀ j, ex4.toZ.W 1 j = 0 ∨ ex4.toZ.s j < 0 := by
  intro j
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · right
    show (∑ i, ex4.W₁ 5 i) < 0
    rw [ex4_sums.2.2.2.2.2.1]
    norm_num
  · exact Or.inl rfl

/-- **The `z = 4` example satisfies `OneGateEnd`** (`τ_m = 0`, `Gp_m ≡ 0`). -/
theorem ex4_oneGateEnd : OneGateEnd ex4Fiber := by
  intro m hm
  fin_cases m
  · change (1 : ℝ) < 0 at hm
    norm_num at hm
  · exact oneGateAt_of_dead _ 1 ex4_dead
  · change (1 : ℝ) < 0 at hm
    norm_num at hm

/-- **The `z = 4` example is in comparator form** (`c = 2`, frame rows `0, 1`, `μ = 1`). -/
theorem ex4_cform : CForm ex4 := by
  refine ⟨⟨rfl, rfl, rfl⟩, 2, 0, 1, 1, 1, 1, one_pos, one_pos, one_pos, rfl, rfl, ?_, ?_⟩
  · show (1 : ℝ) * 1 = 1
    norm_num
  · intro x
    rw [ex4_cpre, ex4_cid, one_mul]

/-! ## Receipt -/

/-- **Step a0 receipt.** `OneGateEnd` is independent of the choice of the role `m`, and both
test networks (`exo w`, three zero-sum rows; `ex4`, four zero-sum rows) satisfy `OneGateEnd`
and `CForm`. -/
theorem defs_check :
    (∀ net : ExactFiber 4 7 3,
      (OneGateEnd net ↔ ∃ m : Fin 3, net.val.w₃ m < 0 ∧ OneGateAt net.val.toZ m) ∧
      ∀ n m k : Fin 3, n ≠ m → n ≠ k → m ≠ k → 0 < net.val.w₃ n → net.val.w₃ m < 0 →
        0 < net.val.w₃ k → (OneGateEnd net ↔ OneGateAt net.val.toZ m)) ∧
    (∀ (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1),
      (Finset.univ.filter fun j => (∑ i, (exo w).W₁ j i) = 0).card = 3 ∧
      OneGateEnd (exoFiber w h0 h1) ∧ CForm (exo w)) ∧
    ((Finset.univ.filter fun j => (∑ i, ex4.W₁ j i) = 0).card = 4 ∧
      OneGateEnd ex4Fiber ∧ CForm ex4) :=
  ⟨fun net => ⟨oneGateEnd_iff_exists net,
      fun _ _ _ hnm hnk hmk hdn hdm hdk => oneGateEnd_iff_role net hnm hnk hmk hdn hdm hdk⟩,
    fun w h0 h1 => ⟨exo_z3 w, exo_oneGateEnd w h0 h1, exo_cform w⟩,
    ⟨ex4_z4, ex4_oneGateEnd, ex4_cform⟩⟩

end MaxCaterpillar.Fiber.WipRelay73

#print axioms MaxCaterpillar.Fiber.WipRelay73.defs_check
#print axioms MaxCaterpillar.Fiber.WipRelay73.oneGateEnd_iff_role
#print axioms MaxCaterpillar.Fiber.WipRelay73.exists_unique_neg_weight
#print axioms MaxCaterpillar.Fiber.WipRelay73.exo_oneGateEnd
#print axioms MaxCaterpillar.Fiber.WipRelay73.ex4_oneGateEnd
