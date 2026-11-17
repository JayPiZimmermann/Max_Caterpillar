import research.sN.wip_counts.twogate73.Defs
import research.sN.wip_counts.pp73.Main

/-! # twogate73 / Witness: a genuine two-gate `+∞` end at `z = 4`

Step `b2_cases`, first finding. The hypothesis `¬ OneGateEnd` of the lane is satisfiable
with four zero-sum first rows, so the two-gate cases cannot be closed by contradiction alone.

`tg` (bias-free, output weights `1, -1, 1`). First rows
`x₀-x₁, x₂-x₃, x₁-x₃, x₃-x₁, x₃, -x₃, x₂` (the rows of lane A's `ex4` with `x₀` replaced by
`x₂`). Second hidden layer (`a = x₂`, `b = x₃`, `u = a - b`, `μ = 2`):
* `n = σ(b) - μ σ(-b) + μ σ(u)`,
* `m = -σ(u) + μ σ(a) - μ σ(b) + σ(-b)`,
* `c = σ(x₀-x₁) - σ(x₂-x₃) + σ(x₁-x₃) - σ(x₃-x₁) = max(x₀,x₁) - max(x₂,x₃)`.
Then `σ(n) - σ(m) = max(a, b)` for every `μ ≥ 1` (`tg_B`), hence the network is exact
(`tg_eval`). At `+∞` the neuron `m` has slope `Tp m = μ - μ = 0` and intercept
`Gp m = μ u - σ(u)`, which takes both signs for `μ > 1` (`tg_not_oneGateEnd`). The network is
in comparator form (`tg_cform`) and therefore lies in the component of `ref73` (`pp73`).

So `¬ OneGateEnd` is realised by a `CForm` network: in the main case `|κ| = 1` of
`twoGate_classify_full` the lane has to prove `CForm` (or join), not a contradiction.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber

/-- The two-gate witness (`μ = 2`). -/
noncomputable def tg : Network 4 7 3 where
  W₁ := ![![1, -1, 0, 0], ![0, 0, 1, -1], ![0, 1, 0, -1], ![0, -1, 0, 1], ![0, 0, 0, 1],
    ![0, 0, 0, -1], ![0, 0, 1, 0]]
  b₁ := 0
  W₂ := ![![0, 2, 0, 0, 1, -2, 0], ![0, -1, 0, 0, -2, 1, 2], ![1, -1, 1, -1, 0, 0, 0]]
  b₂ := 0
  w₃ := ![1, -1, 1]
  b₃ := 0

lemma tg_pre (x : Point 4) :
    tg.eval x =
      relu (2 * relu (x 2 - x 3) + relu (x 3) - 2 * relu (-x 3)) -
        relu (-relu (x 2 - x 3) - 2 * relu (x 3) + relu (-x 3) + 2 * relu (x 2)) +
        relu (relu (x 0 - x 1) - relu (x 2 - x 3) + relu (x 1 - x 3) - relu (x 3 - x 1)) := by
  simp only [Network.eval, tg, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_succ,
    Matrix.cons_val_two, Matrix.tail_cons, Pi.zero_apply]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have e3 : (Fin.succ 2 : Fin 4) = 3 := rfl
  simp only [e3]
  ring_nf

lemma tg_cpre (x : Point 4) :
    (∑ j, tg.W₂ 2 j * relu (∑ i, tg.W₁ j i * x i)) =
      relu (x 0 - x 1) - relu (x 2 - x 3) + relu (x 1 - x 3) - relu (x 3 - x 1) := by
  simp only [tg, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_succ,
    Matrix.cons_val_two, Matrix.tail_cons]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have e3 : (Fin.succ 2 : Fin 4) = 3 := rfl
  simp only [e3]
  ring_nf

/-- The planar identity `σ(n) - σ(m) = max(a, b)` (here `μ = 2`). -/
lemma tg_B (a b : ℝ) :
    relu (2 * relu (a - b) + relu b - 2 * relu (-b)) -
        relu (-relu (a - b) - 2 * relu b + relu (-b) + 2 * relu a) = max a b := by
  unfold relu
  simp only [max_def]
  split_ifs <;> linarith

/-- **The witness is exact.** -/
theorem tg_eval (x : Point 4) : tg.eval x = Maximum 4 x := by
  rw [tg_pre, Maximum_four, WipRelay73.ex4_cid, tg_B]
  have hM := relu_sub_add (max (x 2) (x 3)) (max (x 0) (x 1))
  rw [max_comm (max (x 2) (x 3))] at hM
  linarith

noncomputable def tgFiber : ExactFiber 4 7 3 := ⟨tg, tg_eval⟩

lemma tg_sums :
    (∑ i, tg.W₁ 0 i) = 0 ∧ (∑ i, tg.W₁ 1 i) = 0 ∧ (∑ i, tg.W₁ 2 i) = 0 ∧
      (∑ i, tg.W₁ 3 i) = 0 ∧ (∑ i, tg.W₁ 4 i) = 1 ∧
      (∑ i, tg.W₁ 5 i) = -1 ∧ (∑ i, tg.W₁ 6 i) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Fin.sum_univ_four]
  · show (1 : ℝ) + -1 + 0 + 0 = 0; norm_num
  · show (0 : ℝ) + 0 + 1 + -1 = 0; norm_num
  · show (0 : ℝ) + 1 + 0 + -1 = 0; norm_num
  · show (0 : ℝ) + -1 + 0 + 1 = 0; norm_num
  · show (0 : ℝ) + 0 + 0 + 1 = 1; norm_num
  · show (0 : ℝ) + 0 + 0 + -1 = -1; norm_num
  · show (0 : ℝ) + 0 + 1 + 0 = 1; norm_num

/-- **Four zero-sum first rows.** -/
theorem tg_z4 :
    (Finset.univ.filter fun j => (∑ i, tg.W₁ j i) = 0).card = 4 := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := tg_sums
  have hset : (Finset.univ.filter fun j : Fin 7 => (∑ i, tg.W₁ j i) = 0) = {0, 1, 2, 3} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases j
    · show (∑ i, tg.W₁ 0 i) = 0 ↔
        ((0 : Fin 7) = 0 ∨ (0 : Fin 7) = 1 ∨ (0 : Fin 7) = 2 ∨ (0 : Fin 7) = 3)
      rw [s0]; exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
    · show (∑ i, tg.W₁ 1 i) = 0 ↔
        ((1 : Fin 7) = 0 ∨ (1 : Fin 7) = 1 ∨ (1 : Fin 7) = 2 ∨ (1 : Fin 7) = 3)
      rw [s1]; exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => rfl⟩
    · show (∑ i, tg.W₁ 2 i) = 0 ↔
        ((2 : Fin 7) = 0 ∨ (2 : Fin 7) = 1 ∨ (2 : Fin 7) = 2 ∨ (2 : Fin 7) = 3)
      rw [s2]; exact ⟨fun _ => Or.inr (Or.inr (Or.inl rfl)), fun _ => rfl⟩
    · show (∑ i, tg.W₁ 3 i) = 0 ↔
        ((3 : Fin 7) = 0 ∨ (3 : Fin 7) = 1 ∨ (3 : Fin 7) = 2 ∨ (3 : Fin 7) = 3)
      rw [s3]; exact ⟨fun _ => Or.inr (Or.inr (Or.inr rfl)), fun _ => rfl⟩
    · show (∑ i, tg.W₁ 4 i) = 0 ↔
        ((4 : Fin 7) = 0 ∨ (4 : Fin 7) = 1 ∨ (4 : Fin 7) = 2 ∨ (4 : Fin 7) = 3)
      rw [s4]; exact ⟨fun h => absurd h one_ne_zero, fun h => absurd h (by decide)⟩
    · show (∑ i, tg.W₁ 5 i) = 0 ↔
        ((5 : Fin 7) = 0 ∨ (5 : Fin 7) = 1 ∨ (5 : Fin 7) = 2 ∨ (5 : Fin 7) = 3)
      rw [s5]; exact ⟨fun h => absurd h (by norm_num), fun h => absurd h (by decide)⟩
    · show (∑ i, tg.W₁ 6 i) = 0 ↔
        ((6 : Fin 7) = 0 ∨ (6 : Fin 7) = 1 ∨ (6 : Fin 7) = 2 ∨ (6 : Fin 7) = 3)
      rw [s6]; exact ⟨fun h => absurd h one_ne_zero, fun h => absurd h (by decide)⟩
  rw [hset]
  decide

lemma tg_s : ∀ j, tg.toZ.s j = ![0, 0, 0, 0, 1, -1, 1] j := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := tg_sums
  intro j
  fin_cases j
  · exact s0
  · exact s1
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact s6

/-- `Tp m = 0` for the neuron `m = 1`. -/
lemma tg_Tp1 : tg.toZ.Tp 1 = 0 := by
  unfold ZNet.Tp
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, tg_s]
  simp only [Network.toZ, tg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.tail_cons, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  simp only [pick]
  norm_num

/-- `Gp m = 2 (x₂ - x₃) - σ(x₂ - x₃)` for the neuron `m = 1`. -/
lemma tg_Gp1 (x : Point 4) : tg.toZ.Gp 1 x = 2 * (x 2 - x 3) - relu (x 2 - x 3) := by
  unfold ZNet.Gp
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, tg_s]
  simp only [Network.toZ, tg, lin, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.tail_cons,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have e3 : (Fin.succ 2 : Fin 4) = 3 := rfl
  have e3' : (Fin.succ 2 : Fin 7) = 3 := rfl
  have e4 : (Fin.succ 3 : Fin 7) = 4 := rfl
  have e5 : (Fin.succ 4 : Fin 7) = 5 := rfl
  try simp only [e3, e3', e4, e5]
  simp only [pick]
  norm_num
  try ring_nf

/-- **The witness has a genuine two-gate `+∞` end.** -/
theorem tg_not_oneGateEnd : ¬ OneGateEnd tgFiber := by
  rw [not_oneGateEnd_iff]
  refine ⟨1, ?_, tg_Tp1, ⟨fun i => if i = 2 then -1 else 0, ?_⟩,
    ⟨fun i => if i = 2 then 1 else 0, ?_⟩⟩
  · show (-1 : ℝ) < 0
    norm_num
  · show tg.toZ.Gp 1 _ < 0
    rw [tg_Gp1]
    simp only [if_pos rfl, show ((3 : Fin 4) = 2) = False from by decide, if_false]
    unfold relu
    norm_num
  · show 0 < tg.toZ.Gp 1 _
    rw [tg_Gp1]
    simp only [if_pos rfl, show ((3 : Fin 4) = 2) = False from by decide, if_false]
    unfold relu
    norm_num

/-- **The witness is in comparator form** (`c = 2`, frame rows `0, 1`, `μ = 1`). -/
theorem tg_cform : CForm tg := by
  refine ⟨⟨rfl, rfl, rfl⟩, 2, 0, 1, 1, 1, 1, one_pos, one_pos, one_pos, rfl, rfl, ?_, ?_⟩
  · show (1 : ℝ) * 1 = 1
    norm_num
  · intro x
    rw [tg_cpre, WipRelay73.ex4_cid, one_mul]

/-- **Step b2 finding (Lean verified).** There is an exact `(7,3)` network with exactly four
zero-sum first rows and a genuine two-gate `+∞` end (`¬ OneGateEnd`); it is in comparator form
and lies in the component of `ref73`. -/
theorem twoGate_witness :
    ∃ net : ExactFiber 4 7 3,
      (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 4 ∧
      ¬ OneGateEnd net ∧ CForm net.val ∧
      (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
        ConnectedComponents.mk (quotientMk WipPlanar73.ref73) :=
  ⟨tgFiber, tg_z4, tg_not_oneGateEnd, tg_cform, WipPP73.pp73 tgFiber tg_cform⟩

end MaxCaterpillar.Fiber.WipTwoGate73

#print axioms MaxCaterpillar.Fiber.WipTwoGate73.twoGate_witness
