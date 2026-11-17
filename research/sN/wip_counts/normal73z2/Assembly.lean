import research.sN.wip_counts.normal73z2.Normal
import research.sN.fiber_padding.Paths
import MaxCaterpillar.Frontier.Constructions

/-! # Interface and the symmetry normalization to `P7Form`

`P7Form` and `ref73` are copied verbatim from `research/sN/wip_counts/code73/Defs.lean`.

`assemble` : an exact zero-bias `(7,3)` network whose rows and comparison weights have the
normal form of `znet_normal` (with `μ > 0`) is, by one input permutation, one hidden
permutation, one first-layer and one second-layer positive rescaling, a `P7Form` network.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipNormal73z2

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber BigOperators

def P7Form (net : Network 4 7 3) : Prop := net.HasZeroBiases ∧ net.w₃ = ![1, -1, 1] ∧ ∃ (U : Fin 2 → Fin 2 → ℝ) (α β : ℝ), U 0 0 * U 1 1 - U 0 1 * U 1 0 ≠ 0 ∧ α * U 0 0 + β * U 1 0 = 1 ∧ α * U 0 1 + β * U 1 1 = -1 ∧ net.W₁ 0 = ![1, -1, 0, 0] ∧ net.W₁ 1 = ![0, 0, 1, -1] ∧ net.W₁ 2 = ![0, U 0 0, 0, U 0 1] ∧ net.W₁ 3 = ![0, -U 0 0, 0, -U 0 1] ∧ net.W₁ 4 = ![0, U 1 0, 0, U 1 1] ∧ net.W₁ 5 = ![0, -U 1 0, 0, -U 1 1] ∧ net.W₂ 2 = ![1, -1, α, -α, β, -β, 0]

noncomputable def ref73 : ExactFiber 4 7 3 := ⟨maxFourNet.padFirst 1, fun x => (Network.padFirst_eval 1 maxFourNet x).trans (maxFourNet_eval x)⟩

lemma inj4 {α : Type*} (x0 x1 x2 x3 : α) (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3) :
    Function.Injective ![x0, x1, x2, x3] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

lemma inj3 {α : Type*} (x0 x1 x2 : α) (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2) :
    Function.Injective ![x0, x1, x2] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- **Normalization by symmetries.** -/
theorem assemble (net0 : ExactFiber 4 7 3) (hzb : net0.val.HasZeroBiases)
    {n m c : Fin 3} (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c)
    (hdn : 0 < net0.val.w₃ n) (hdm : net0.val.w₃ m < 0) (hdc : 0 < net0.val.w₃ c)
    {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
    (hrs : r ≠ s)
    {j0 k0 a a' b b' j7 : Fin 7} (hinj : Function.Injective ![j0, k0, a, a', b, b', j7])
    {ca cb c1 c2 μ : ℝ} (hca : 0 < ca) (hcb : 0 < cb) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hμ : 0 < μ)
    (hA0 : ∀ i, net0.val.W₁ j0 i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0))
    (hB0 : ∀ i, net0.val.W₁ k0 i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0))
    (hia : net0.val.W₁ a p = 0 ∧ net0.val.W₁ a r = 0)
    (hib : net0.val.W₁ b p = 0 ∧ net0.val.W₁ b r = 0)
    (hA' : ∀ i, net0.val.W₁ a' i = -c1 * net0.val.W₁ a i)
    (hB' : ∀ i, net0.val.W₁ b' i = -c2 * net0.val.W₁ b i)
    (hdet : net0.val.W₁ a q * net0.val.W₁ b s - net0.val.W₁ a s * net0.val.W₁ b q ≠ 0)
    (wj0 : net0.val.W₂ c j0 * ca = μ) (wk0 : net0.val.W₂ c k0 * cb = -μ)
    (wa : net0.val.W₂ c a + c1 * net0.val.W₂ c a' = 0)
    (wb : net0.val.W₂ c b + c2 * net0.val.W₂ c b' = 0) (w7 : net0.val.W₂ c j7 = 0)
    (si1 : net0.val.W₂ c a * net0.val.W₁ a q + net0.val.W₂ c b * net0.val.W₁ b q = μ)
    (si2 : net0.val.W₂ c a * net0.val.W₁ a s + net0.val.W₂ c b * net0.val.W₁ b s = -μ)
    (hd : net0.val.w₃ c * μ = 1) :
    ∃ net' : ExactFiber 4 7 3, P7Form net'.val ∧
      (ConnectedComponents.mk (quotientMk net0) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
        ConnectedComponents.mk (quotientMk net') := by
  -- the three permutations
  set σ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![p, q, r, s]
    (Finite.injective_iff_bijective.1 (inj4 p q r s hpq hpr hps hqr hqs hrs)) with hσ
  set π : Equiv.Perm (Fin 7) := Equiv.ofBijective ![j0, k0, a, a', b, b', j7]
    (Finite.injective_iff_bijective.1 hinj) with hπ
  set τ : Equiv.Perm (Fin 3) := Equiv.ofBijective ![n, m, c]
    (Finite.injective_iff_bijective.1 (inj3 n m c hnm hnc hmc)) with hτ
  set s1 : Fin 7 → ℝ := ![1 / ca, 1 / cb, 1, 1 / c1, 1, 1 / c2, 1] with hs1
  have hs1p : ∀ j, 0 < s1 j := by
    intro j
    fin_cases j <;> simp [hs1] <;> positivity
  set s2 : Fin 3 → ℝ := ![net0.val.w₃ n, -net0.val.w₃ m, net0.val.w₃ c] with hs2
  have hs2p : ∀ k, 0 < s2 k := by
    intro k
    fin_cases k <;> simp [hs2] <;> linarith
  set net1 := permuteInputsFiber σ net0 with h1
  set net2 := permuteHiddenFiber π τ net1 with h2
  set net3 := scaleFirstFiber s1 hs1p net2 with h3
  set net4 := scaleSecondFiber s2 hs2p net3 with h4
  have q1 : quotientMk net0 = quotientMk net1 := quotientMk_eq_of_step (SymmetryStep.input _ _)
  have q2 : quotientMk net1 = quotientMk net2 :=
    quotientMk_eq_of_step (SymmetryStep.hidden _ _ _)
  have q3 : quotientMk net2 = quotientMk net3 := quotientMk_eq_of_step (SymmetryStep.first _ _ _)
  have q4 : quotientMk net3 = quotientMk net4 :=
    quotientMk_eq_of_step (SymmetryStep.second _ _ _)
  refine ⟨net4, ?_, by rw [q1, q2, q3, q4]⟩
  -- evaluation of the new parameters
  have eW1 : ∀ j i, net4.val.W₁ j i = s1 j * net0.val.W₁ (π j) (σ i) := fun j i => rfl
  have eW2 : ∀ k j, net4.val.W₂ k j = s2 k * (net0.val.W₂ (τ k) (π j) / s1 j) := fun k j => rfl
  have ew3 : ∀ k, net4.val.w₃ k = net0.val.w₃ (τ k) / s2 k := fun k => rfl
  have eb1 : ∀ j, net4.val.b₁ j = s1 j * net0.val.b₁ (π j) := fun j => rfl
  have eb2 : ∀ k, net4.val.b₂ k = s2 k * net0.val.b₂ (τ k) := fun k => rfl
  have eb3 : net4.val.b₃ = net0.val.b₃ := rfl
  have σ0 : σ 0 = p := rfl
  have σ1 : σ 1 = q := rfl
  have σ2 : σ 2 = r := rfl
  have σ3 : σ 3 = s := rfl
  have π0 : π 0 = j0 := rfl
  have π1 : π 1 = k0 := rfl
  have π2 : π 2 = a := rfl
  have π3 : π 3 = a' := rfl
  have π4 : π 4 = b := rfl
  have π5 : π 5 = b' := rfl
  have π6 : π 6 = j7 := rfl
  have τ0 : τ 0 = n := rfl
  have τ1 : τ 1 = m := rfl
  have τ2 : τ 2 = c := rfl
  obtain ⟨hb1, hb2, hb3⟩ := hzb
  set U : Fin 2 → Fin 2 → ℝ := ![![net0.val.W₁ a q, net0.val.W₁ a s],
    ![net0.val.W₁ b q, net0.val.W₁ b s]] with hU
  set α := net0.val.w₃ c * net0.val.W₂ c a with hα
  set β := net0.val.w₃ c * net0.val.W₂ c b with hβ
  have s10 : s1 0 = 1 / ca := rfl
  have s11 : s1 1 = 1 / cb := rfl
  have s12 : s1 2 = 1 := rfl
  have s13 : s1 3 = 1 / c1 := rfl
  have s14 : s1 4 = 1 := rfl
  have s15 : s1 5 = 1 / c2 := rfl
  have hca' : ca ≠ 0 := hca.ne'
  have hcb' : cb ≠ 0 := hcb.ne'
  have hc1' : c1 ≠ 0 := hc1.ne'
  have hc2' : c2 ≠ 0 := hc2.ne'
  refine ⟨⟨?_, ?_, ?_⟩, ?_, U, α, β, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext j; rw [eb1, hb1]; simp
  · funext k; rw [eb2, hb2]; simp
  · rw [eb3, hb3]
  · have s20 : s2 0 = net0.val.w₃ n := rfl
    have s21 : s2 1 = -net0.val.w₃ m := rfl
    have s22 : s2 2 = net0.val.w₃ c := rfl
    funext k
    rw [ew3]
    fin_cases k
    · show net0.val.w₃ (τ 0) / s2 0 = 1
      rw [τ0, s20, div_self hdn.ne']
    · show net0.val.w₃ (τ 1) / s2 1 = -1
      rw [τ1, s21, div_neg, div_self hdm.ne]
    · show net0.val.w₃ (τ 2) / s2 2 = 1
      rw [τ2, s22, div_self hdc.ne']
  · simpa [hU] using hdet
  · simp only [hU, hα, hβ]
    simp
    linear_combination net0.val.w₃ c * si1 + hd
  · simp only [hU, hα, hβ]
    simp
    linear_combination net0.val.w₃ c * si2 - hd
  · funext i
    rw [eW1, π0, s10]
    fin_cases i <;> simp [σ0, σ1, σ2, σ3, hA0, hpq, hpq.symm, hpr, hps, hqr, hqs,
      hrs, hpr.symm, hps.symm, hqr.symm, hqs.symm, hrs.symm, hca']
  · funext i
    rw [eW1, π1, s11]
    fin_cases i <;> simp [σ0, σ1, σ2, σ3, hB0, hpq, hpq.symm, hpr, hps, hqr, hqs,
      hrs, hpr.symm, hps.symm, hqr.symm, hqs.symm, hrs.symm, hcb']
  · funext i
    rw [eW1, π2, s12]
    fin_cases i <;> simp [σ0, σ1, σ2, σ3, hU, hia.1, hia.2]
  · funext i
    rw [eW1, π3, s13]
    fin_cases i <;> simp [σ0, σ1, σ2, σ3, hU, hA', hia.1, hia.2, hc1']
  · funext i
    rw [eW1, π4, s14]
    fin_cases i <;> simp [σ0, σ1, σ2, σ3, hU, hib.1, hib.2]
  · funext i
    rw [eW1, π5, s15]
    fin_cases i <;> simp [σ0, σ1, σ2, σ3, hU, hB', hib.1, hib.2, hc2']
  · funext j
    rw [eW2, τ2]
    have e2 : s2 2 = net0.val.w₃ c := rfl
    rw [e2]
    fin_cases j
    · show net0.val.w₃ c * (net0.val.W₂ c (π 0) / s1 0) = 1
      rw [π0, s10, div_div_eq_mul_div, div_one, wj0, hd]
    · show net0.val.w₃ c * (net0.val.W₂ c (π 1) / s1 1) = -1
      rw [π1, s11, div_div_eq_mul_div, div_one, wk0]
      linear_combination -hd
    · show net0.val.w₃ c * (net0.val.W₂ c (π 2) / s1 2) = α
      rw [π2, s12, div_one]
    · show net0.val.w₃ c * (net0.val.W₂ c (π 3) / s1 3) = -α
      rw [π3, s13, div_div_eq_mul_div, div_one]
      linear_combination net0.val.w₃ c * wa
    · show net0.val.w₃ c * (net0.val.W₂ c (π 4) / s1 4) = β
      rw [π4, s14, div_one]
    · show net0.val.w₃ c * (net0.val.W₂ c (π 5) / s1 5) = -β
      rw [π5, s15, div_div_eq_mul_div, div_one]
      linear_combination net0.val.w₃ c * wb
    · show net0.val.w₃ c * (net0.val.W₂ c (π 6) / s1 6) = 0
      rw [π6, w7]
      simp

end MaxCaterpillar.Fiber.WipNormal73z2
