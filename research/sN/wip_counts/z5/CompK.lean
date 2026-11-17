import research.sN.wip_counts.z5.Rows3

/-! # z5 / CompK: the coefficients of the comparison neuron

`comp_decomp` : `G_c = K₁⁺σ(u) + K₁⁻σ(-u) + K₂⁺σ(v) + K₂⁻σ(-v) + K₃⁺σ(z) + K₃⁻σ(-z)` with
`u = x_p - x_q`, `v = x_r - x_s`, `z = ν₃·x`, the coefficients being sums over the three row
classes (`K1p`, `K1m`, `K2p`, `K2m`, `K3p`, `K3m`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators Classical MaxCaterpillar MaxCaterpillar.Frontier
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 MaxCaterpillar.Fiber.WipNormal73z2

variable {nt : ZNet 4 7 3}

section Classes

variable (nt) (c : Fin 3) (p q r s : Fin 4) (ν3 : Point 4)

def cl1 (j : Fin 7) : Prop := nt.W c j ≠ 0 ∧ ∃ κ : ℝ, nt.A j = κ • (unitVec p - unitVec q)
def cl2 (j : Fin 7) : Prop :=
  nt.W c j ≠ 0 ∧ ¬ cl1 nt c p q j ∧ ∃ κ : ℝ, nt.A j = κ • ν3
def cl3 (j : Fin 7) : Prop := nt.W c j ≠ 0 ∧ ¬ cl1 nt c p q j ∧ ¬ cl2 nt c p q ν3 j ∧
  ∃ κ : ℝ, nt.A j = κ • (unitVec r - unitVec s)

noncomputable def kap (v : Point 4) (j : Fin 7) : ℝ :=
  if h : ∃ κ : ℝ, nt.A j = κ • v then Classical.choose h else 0

lemma kap_spec {v : Point 4} {j : Fin 7} (h : ∃ κ : ℝ, nt.A j = κ • v) :
    nt.A j = kap nt v j • v := by
  unfold kap
  rw [dif_pos h]
  exact Classical.choose_spec h

noncomputable def K1p : ℝ := ∑ j, if cl1 nt c p q j then nt.W c j * relu (kap nt (unitVec p - unitVec q) j) else 0
noncomputable def K1m : ℝ := ∑ j, if cl1 nt c p q j then nt.W c j * relu (-kap nt (unitVec p - unitVec q) j) else 0
noncomputable def K3p : ℝ := ∑ j, if cl2 nt c p q ν3 j then nt.W c j * relu (kap nt ν3 j) else 0
noncomputable def K3m : ℝ := ∑ j, if cl2 nt c p q ν3 j then nt.W c j * relu (-kap nt ν3 j) else 0
noncomputable def K2p : ℝ := ∑ j, if cl3 nt c p q r s ν3 j then nt.W c j * relu (kap nt (unitVec r - unitVec s) j) else 0
noncomputable def K2m : ℝ := ∑ j, if cl3 nt c p q r s ν3 j then nt.W c j * relu (-kap nt (unitVec r - unitVec s) j) else 0

end Classes

lemma relu_lin_smul (κ : ℝ) (v x : Point 4) :
    relu (lin (κ • v) x) = relu κ * relu (lin v x) + relu (-κ) * relu (-lin v x) := by
  rw [lin_smul_left, relu_mul_decomp']

/-- **The decomposition of the comparison neuron.** -/
theorem comp_decomp (c : Fin 3) (p q r s : Fin 4) (ν3 : Point 4)
    (hrows3 : ∀ j, nt.W c j ≠ 0 → (∃ κ : ℝ, nt.A j = κ • (unitVec p - unitVec q)) ∨
      (∃ κ : ℝ, nt.A j = κ • ν3) ∨ (∃ κ : ℝ, nt.A j = κ • (unitVec r - unitVec s)))
    (x : Point 4) :
    preact nt c x = K1p nt c p q * relu (lin (unitVec p - unitVec q) x) +
      K1m nt c p q * relu (-lin (unitVec p - unitVec q) x) +
      K2p nt c p q r s ν3 * relu (lin (unitVec r - unitVec s) x) +
      K2m nt c p q r s ν3 * relu (-lin (unitVec r - unitVec s) x) +
      K3p nt c p q ν3 * relu (lin ν3 x) + K3m nt c p q ν3 * relu (-lin ν3 x) := by
  unfold preact K1p K1m K2p K2m K3p K3m
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hW : nt.W c j = 0
  · have h1 : ¬ cl1 nt c p q j := fun h => h.1 hW
    have h2 : ¬ cl2 nt c p q ν3 j := fun h => h.1 hW
    have h3 : ¬ cl3 nt c p q r s ν3 j := fun h => h.1 hW
    simp only [if_neg h1, if_neg h2, if_neg h3, hW, zero_mul]
    ring
  by_cases h1 : cl1 nt c p q j
  · have h2 : ¬ cl2 nt c p q ν3 j := fun h => h.2.1 h1
    have h3 : ¬ cl3 nt c p q r s ν3 j := fun h => h.2.1 h1
    simp only [if_pos h1, if_neg h2, if_neg h3]
    rw [kap_spec nt h1.2, relu_lin_smul]
    ring
  by_cases h2 : cl2 nt c p q ν3 j
  · have h3 : ¬ cl3 nt c p q r s ν3 j := fun h => h.2.2.1 h2
    simp only [if_neg h1, if_pos h2, if_neg h3]
    rw [kap_spec nt h2.2.2, relu_lin_smul]
    ring
  · rcases hrows3 j hW with hp | hν | hr
    · exact absurd ⟨hW, hp⟩ h1
    · exact absurd ⟨hW, h1, hν⟩ h2
    · have h3 : cl3 nt c p q r s ν3 j := ⟨hW, h1, h2, hr⟩
      simp only [if_neg h1, if_neg h2, if_pos h3]
      rw [kap_spec nt hr, relu_lin_smul]
      ring

end MaxCaterpillar.Fiber.WipZ5
