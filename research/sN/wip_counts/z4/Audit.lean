import research.sN.wip_counts.z4.DiagKink
import MaxCaterpillar.Fiber.Basic

/-! # z4 / Audit (independent checker)

The kept headlines of the partial package `z4`, restated with the project definitions
`ZNet`, `ZNet.eval`, `ZNet.s`, `lin`, `diag`, `relu`, `Maximum` unfolded to library notions
(raw weight arrays, `Finset.sum`, `max 0`, `Finset.sup'`). The target `cform4` is NOT proved;
the `#eval` below checks that no declaration of that name exists in this closure.
-/

set_option autoImplicit false

open BigOperators

namespace MaxCaterpillar.Fiber.WipZ4.Audit

/-- `no_dead_diag`, unfolded. -/
example {N h₁ h₂ : ℕ} [NeZero N] (A : Fin h₁ → Fin N → ℝ) (W : Fin h₂ → Fin h₁ → ℝ)
    (d : Fin h₂ → ℝ)
    (h : ∀ x : Fin N → ℝ, (∑ k, d k * max 0 (∑ j, W k j * max 0 (∑ i, A j i * x i))) =
      Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩, Finset.mem_univ _⟩ x)
    (x : Fin N → ℝ) {a b : ℝ} (hab : a < b) :
    ∃ j, (0 < ∑ i, A j i ∧ 0 < (∑ i, A j i * x i) + b * ∑ i, A j i) ∨
      ((∑ i, A j i) < 0 ∧ 0 < (∑ i, A j i * x i) + a * ∑ i, A j i) :=
  MaxCaterpillar.Fiber.WipZ4.no_dead_diag ⟨A, W, d⟩ h x hab

/-- `breakpoints_overlap`, unfolded. -/
example {N h₁ h₂ : ℕ} [NeZero N] (A : Fin h₁ → Fin N → ℝ) (W : Fin h₂ → Fin h₁ → ℝ)
    (d : Fin h₂ → ℝ)
    (h : ∀ x : Fin N → ℝ, (∑ k, d k * max 0 (∑ j, W k j * max 0 (∑ i, A j i * x i))) =
      Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩, Finset.mem_univ _⟩ x)
    (x : Fin N → ℝ) :
    ∃ p q, 0 < ∑ i, A p i ∧ (∑ i, A q i) < 0 ∧
      -(∑ i, A p i * x i) / (∑ i, A p i) ≤ -(∑ i, A q i * x i) / (∑ i, A q i) :=
  MaxCaterpillar.Fiber.WipZ4.breakpoints_overlap ⟨A, W, d⟩ h x

/-- `diag_kink`, unfolded. -/
example {N h₁ h₂ : ℕ} [NeZero N] (A : Fin h₁ → Fin N → ℝ) (W : Fin h₂ → Fin h₁ → ℝ)
    (d : Fin h₂ → ℝ)
    (h : ∀ x : Fin N → ℝ, (∑ k, d k * max 0 (∑ j, W k j * max 0 (∑ i, A j i * x i))) =
      Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩, Finset.mem_univ _⟩ x)
    (y : Fin N → ℝ) (hpre : ∀ k, (∑ j, W k j * max 0 (∑ i, A j i * y i)) ≠ 0) :
    (∑ k, d k * (if 0 < ∑ j, W k j * max 0 (∑ i, A j i * y i) then
      ∑ j, W k j * (if (∑ i, A j i * y i) = 0 then |∑ i, A j i| else 0) else 0)) = 0 :=
  MaxCaterpillar.Fiber.WipZ4.diag_kink ⟨A, W, d⟩ h y hpre

/-- Applicability in the target setting: every network of `ExactFiber 4 7 3`
(biases allowed) satisfies the hypothesis of `breakpoints_overlap` after dropping biases. -/
example (net : MaxCaterpillar.Fiber.ExactFiber 4 7 3) (x : Fin 4 → ℝ) :
    ∃ p q, 0 < ∑ i, net.val.W₁ p i ∧ (∑ i, net.val.W₁ q i) < 0 ∧
      -(∑ i, net.val.W₁ p i * x i) / (∑ i, net.val.W₁ p i) ≤
        -(∑ i, net.val.W₁ q i * x i) / (∑ i, net.val.W₁ q i) :=
  MaxCaterpillar.Fiber.WipZ4.breakpoints_overlap net.val.toZ
    (net.val.toZ_eval_of_max net.property) x

end MaxCaterpillar.Fiber.WipZ4.Audit

#eval show Lean.CoreM Bool from do
  return (← Lean.getEnv).contains `MaxCaterpillar.Fiber.WipZ4.cform4

#check @MaxCaterpillar.Fiber.WipZ4.no_dead_diag
#check @MaxCaterpillar.Fiber.WipZ4.breakpoints_overlap
#check @MaxCaterpillar.Fiber.WipZ4.diag_kink
#print axioms MaxCaterpillar.Fiber.WipZ4.no_dead_diag
#print axioms MaxCaterpillar.Fiber.WipZ4.breakpoints_overlap
#print axioms MaxCaterpillar.Fiber.WipZ4.diag_kink
