import research.sN.tr_two_layers.Defs

/-! # Lane N, step N1: the telescoping (6.1)–(6.2)

For `x : Fin (n + 1) → ℝ` the maximum is the root coordinate plus the increments
`max(x₀, …, x_{m+1}) − max(x₀, …, x_m) = relu (x_{m+1} − max(x₀, …, x_m))`, and each increment is
`Fd m` evaluated at the local input `y^{(m)} p = x (castLE p) − x (m + 1)`, `p ≤ m`.
-/

open BigOperators

namespace MaxCaterpillar.TR

/-- Every coordinate is at most the maximum. -/
theorem trN_le_maximum (k : ℕ) (c : Fin (k + 1) → ℝ) (p : Fin (k + 1)) :
    c p ≤ Maximum (k + 1) c :=
  Finset.le_sup' c (Finset.mem_univ p)

/-- The maximum is the least upper bound of the coordinates. -/
theorem trN_maximum_le (k : ℕ) (c : Fin (k + 1) → ℝ) (b : ℝ) (h : ∀ p, c p ≤ b) :
    Maximum (k + 1) c ≤ b :=
  Finset.sup'_le _ _ (fun p _ => h p)

/-- Subtracting a constant commutes with the maximum. -/
theorem trN_maximum_sub_const (k : ℕ) (c : Fin (k + 1) → ℝ) (a : ℝ) :
    Maximum (k + 1) (fun p => c p - a) = Maximum (k + 1) c - a := by
  apply le_antisymm
  · apply trN_maximum_le
    intro p
    have := trN_le_maximum k c p
    linarith
  · have : Maximum (k + 1) c ≤ Maximum (k + 1) (fun p => c p - a) + a := by
      apply trN_maximum_le
      intro p
      have := trN_le_maximum k (fun p => c p - a) p
      simp only at this
      linarith
    linarith

/-- `Fd` at a shifted input: `Fd m (c − a) = relu (a − max c)`. -/
theorem trN_Fd_sub_const (k : ℕ) (c : Fin (k + 1) → ℝ) (a : ℝ) :
    Fd k (fun p => c p - a) = relu (a - Maximum (k + 1) c) := by
  unfold Fd
  rw [trN_maximum_sub_const]
  congr 1
  ring

/-- Splitting off the last coordinate: `max(x₀, …, x_{k+1}) = max(max(x₀, …, x_k), x_{k+1})`. -/
theorem trN_maximum_castSucc (k : ℕ) (x : Fin (k + 1 + 1) → ℝ) :
    Maximum (k + 1 + 1) x =
      max (Maximum (k + 1) (fun p => x (Fin.castSucc p))) (x (Fin.last (k + 1))) := by
  apply le_antisymm
  · apply trN_maximum_le
    intro p
    induction p using Fin.lastCases with
    | last => exact le_max_right _ _
    | cast i =>
        exact le_trans (trN_le_maximum k (fun p => x (Fin.castSucc p)) i) (le_max_left _ _)
  · apply max_le
    · apply trN_maximum_le
      intro p
      exact trN_le_maximum (k + 1) x (Fin.castSucc p)
    · exact trN_le_maximum (k + 1) x (Fin.last (k + 1))

/-- `max A b = A + relu (b − A)`. -/
theorem trN_max_eq_add_relu (A b : ℝ) : max A b = A + relu (b - A) := by
  unfold relu
  rcases le_total A b with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_left (by linarith)]
    ring

/-- **Telescoping (6.1)–(6.2).** The maximum of `x : Fin (n + 1) → ℝ` is the root coordinate
plus the incremental maxima `Fd m` of the local inputs `y^{(m)} p = x (castLE p) − x (m + 1)`,
`p ≤ m`, for `m < n`. -/
theorem maximum_eq_root_add_sum (n : ℕ) (x : Fin (n + 1) → ℝ) :
    Maximum (n + 1) x = x 0 + ∑ m : Fin n,
      Fd m (fun p => x (Fin.castLE (Nat.succ_le_succ m.isLt.le) p) - x (Fin.succ m)) := by
  revert x
  induction n with
  | zero =>
      intro x
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      apply le_antisymm
      · apply trN_maximum_le
        intro p
        induction p using Fin.cases with
        | zero => exact le_refl _
        | succ i => exact i.elim0
      · exact trN_le_maximum 0 x 0
  | succ n ih =>
      intro x
      have hA := ih (fun p => x (Fin.castSucc p))
      have h1 : ∑ m : Fin n, Fd (Fin.castSucc m : ℕ)
            (fun p => x (Fin.castLE (Nat.le_succ_of_le (Fin.castSucc m).isLt) p) -
              x (Fin.succ (Fin.castSucc m))) =
          ∑ m : Fin n, Fd m
            (fun p => x (Fin.castSucc (Fin.castLE (Nat.le_succ_of_le m.isLt) p)) -
              x (Fin.castSucc (Fin.succ m))) :=
        Finset.sum_congr rfl (fun m _ => rfl)
      have h2 : Fd (Fin.last n : ℕ)
            (fun p => x (Fin.castLE (Nat.le_succ_of_le (Fin.last n).isLt) p) -
              x (Fin.succ (Fin.last n))) =
          relu (x (Fin.last (n + 1)) - Maximum (n + 1) (fun p => x (Fin.castSucc p))) :=
        trN_Fd_sub_const n (fun p => x (Fin.castSucc p)) (x (Fin.last (n + 1)))
      rw [Fin.sum_univ_castSucc, trN_maximum_castSucc n x, trN_max_eq_add_relu, h1, h2]
      rw [Fin.castSucc_zero] at hA
      linarith

/-- The maximum of a single coordinate. -/
theorem trN_maximum_of_eq_zero (k : ℕ) (hk : k = 0) (c : Fin (k + 1) → ℝ) :
    Maximum (k + 1) c = c 0 := by
  subst hk
  apply le_antisymm
  · apply trN_maximum_le
    intro p
    induction p using Fin.cases with
    | zero => exact le_refl _
    | succ i => exact i.elim0
  · exact trN_le_maximum 0 c 0

/-- Sanity check at `n = 1`: `max(x₀, x₁) = x₀ + relu (x₁ − x₀)`. -/
example (x : Fin 2 → ℝ) : Maximum 2 x = x 0 + relu (x 1 - x 0) := by
  rw [maximum_eq_root_add_sum 1 x, Fin.sum_univ_one, trN_Fd_sub_const,
    trN_maximum_of_eq_zero ((0 : Fin 1) : ℕ) rfl]
  rfl

end MaxCaterpillar.TR

#print axioms MaxCaterpillar.TR.maximum_eq_root_add_sum
