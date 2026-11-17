import research.sN.wip_counts.code73.Path

/-! # Hidden permutations negating a code row or swapping the code pairs -/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipCode73

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber BigOperators

/-! ## Hidden permutations -/

def p23 : Equiv.Perm (Fin 7) where
  toFun := ![0, 1, 3, 2, 4, 5, 6]
  invFun := ![0, 1, 3, 2, 4, 5, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def p45 : Equiv.Perm (Fin 7) where
  toFun := ![0, 1, 2, 3, 5, 4, 6]
  invFun := ![0, 1, 2, 3, 5, 4, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def pSw : Equiv.Perm (Fin 7) where
  toFun := ![0, 1, 4, 5, 2, 3, 6]
  invFun := ![0, 1, 4, 5, 2, 3, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def neg0 (U : Code) : Code := ![![-U 0 0, -U 0 1], ![U 1 0, U 1 1]]

def neg1 (U : Code) : Code := ![![U 0 0, U 0 1], ![-U 1 0, -U 1 1]]

def swp (U : Code) : Code := ![![U 1 0, U 1 1], ![U 0 0, U 0 1]]

lemma rows_p23 (U : Code) (r : Point 4) : (fun j => rows U r (p23 j)) = rows (neg0 U) r := by
  funext j i
  fin_cases j
  · show (![1, -1, 0, 0] : Point 4) i = (![1, -1, 0, 0] : Point 4) i
    rfl
  · show (![0, 0, 1, -1] : Point 4) i = (![0, 0, 1, -1] : Point 4) i
    rfl
  · show (![0, -U 0 0, 0, -U 0 1] : Point 4) i = (![0, -U 0 0, 0, -U 0 1] : Point 4) i
    rfl
  · show (![0, U 0 0, 0, U 0 1] : Point 4) i = (![0, - -U 0 0, 0, - -U 0 1] : Point 4) i
    simp only [neg_neg]
  · show (![0, U 1 0, 0, U 1 1] : Point 4) i = (![0, U 1 0, 0, U 1 1] : Point 4) i
    rfl
  · show (![0, -U 1 0, 0, -U 1 1] : Point 4) i = (![0, -U 1 0, 0, -U 1 1] : Point 4) i
    rfl
  · show r i = r i
    rfl

lemma rows_p45 (U : Code) (r : Point 4) : (fun j => rows U r (p45 j)) = rows (neg1 U) r := by
  funext j i
  fin_cases j
  · show (![1, -1, 0, 0] : Point 4) i = (![1, -1, 0, 0] : Point 4) i
    rfl
  · show (![0, 0, 1, -1] : Point 4) i = (![0, 0, 1, -1] : Point 4) i
    rfl
  · show (![0, U 0 0, 0, U 0 1] : Point 4) i = (![0, U 0 0, 0, U 0 1] : Point 4) i
    rfl
  · show (![0, -U 0 0, 0, -U 0 1] : Point 4) i = (![0, -U 0 0, 0, -U 0 1] : Point 4) i
    rfl
  · show (![0, -U 1 0, 0, -U 1 1] : Point 4) i = (![0, -U 1 0, 0, -U 1 1] : Point 4) i
    rfl
  · show (![0, U 1 0, 0, U 1 1] : Point 4) i = (![0, - -U 1 0, 0, - -U 1 1] : Point 4) i
    simp only [neg_neg]
  · show r i = r i
    rfl

lemma rows_pSw (U : Code) (r : Point 4) : (fun j => rows U r (pSw j)) = rows (swp U) r := by
  funext j i
  fin_cases j
  · show (![1, -1, 0, 0] : Point 4) i = (![1, -1, 0, 0] : Point 4) i
    rfl
  · show (![0, 0, 1, -1] : Point 4) i = (![0, 0, 1, -1] : Point 4) i
    rfl
  · show (![0, U 1 0, 0, U 1 1] : Point 4) i = (![0, U 1 0, 0, U 1 1] : Point 4) i
    rfl
  · show (![0, -U 1 0, 0, -U 1 1] : Point 4) i = (![0, -U 1 0, 0, -U 1 1] : Point 4) i
    rfl
  · show (![0, U 0 0, 0, U 0 1] : Point 4) i = (![0, U 0 0, 0, U 0 1] : Point 4) i
    rfl
  · show (![0, -U 0 0, 0, -U 0 1] : Point 4) i = (![0, -U 0 0, 0, -U 0 1] : Point 4) i
    rfl
  · show r i = r i
    rfl

lemma cmp_p23 (α β : ℝ) : (fun j => cmp α β (p23 j)) = cmp (-α) β := by
  funext j
  fin_cases j
  · show (1 : ℝ) = (1 : ℝ)
    rfl
  · show (-1 : ℝ) = (-1 : ℝ)
    rfl
  · show -α = -α
    rfl
  · show α = - -α
    rw [neg_neg]
  · show β = β
    rfl
  · show -β = -β
    rfl
  · show (0 : ℝ) = (0 : ℝ)
    rfl

lemma cmp_p45 (α β : ℝ) : (fun j => cmp α β (p45 j)) = cmp α (-β) := by
  funext j
  fin_cases j
  · show (1 : ℝ) = (1 : ℝ)
    rfl
  · show (-1 : ℝ) = (-1 : ℝ)
    rfl
  · show α = α
    rfl
  · show -α = -α
    rfl
  · show -β = -β
    rfl
  · show β = - -β
    rw [neg_neg]
  · show (0 : ℝ) = (0 : ℝ)
    rfl

lemma cmp_pSw (α β : ℝ) : (fun j => cmp α β (pSw j)) = cmp β α := by
  funext j
  fin_cases j
  · show (1 : ℝ) = (1 : ℝ)
    rfl
  · show (-1 : ℝ) = (-1 : ℝ)
    rfl
  · show β = β
    rfl
  · show -β = -β
    rfl
  · show α = α
    rfl
  · show -α = -α
    rfl
  · show (0 : ℝ) = (0 : ℝ)
    rfl

lemma dual_neg0 {U : Code} {α β : ℝ} (hd : Dual U α β) : Dual (neg0 U) (-α) β := by
  obtain ⟨d1, d2⟩ := hd
  constructor
  · show -α * -U 0 0 + β * U 1 0 = 1
    linarith
  · show -α * -U 0 1 + β * U 1 1 = -1
    linarith

lemma dual_neg1 {U : Code} {α β : ℝ} (hd : Dual U α β) : Dual (neg1 U) α (-β) := by
  obtain ⟨d1, d2⟩ := hd
  constructor
  · show α * U 0 0 + -β * -U 1 0 = 1
    linarith
  · show α * U 0 1 + -β * -U 1 1 = -1
    linarith

lemma dual_swp {U : Code} {α β : ℝ} (hd : Dual U α β) : Dual (swp U) β α := by
  obtain ⟨d1, d2⟩ := hd
  constructor
  · show β * U 1 0 + α * U 0 0 = 1
    linarith
  · show β * U 1 1 + α * U 0 1 = -1
    linarith

lemma cdet_neg0 (U : Code) : cdet (neg0 U) = -cdet U := by
  show -U 0 0 * U 1 1 - -U 0 1 * U 1 0 = -(U 0 0 * U 1 1 - U 0 1 * U 1 0)
  ring

lemma cdet_neg1 (U : Code) : cdet (neg1 U) = -cdet U := by
  show U 0 0 * -U 1 1 - U 0 1 * -U 1 0 = -(U 0 0 * U 1 1 - U 0 1 * U 1 0)
  ring

lemma cdet_swp (U : Code) : cdet (swp U) = -cdet U := by
  show U 1 0 * U 0 1 - U 1 1 * U 0 0 = -(U 0 0 * U 1 1 - U 0 1 * U 1 0)
  ring

end MaxCaterpillar.Fiber.WipCode73
