import research.sN.wip_counts.sep66.SepInv

/-! # Closed cones around the mixed, star-nonroot and fork first matrices

Each cone is a closed subset of the matrix space `Mat = Fin 6 → Fin 4 → ℝ`, contains the
canonical (unpermuted, positively row-scaled) template of its form, and also contains the
possible limits of that form.

* `ConeM`: rows `a₀(x₀-x₁), a₁(x₁-x₂), a₂(x₃-x₂), (u, -(u+v), v, 0), a₄ x₂, -a₅ x₂`,
  `aᵢ, u, v ≥ 0` (mixed `t = u/v`; `u = 0` is the paired wall, `v = 0` a duplicate).
* `ConeSN`: rows `a₀(x₀-x₂), a₁(x₁-x₂), a₂(x₃-x₂), (a,b,0,c)` with `a+b+c = 0`, `±x₂`.
* `ConeF`: rows `a₀(x₀-x₂), a₁(x₁-x₂), (-u₀,-u₁,0,u₀+u₁), (-v₀,-v₁,v₀+v₁-v₃,v₃)`,
  `±x₂`, with `uᵢ, vᵢ ≥ 0`, `v₃ ≥ v₀, v₁` and `v₀ u₁ = v₁ u₀`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MaxCaterpillar.Fiber.WipSep66

open BigOperators

theorem cont_ent (j : Fin 6) (i : Fin 4) : Continuous fun B : Mat => B j i :=
  (continuous_apply i).comp (continuous_apply j)

noncomputable def tplM (a0 a1 a2 u v a4 a5 : ℝ) : Mat :=
  ![![a0, -a0, 0, 0], ![0, a1, -a1, 0], ![0, 0, -a2, a2], ![u, -(u + v), v, 0],
    ![0, 0, a4, 0], ![0, 0, -a5, 0]]

noncomputable def tplSN (a0 a1 a2 a b c a4 a5 : ℝ) : Mat :=
  ![![a0, 0, -a0, 0], ![0, a1, -a1, 0], ![0, 0, -a2, a2], ![a, b, 0, c],
    ![0, 0, a4, 0], ![0, 0, -a5, 0]]

noncomputable def tplF (a0 a1 u0 u1 v0 v1 v3 a4 a5 : ℝ) : Mat :=
  ![![a0, 0, -a0, 0], ![0, a1, -a1, 0], ![-u0, -u1, 0, u0 + u1],
    ![-v0, -v1, v0 + v1 - v3, v3], ![0, 0, a4, 0], ![0, 0, -a5, 0]]

noncomputable def tplS (s0 s1 s2 s3 b s4 s5 : ℝ) : Mat :=
  ![![s0, -s0, 0, 0], ![0, s1, -s1, 0], ![0, 0, -s2, s2], ![s3, b - s3, -b, 0],
    ![0, 0, s4, 0], ![0, 0, -s5, 0]]

/-- The closed star cone (`b = s₃ r`, `0 ≤ b ≤ s₃`). -/
def ConeS (B : Mat) : Prop :=
  0 ≤ B 0 0 ∧ 0 ≤ B 1 1 ∧ 0 ≤ B 2 3 ∧ 0 ≤ -B 3 2 ∧ -B 3 2 ≤ B 3 0 ∧ 0 ≤ B 4 2 ∧
    0 ≤ -B 5 2 ∧ B = tplS (B 0 0) (B 1 1) (B 2 3) (B 3 0) (-B 3 2) (B 4 2) (-B 5 2)

def ConeM (B : Mat) : Prop :=
  0 ≤ B 0 0 ∧ 0 ≤ B 1 1 ∧ 0 ≤ B 2 3 ∧ 0 ≤ B 3 0 ∧ 0 ≤ B 3 2 ∧ 0 ≤ B 4 2 ∧ 0 ≤ -B 5 2 ∧
    B = tplM (B 0 0) (B 1 1) (B 2 3) (B 3 0) (B 3 2) (B 4 2) (-B 5 2)

def ConeSN (B : Mat) : Prop :=
  0 ≤ B 0 0 ∧ 0 ≤ B 1 1 ∧ 0 ≤ B 2 3 ∧ B 3 0 + B 3 1 + B 3 3 = 0 ∧ 0 ≤ B 4 2 ∧
    0 ≤ -B 5 2 ∧
    B = tplSN (B 0 0) (B 1 1) (B 2 3) (B 3 0) (B 3 1) (B 3 3) (B 4 2) (-B 5 2)

def ConeF (B : Mat) : Prop :=
  0 ≤ B 0 0 ∧ 0 ≤ B 1 1 ∧ 0 ≤ -B 2 0 ∧ 0 ≤ -B 2 1 ∧ 0 ≤ -B 3 0 ∧ 0 ≤ -B 3 1 ∧
    -B 3 0 ≤ B 3 3 ∧ -B 3 1 ≤ B 3 3 ∧ B 3 0 * B 2 1 = B 3 1 * B 2 0 ∧ 0 ≤ B 4 2 ∧
    0 ≤ -B 5 2 ∧
    B = tplF (B 0 0) (B 1 1) (-B 2 0) (-B 2 1) (-B 3 0) (-B 3 1) (B 3 3) (B 4 2) (-B 5 2)

/-! ## Closedness -/

macro "cone_cont" : tactic => `(tactic| (
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  fin_cases j <;> fin_cases i <;> simp only [tplM, tplSN, tplF, tplS, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.cons_val_succ, Matrix.cons_val_zero', Matrix.cons_val_succ']
  all_goals first
    | exact continuous_const
    | exact cont_ent _ _
    | exact (cont_ent _ _).neg
    | exact (cont_ent _ _).neg.neg
    | exact ((cont_ent _ _).add (cont_ent _ _)).neg
    | exact (cont_ent _ _).neg.add (cont_ent _ _).neg
    | exact ((cont_ent _ _).neg.add (cont_ent _ _).neg).sub (cont_ent _ _)
    | exact (cont_ent _ _).neg.sub (cont_ent _ _)
    | exact (cont_ent _ _).neg.neg.sub (cont_ent _ _)))

theorem continuous_tplS_ent : Continuous fun B : Mat =>
    tplS (B 0 0) (B 1 1) (B 2 3) (B 3 0) (-B 3 2) (B 4 2) (-B 5 2) := by
  cone_cont

theorem continuous_tplM_ent : Continuous fun B : Mat =>
    tplM (B 0 0) (B 1 1) (B 2 3) (B 3 0) (B 3 2) (B 4 2) (-B 5 2) := by
  cone_cont

theorem continuous_tplSN_ent : Continuous fun B : Mat =>
    tplSN (B 0 0) (B 1 1) (B 2 3) (B 3 0) (B 3 1) (B 3 3) (B 4 2) (-B 5 2) := by
  cone_cont

theorem continuous_tplF_ent : Continuous fun B : Mat =>
    tplF (B 0 0) (B 1 1) (-B 2 0) (-B 2 1) (-B 3 0) (-B 3 1) (B 3 3) (B 4 2) (-B 5 2) := by
  cone_cont

theorem isClosed_coneS : IsClosed {B : Mat | ConeS B} := by
  unfold ConeS
  simp only [Set.setOf_and]
  exact (isClosed_le continuous_const (cont_ent 0 0)).inter <|
    (isClosed_le continuous_const (cont_ent 1 1)).inter <|
    (isClosed_le continuous_const (cont_ent 2 3)).inter <|
    (isClosed_le continuous_const (cont_ent 3 2).neg).inter <|
    (isClosed_le (cont_ent 3 2).neg (cont_ent 3 0)).inter <|
    (isClosed_le continuous_const (cont_ent 4 2)).inter <|
    (isClosed_le continuous_const (cont_ent 5 2).neg).inter <|
    isClosed_eq continuous_id continuous_tplS_ent

theorem isClosed_coneM : IsClosed {B : Mat | ConeM B} := by
  unfold ConeM
  simp only [Set.setOf_and]
  exact (isClosed_le continuous_const (cont_ent 0 0)).inter <|
    (isClosed_le continuous_const (cont_ent 1 1)).inter <|
    (isClosed_le continuous_const (cont_ent 2 3)).inter <|
    (isClosed_le continuous_const (cont_ent 3 0)).inter <|
    (isClosed_le continuous_const (cont_ent 3 2)).inter <|
    (isClosed_le continuous_const (cont_ent 4 2)).inter <|
    (isClosed_le continuous_const (cont_ent 5 2).neg).inter <|
    isClosed_eq continuous_id continuous_tplM_ent

theorem isClosed_coneSN : IsClosed {B : Mat | ConeSN B} := by
  unfold ConeSN
  simp only [Set.setOf_and]
  exact (isClosed_le continuous_const (cont_ent 0 0)).inter <|
    (isClosed_le continuous_const (cont_ent 1 1)).inter <|
    (isClosed_le continuous_const (cont_ent 2 3)).inter <|
    (isClosed_eq (((cont_ent 3 0).add (cont_ent 3 1)).add (cont_ent 3 3))
      continuous_const).inter <|
    (isClosed_le continuous_const (cont_ent 4 2)).inter <|
    (isClosed_le continuous_const (cont_ent 5 2).neg).inter <|
    isClosed_eq continuous_id continuous_tplSN_ent

theorem isClosed_coneF : IsClosed {B : Mat | ConeF B} := by
  unfold ConeF
  simp only [Set.setOf_and]
  exact (isClosed_le continuous_const (cont_ent 0 0)).inter <|
    (isClosed_le continuous_const (cont_ent 1 1)).inter <|
    (isClosed_le continuous_const (cont_ent 2 0).neg).inter <|
    (isClosed_le continuous_const (cont_ent 2 1).neg).inter <|
    (isClosed_le continuous_const (cont_ent 3 0).neg).inter <|
    (isClosed_le continuous_const (cont_ent 3 1).neg).inter <|
    (isClosed_le (cont_ent 3 0).neg (cont_ent 3 3)).inter <|
    (isClosed_le (cont_ent 3 1).neg (cont_ent 3 3)).inter <|
    (isClosed_eq ((cont_ent 3 0).mul (cont_ent 2 1))
      ((cont_ent 3 1).mul (cont_ent 2 0))).inter <|
    (isClosed_le continuous_const (cont_ent 4 2)).inter <|
    (isClosed_le continuous_const (cont_ent 5 2).neg).inter <|
    isClosed_eq continuous_id continuous_tplF_ent

end MaxCaterpillar.Fiber.WipSep66
