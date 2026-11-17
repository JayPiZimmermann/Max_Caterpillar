import research.sN.fiber_counts.c63.MovesSym

/-! # Moving the anchor code

The canonical networks `can sg U` over all invertible anchor codes `U` lie in one component
of the symmetry quotient (for each type `sg`): rows of `U` are moved linearly while the
determinant keeps its sign, and sign changes / the row swap are hidden permutations.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.C63

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Count65.Paired

/-! ## Continuity helpers -/

section cont
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

lemma cont_v3 {f0 f1 f2 : X → Y} (h0 : Continuous f0) (h1 : Continuous f1)
    (h2 : Continuous f2) : Continuous (fun x => (![f0 x, f1 x, f2 x] : Fin 3 → Y)) :=
  continuous_pi fun i => by fin_cases i; exacts [h0, h1, h2]

lemma cont_v4 {f0 f1 f2 f3 : X → Y} (h0 : Continuous f0) (h1 : Continuous f1)
    (h2 : Continuous f2) (h3 : Continuous f3) :
    Continuous (fun x => (![f0 x, f1 x, f2 x, f3 x] : Fin 4 → Y)) :=
  continuous_pi fun i => by fin_cases i; exacts [h0, h1, h2, h3]

lemma cont_v6 {f0 f1 f2 f3 f4 f5 : X → Y} (h0 : Continuous f0) (h1 : Continuous f1)
    (h2 : Continuous f2) (h3 : Continuous f3) (h4 : Continuous f4) (h5 : Continuous f5) :
    Continuous (fun x => (![f0 x, f1 x, f2 x, f3 x, f4 x, f5 x] : Fin 6 → Y)) :=
  continuous_pi fun i => by fin_cases i; exacts [h0, h1, h2, h3, h4, h5]

end cont

lemma continuous_canon {X : Type*} [TopologicalSpace X] (sg : Bool) (U : X → Code)
    (β κ : X → Fin 2 → ℝ) (hU : ∀ i j, Continuous fun x => U x i j)
    (hβ : ∀ i, Continuous fun x => β x i) (hκ : ∀ i, Continuous fun x => κ x i) :
    Continuous (fun x => canon sg (U x) (β x) (κ x)) := by
  have hW1 : Continuous (fun x => pairedRows (U x)) := by
    show Continuous (fun x => (![![1, -1, 0, 0], ![0, 0, 1, -1],
      ![0, U x 0 0, 0, U x 0 1], ![0, -U x 0 0, 0, -U x 0 1],
      ![0, U x 1 0, 0, U x 1 1], ![0, -U x 1 0, 0, -U x 1 1]] : Fin 6 → Point 4))
    exact cont_v6 continuous_const continuous_const
      (cont_v4 continuous_const (hU 0 0) continuous_const (hU 0 1))
      (cont_v4 continuous_const (hU 0 0).neg continuous_const (hU 0 1).neg)
      (cont_v4 continuous_const (hU 1 0) continuous_const (hU 1 1))
      (cont_v4 continuous_const (hU 1 0).neg continuous_const (hU 1 1).neg)
  have hk : Continuous (fun x => (![1, -1, κ x 0, -κ x 0, κ x 1, -κ x 1] : Fin 6 → ℝ)) :=
    cont_v6 continuous_const continuous_const (hκ 0) (hκ 0).neg (hκ 1) (hκ 1).neg
  cases sg
  · apply (continuous_network_iff _).mpr
    refine ⟨hW1, continuous_const, ?_, continuous_const, continuous_const, continuous_const⟩
    show Continuous (fun x => (![![0, 1, relu (β x 0), relu (-β x 0), relu (β x 1),
        relu (-β x 1)],
      ![0, 0, relu (-β x 0), relu (β x 0), relu (-β x 1), relu (β x 1)],
      ![1, -1, κ x 0, -κ x 0, κ x 1, -κ x 1]] : Fin 3 → Fin 6 → ℝ))
    exact cont_v3
      (cont_v6 continuous_const continuous_const (continuous_relu.comp (hβ 0))
        (continuous_relu.comp (hβ 0).neg) (continuous_relu.comp (hβ 1))
        (continuous_relu.comp (hβ 1).neg))
      (cont_v6 continuous_const continuous_const (continuous_relu.comp (hβ 0).neg)
        (continuous_relu.comp (hβ 0)) (continuous_relu.comp (hβ 1).neg)
        (continuous_relu.comp (hβ 1)))
      hk
  · apply (continuous_network_iff _).mpr
    refine ⟨hW1, continuous_const, ?_, continuous_const, continuous_const, continuous_const⟩
    show Continuous (fun x => (![![0, 1, β x 0, -β x 0, β x 1, -β x 1],
      ![0, -1, -β x 0, β x 0, -β x 1, β x 1],
      ![1, -1, κ x 0, -κ x 0, κ x 1, -κ x 1]] : Fin 3 → Fin 6 → ℝ))
    exact cont_v3
      (cont_v6 continuous_const continuous_const (hβ 0) (hβ 0).neg (hβ 1) (hβ 1).neg)
      (cont_v6 continuous_const continuous_const (hβ 0).neg (hβ 0) (hβ 1).neg (hβ 1))
      hk

/-- A continuous family of dual data gives a path of canonical networks. -/
lemma canon_line (sg : Bool) (U : ℝ → Code) (β κ : ℝ → Fin 2 → ℝ)
    (hU : ∀ i j, ContinuousOn (fun τ => U τ i j) (Set.Icc (0 : ℝ) 1))
    (hβ : ∀ i, ContinuousOn (fun τ => β τ i) (Set.Icc (0 : ℝ) 1))
    (hκ : ∀ i, ContinuousOn (fun τ => κ τ i) (Set.Icc (0 : ℝ) 1))
    (hD : ∀ τ ∈ Set.Icc (0 : ℝ) 1, Dual (U τ) (β τ) (κ τ)) :
    ConnN (canon sg (U 0) (β 0) (κ 0)) (canon sg (U 1) (β 1) (κ 1)) := by
  apply ConnN.of_line (fun τ => canon sg (U τ) (β τ) (κ τ))
  · rw [continuousOn_iff_continuous_restrict]
    exact continuous_canon sg (fun x : Set.Icc (0 : ℝ) 1 => U x) (fun x => β x) (fun x => κ x)
      (fun i j => continuousOn_iff_continuous_restrict.mp (hU i j))
      (fun i => continuousOn_iff_continuous_restrict.mp (hβ i))
      (fun i => continuousOn_iff_continuous_restrict.mp (hκ i))
  · intro τ hτ
    exact canon_exact sg (hD τ hτ)

/-! ## The dual data of an invertible code -/

/-- Coefficients of `x3` in the code coordinates. -/
noncomputable def bet (U : Code) : Fin 2 → ℝ := ![-U 1 0 / cdet U, U 0 0 / cdet U]

/-- Coefficients of `x1 - x3` in the code coordinates. -/
noncomputable def kap (U : Code) : Fin 2 → ℝ :=
  ![(U 1 1 + U 1 0) / cdet U, -(U 0 1 + U 0 0) / cdet U]

lemma dual_of_det {U : Code} (h : cdet U ≠ 0) : Dual U (bet U) (kap U) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · show -U 1 0 / cdet U * U 0 0 + U 0 0 / cdet U * U 1 0 = 0
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
    ring
  · show -U 1 0 / cdet U * U 0 1 + U 0 0 / cdet U * U 1 1 = 1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
    unfold cdet
    ring
  · show (U 1 1 + U 1 0) / cdet U * U 0 0 + -(U 0 1 + U 0 0) / cdet U * U 1 0 = 1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
    unfold cdet
    ring
  · show (U 1 1 + U 1 0) / cdet U * U 0 1 + -(U 0 1 + U 0 0) / cdet U * U 1 1 = -1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
    unfold cdet
    ring

/-- The canonical network of type `sg` over an anchor code. -/
noncomputable def can (sg : Bool) (U : Code) : Network 4 6 3 := canon sg U (bet U) (kap U)

/-! ## Linear moves -/

/-- Entrywise interpolation of anchor codes. -/
def lerp (U V : Code) (τ : ℝ) : Code := fun i j => (1 - τ) * U i j + τ * V i j

theorem move (sg : Bool) (U V : Code)
    (h : ∀ τ ∈ Set.Icc (0 : ℝ) 1, cdet (lerp U V τ) ≠ 0) : ConnN (can sg U) (can sg V) := by
  have hc : ∀ i j, Continuous (fun τ : ℝ => lerp U V τ i j) := fun i j =>
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hd : Continuous (fun τ : ℝ => cdet (lerp U V τ)) :=
    ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
  have hβ : ∀ i, ContinuousOn (fun τ => bet (lerp U V τ) i) (Set.Icc (0 : ℝ) 1) := by
    intro i
    fin_cases i
    · exact (hc 1 0).neg.continuousOn.div hd.continuousOn h
    · exact (hc 0 0).continuousOn.div hd.continuousOn h
  have hκ : ∀ i, ContinuousOn (fun τ => kap (lerp U V τ) i) (Set.Icc (0 : ℝ) 1) := by
    intro i
    fin_cases i
    · exact ((hc 1 1).add (hc 1 0)).continuousOn.div hd.continuousOn h
    · exact ((hc 0 1).add (hc 0 0)).neg.continuousOn.div hd.continuousOn h
  have hl := canon_line sg (lerp U V) (fun τ => bet (lerp U V τ)) (fun τ => kap (lerp U V τ))
    (fun i j => (hc i j).continuousOn) hβ hκ (fun τ hτ => dual_of_det (h τ hτ))
  have e0 : lerp U V 0 = U := by
    funext i j
    show (1 - 0) * U i j + 0 * V i j = U i j
    ring
  have e1 : lerp U V 1 = V := by
    funext i j
    show (1 - 1) * U i j + 1 * V i j = V i j
    ring
  simp only [e0, e1] at hl
  exact hl

lemma mix_ne (d e τ : ℝ) (h : 0 < d * e) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - τ) * d + τ * e ≠ 0 := by
  intro h0
  have hd : d ≠ 0 := by
    rintro rfl
    simp at h
  have A : 0 < d * d := mul_self_pos.mpr hd
  have e' : (1 - τ) * (d * d) + τ * (d * e) = 0 := by linear_combination d * h0
  rcases le_total τ (1 / 2) with ht | ht
  · nlinarith [mul_nonneg hτ.1 h.le, mul_pos (show (0 : ℝ) < 1 - τ by linarith) A]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) A.le, mul_pos (show (0 : ℝ) < τ by linarith) h]

lemma cdet_lerp_row0 (U V : Code) (h10 : V 1 0 = U 1 0) (h11 : V 1 1 = U 1 1) (τ : ℝ) :
    cdet (lerp U V τ) = (1 - τ) * cdet U + τ * cdet V := by
  unfold cdet lerp
  rw [h10, h11]
  ring

lemma cdet_lerp_row1 (U V : Code) (h00 : V 0 0 = U 0 0) (h01 : V 0 1 = U 0 1) (τ : ℝ) :
    cdet (lerp U V τ) = (1 - τ) * cdet U + τ * cdet V := by
  unfold cdet lerp
  rw [h00, h01]
  ring

theorem move_row0 (sg : Bool) (U V : Code) (h10 : V 1 0 = U 1 0) (h11 : V 1 1 = U 1 1)
    (hpos : 0 < cdet U * cdet V) : ConnN (can sg U) (can sg V) :=
  move sg U V (fun τ hτ => by
    rw [cdet_lerp_row0 U V h10 h11]
    exact mix_ne _ _ τ hpos hτ)

theorem move_row1 (sg : Bool) (U V : Code) (h00 : V 0 0 = U 0 0) (h01 : V 0 1 = U 0 1)
    (hpos : 0 < cdet U * cdet V) : ConnN (can sg U) (can sg V) :=
  move sg U V (fun τ hτ => by
    rw [cdet_lerp_row1 U V h00 h01]
    exact mix_ne _ _ τ hpos hτ)

/-! ## Symmetry moves -/

lemma sym_move (sg : Bool) {U U' : Code} {β κ β' κ' : Fin 2 → ℝ} (p : Equiv.Perm (Fin 6))
    (hD : Dual U β κ)
    (e : permuteHidden (canon sg U β κ) p (Equiv.refl _) = canon sg U' β' κ') :
    ConnN (canon sg U β κ) (canon sg U' β' κ') := by
  let x : Fib := ⟨canon sg U β κ, canon_exact sg hD⟩
  have s := ConnN.of_sym (EqvGen.rel _ _ (SymmetryStep.hidden x p (Equiv.refl _)))
  have e' : (permuteHiddenFiber p (Equiv.refl _) x).val = canon sg U' β' κ' := e
  rw [e'] at s
  exact s

theorem move_neg0 (sg : Bool) (U : Code) (h : cdet U ≠ 0) : ConnN (can sg U) (can sg (neg0 U)) := by
  have hD := dual_of_det h
  have h' : cdet (neg0 U) ≠ 0 := by rw [cdet_neg0]; exact neg_ne_zero.mpr h
  exact (sym_move sg p23 hD (canon_neg0 sg U _ _)).trans
    (canon_connN sg (dual_neg0 hD) (dual_of_det h'))

theorem move_neg1 (sg : Bool) (U : Code) (h : cdet U ≠ 0) : ConnN (can sg U) (can sg (neg1 U)) := by
  have hD := dual_of_det h
  have h' : cdet (neg1 U) ≠ 0 := by rw [cdet_neg1]; exact neg_ne_zero.mpr h
  exact (sym_move sg p45 hD (canon_neg1 sg U _ _)).trans
    (canon_connN sg (dual_neg1 hD) (dual_of_det h'))

theorem move_swp (sg : Bool) (U : Code) (h : cdet U ≠ 0) : ConnN (can sg U) (can sg (swp U)) := by
  have hD := dual_of_det h
  have h' : cdet (swp U) ≠ 0 := by rw [cdet_swp]; exact neg_ne_zero.mpr h
  exact (sym_move sg pSw hD (canon_swp sg U _ _)).trans
    (canon_connN sg (dual_swp hD) (dual_of_det h'))

/-! ## Reduction to the identity code -/

/-- Diagonal anchor code. -/
def diag (p q : ℝ) : Code := ![![p, 0], ![0, q]]

lemma cdet_diag (p q : ℝ) : cdet (diag p q) = p * q := by
  show p * q - 0 * 0 = p * q
  ring

lemma neg0_diag (p q : ℝ) : neg0 (diag p q) = diag (-p) q := by
  funext i j
  fin_cases i <;> fin_cases j
  · show -p = -p
    rfl
  · show -(0 : ℝ) = 0
    exact neg_zero
  · show (0 : ℝ) = 0
    rfl
  · show q = q
    rfl

lemma neg1_diag (p q : ℝ) : neg1 (diag p q) = diag p (-q) := by
  funext i j
  fin_cases i <;> fin_cases j
  · show p = p
    rfl
  · show (0 : ℝ) = 0
    rfl
  · show -(0 : ℝ) = 0
    exact neg_zero
  · show -q = -q
    rfl

lemma diag_pos (sg : Bool) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    ConnN (can sg (diag p q)) (can sg (diag 1 1)) := by
  have s1 : ConnN (can sg (diag p q)) (can sg (diag 1 q)) :=
    move_row0 sg (diag p q) (diag 1 q) rfl rfl (by
      rw [cdet_diag, cdet_diag]
      positivity)
  have s2 : ConnN (can sg (diag 1 q)) (can sg (diag 1 1)) :=
    move_row1 sg (diag 1 q) (diag 1 1) rfl rfl (by
      rw [cdet_diag, cdet_diag]
      positivity)
  exact s1.trans s2

lemma diag_any (sg : Bool) (p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
    ConnN (can sg (diag p q)) (can sg (diag 1 1)) := by
  have A : ∀ p q : ℝ, 0 < q → p ≠ 0 → ConnN (can sg (diag p q)) (can sg (diag 1 1)) := by
    intro p q hq hp
    rcases lt_or_gt_of_ne hp with h | h
    · have s := move_neg0 sg (diag p q) (by rw [cdet_diag]; exact mul_ne_zero hp hq.ne')
      rw [neg0_diag] at s
      exact s.trans (diag_pos sg (-p) q (by linarith) hq)
    · exact diag_pos sg p q h hq
  rcases lt_or_gt_of_ne hq with h | h
  · have s := move_neg1 sg (diag p q) (by rw [cdet_diag]; exact mul_ne_zero hp hq)
    rw [neg1_diag] at s
    exact s.trans (A p (-q) (by linarith) hp)
  · exact A p q h hp

/-- **All canonical networks of one type lie in one component.** -/
theorem can_connN (sg : Bool) (U : Code) (h : cdet U ≠ 0) :
    ConnN (can sg U) (can sg (diag 1 1)) := by
  have key : ∀ U : Code, cdet U ≠ 0 → U 1 1 ≠ 0 → ConnN (can sg U) (can sg (diag 1 1)) := by
    intro U h hd
    let V1 : Code := ![![U 1 1 * cdet U, 0], ![U 1 0, U 1 1]]
    have hV1 : cdet V1 = U 1 1 * cdet U * U 1 1 := by
      show U 1 1 * cdet U * U 1 1 - 0 * U 1 0 = U 1 1 * cdet U * U 1 1
      ring
    have hne : U 1 1 * cdet U ≠ 0 := mul_ne_zero hd h
    have s1 : ConnN (can sg U) (can sg V1) :=
      move_row0 sg U V1 rfl rfl (by
        rw [hV1]
        have e : cdet U * (U 1 1 * cdet U * U 1 1) = (U 1 1 * cdet U) ^ 2 := by ring
        rw [e]
        exact sq_pos_of_ne_zero _ hne)
    have s2 : ConnN (can sg V1) (can sg (diag (U 1 1 * cdet U) (U 1 1))) :=
      move_row1 sg V1 (diag (U 1 1 * cdet U) (U 1 1)) rfl rfl (by
        rw [hV1, cdet_diag]
        exact mul_self_pos.mpr (mul_ne_zero hne hd))
    exact (s1.trans s2).trans (diag_any sg _ _ hne hd)
  by_cases hd : U 1 1 = 0
  · have h01 : U 0 1 ≠ 0 := by
      intro h0
      apply h
      show U 0 0 * U 1 1 - U 0 1 * U 1 0 = 0
      rw [hd, h0]
      ring
    have h' : cdet (swp U) ≠ 0 := by rw [cdet_swp]; exact neg_ne_zero.mpr h
    exact (move_swp sg U h).trans (key (swp U) h' h01)
  · exact key U h hd

#print axioms can_connN

end MaxCaterpillar.Fiber.C63
