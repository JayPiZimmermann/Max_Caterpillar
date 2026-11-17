import research.sN.wip_counts.code73.Defs

/-! # Paths of `p7` networks and hidden permutations

* `qc_path` : a continuous curve of data `(U, r, g, h)` with invertible codes and the base
  identity on `[0,1]` joins its endpoints in the symmetry quotient.
* `qc_p23`, `qc_p45`, `qc_pSw` : the hidden permutations negating a code row or swapping
  the code pairs.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipCode73

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber BigOperators

section cont
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

lemma cont_v3 {f0 f1 f2 : X → Y} (h0 : Continuous f0) (h1 : Continuous f1)
    (h2 : Continuous f2) : Continuous (fun x => (![f0 x, f1 x, f2 x] : Fin 3 → Y)) :=
  continuous_pi fun i => by fin_cases i; exacts [h0, h1, h2]

lemma cont_v4 {f0 f1 f2 f3 : X → Y} (h0 : Continuous f0) (h1 : Continuous f1)
    (h2 : Continuous f2) (h3 : Continuous f3) :
    Continuous (fun x => (![f0 x, f1 x, f2 x, f3 x] : Fin 4 → Y)) :=
  continuous_pi fun i => by fin_cases i; exacts [h0, h1, h2, h3]

lemma cont_v7 {f0 f1 f2 f3 f4 f5 f6 : X → Y} (h0 : Continuous f0) (h1 : Continuous f1)
    (h2 : Continuous f2) (h3 : Continuous f3) (h4 : Continuous f4) (h5 : Continuous f5)
    (h6 : Continuous f6) :
    Continuous (fun x => (![f0 x, f1 x, f2 x, f3 x, f4 x, f5 x, f6 x] : Fin 7 → Y)) :=
  continuous_pi fun i => by fin_cases i; exacts [h0, h1, h2, h3, h4, h5, h6]

lemma cont_v2 {f0 f1 : X → Y} (h0 : Continuous f0) (h1 : Continuous f1) :
    Continuous (fun x => (![f0 x, f1 x] : Fin 2 → Y)) :=
  continuous_pi fun i => by fin_cases i; exacts [h0, h1]

end cont

lemma continuous_rows {X : Type*} [TopologicalSpace X] {U : X → Code} {r : X → Point 4}
    (hU : Continuous U) (hr : Continuous r) : Continuous (fun x => rows (U x) (r x)) := by
  have hu : ∀ i j, Continuous (fun x => U x i j) := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp hU)
  show Continuous (fun x => (![![1, -1, 0, 0], ![0, 0, 1, -1],
    ![0, U x 0 0, 0, U x 0 1], ![0, -U x 0 0, 0, -U x 0 1],
    ![0, U x 1 0, 0, U x 1 1], ![0, -U x 1 0, 0, -U x 1 1], r x] : Fin 7 → Point 4))
  exact cont_v7 continuous_const continuous_const
    (cont_v4 continuous_const (hu 0 0) continuous_const (hu 0 1))
    (cont_v4 continuous_const (hu 0 0).neg continuous_const (hu 0 1).neg)
    (cont_v4 continuous_const (hu 1 0) continuous_const (hu 1 1))
    (cont_v4 continuous_const (hu 1 0).neg continuous_const (hu 1 1).neg) hr

lemma continuous_p7 {X : Type*} [TopologicalSpace X] {U : X → Code} {α β : X → ℝ}
    {r : X → Point 4} {g h : X → Fin 7 → ℝ} (hU : Continuous U) (hα : Continuous α)
    (hβ : Continuous β) (hr : Continuous r) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x => p7 (U x) (α x) (β x) (r x) (g x) (h x)) := by
  apply (continuous_network_iff _).2
  refine ⟨continuous_rows hU hr, continuous_const, ?_, continuous_const, continuous_const,
    continuous_const⟩
  show Continuous (fun x => (![g x, h x, cmp (α x) (β x)] : Fin 3 → Fin 7 → ℝ))
  refine cont_v3 hg hh ?_
  show Continuous (fun x => (![1, -1, α x, -α x, β x, -β x, 0] : Fin 7 → ℝ))
  exact cont_v7 continuous_const continuous_const hα hα.neg hβ hβ.neg continuous_const

/-! ## The dual vector of an invertible code -/

noncomputable def kapA (U : Code) : ℝ := (U 1 1 + U 1 0) / cdet U

noncomputable def kapB (U : Code) : ℝ := -(U 0 1 + U 0 0) / cdet U

lemma dual_kap {U : Code} (h : cdet U ≠ 0) : Dual U (kapA U) (kapB U) := by
  unfold Dual kapA kapB
  constructor
  · field_simp
    unfold cdet
    ring
  · field_simp
    unfold cdet
    ring

lemma dual_unique {U : Code} {α β : ℝ} (hd : Dual U α β) (h : cdet U ≠ 0) :
    α = kapA U ∧ β = kapB U := by
  obtain ⟨d1, d2⟩ := hd
  unfold kapA kapB
  constructor
  · rw [eq_div_iff h]
    unfold cdet
    linear_combination U 1 1 * d1 - U 1 0 * d2
  · rw [eq_div_iff h]
    unfold cdet
    linear_combination -(U 0 1 * d1) + U 0 0 * d2

lemma P_congr {U U' : Code} {α α' β β' : ℝ} {r r' : Point 4} {g g' h h' : Fin 7 → ℝ}
    (hd : Dual U α β) (hb : BaseId U r g h) (hd' : Dual U' α' β') (hb' : BaseId U' r' g' h')
    (eU : U = U') (eα : α = α') (eβ : β = β') (er : r = r') (eg : g = g') (eh : h = h') :
    P U α β r g h hd hb = P U' α' β' r' g' h' hd' hb' := by
  subst eU eα eβ er eg eh
  rfl

/-! ## Paths -/

/-- **Path lemma.** A continuous curve of data with invertible codes and the base identity on
`[0,1]` joins its endpoints in the symmetry quotient. -/
theorem qc_path (U : ℝ → Code) (r : ℝ → Point 4) (g h : ℝ → Fin 7 → ℝ)
    (hU : Continuous U) (hr : Continuous r) (hg : Continuous g) (hh : Continuous h)
    (hdet : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → cdet (U t) ≠ 0)
    (hb : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → BaseId (U t) (r t) (g t) (h t))
    {α0 β0 α1 β1 : ℝ} (hd0 : Dual (U 0) α0 β0) (hd1 : Dual (U 1) α1 β1)
    (hb0 : BaseId (U 0) (r 0) (g 0) (h 0)) (hb1 : BaseId (U 1) (r 1) (g 1) (h 1)) :
    qc (P (U 0) α0 β0 (r 0) (g 0) (h 0) hd0 hb0) =
      qc (P (U 1) α1 β1 (r 1) (g 1) (h 1) hd1 hb1) := by
  have hUi : ∀ i j, Continuous (fun t => U t i j) := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp hU)
  have hdc : Continuous (fun t => cdet (U t)) := by
    unfold cdet
    exact ((hUi 0 0).mul (hUi 1 1)).sub ((hUi 0 1).mul (hUi 1 0))
  let γ : unitInterval → ExactFiber 4 7 3 := fun t =>
    P (U t) (kapA (U t)) (kapB (U t)) (r t) (g t) (h t) (dual_kap (hdet t t.2.1 t.2.2))
      (hb t t.2.1 t.2.2)
  have hγ : Continuous γ := by
    have hdet' : ∀ t : unitInterval, cdet (U t) ≠ 0 := fun t => hdet t t.2.1 t.2.2
    have hc : Continuous (fun t : unitInterval => (t : ℝ)) := continuous_subtype_val
    have hA : Continuous (fun t : unitInterval => kapA (U t)) := by
      unfold kapA
      exact (((hUi 1 1).add (hUi 1 0)).comp hc).div (hdc.comp hc) hdet'
    have hB : Continuous (fun t : unitInterval => kapB (U t)) := by
      unfold kapB
      exact (((hUi 0 1).add (hUi 0 0)).neg.comp hc).div (hdc.comp hc) hdet'
    exact (continuous_p7 (hU.comp hc) hA hB (hr.comp hc) (hg.comp hc) (hh.comp hc)).subtype_mk _
  have e0 : γ 0 = P (U 0) α0 β0 (r 0) (g 0) (h 0) hd0 hb0 := by
    obtain ⟨ea, eb⟩ := dual_unique hd0 (hdet 0 le_rfl zero_le_one)
    exact P_congr _ _ _ _ rfl ea.symm eb.symm rfl rfl rfl
  have e1 : γ 1 = P (U 1) α1 β1 (r 1) (g 1) (h 1) hd1 hb1 := by
    obtain ⟨ea, eb⟩ := dual_unique hd1 (hdet 1 zero_le_one le_rfl)
    exact P_congr _ _ _ _ rfl ea.symm eb.symm rfl rfl rfl
  have hJ : Joined (γ 0) (γ 1) :=
    ⟨{ toFun := γ, continuous_toFun := hγ, source' := rfl, target' := rfl }⟩
  rw [e0, e1] at hJ
  exact Padding.quotient_component_eq_of_joined hJ

end MaxCaterpillar.Fiber.WipCode73
