import research.sN.fiber_counts.c64.UnitAtom

/-! # The two signed endpoints are connected; unit atoms at any index -/
set_option autoImplicit false
noncomputable section
namespace MaxCaterpillar.Fiber.C64
open BigOperators Frontier Function
open MaxCaterpillar.Fiber.Count65.Paired

theorem unit_pos_at (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) (W : Fin 4 → Feat)
    (w : Fin 4 → ℝ) (hex : ExactK U W w) (k : Fin 4) (α : ℝ) (hα : 0 < α)
    (h0 : W k = α • comparisonRow U) (hw : w k * α = 1) :
    Conn U (W, w) (Epos U) := by
  have hp := conn_perm U W w (Equiv.swap 0 k)
  have hex' := hp.exact_iff'.mp hex
  have hk : (Equiv.swap 0 k) 0 = k := Equiv.swap_apply_left 0 k
  refine hp.trans (unit_atom_pos U hU _ _ hex' α hα ?_ ?_)
  · show W ((Equiv.swap 0 k) 0) = _
    rw [hk, h0]
  · show w ((Equiv.swap 0 k) 0) * α = 1
    rw [hk, hw]

theorem unit_neg_at (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) (W : Fin 4 → Feat)
    (w : Fin 4 → ℝ) (hex : ExactK U W w) (k : Fin 4) (α : ℝ) (hα : α < 0)
    (h0 : W k = α • comparisonRow U) (hw : w k * (-α) = 1) :
    Conn U (W, w) (Eneg U) := by
  have hp := conn_perm U W w (Equiv.swap 0 k)
  have hex' := hp.exact_iff'.mp hex
  have hk : (Equiv.swap 0 k) 0 = k := Equiv.swap_apply_left 0 k
  refine hp.trans (unit_atom_neg U hU _ _ hex' α hα ?_ ?_)
  · show W ((Equiv.swap 0 k) 0) = _
    rw [hk, h0]
  · show w ((Equiv.swap 0 k) 0) * (-α) = 1
    rw [hk, hw]

lemma flip_real (t x b a : ℝ) (hx : x = a - b) :
    (1 + t*(0-1)) * relu (x + t*(x - x)) + (0 + t*(1-0)) * relu (-x + t*(-x - -x)) +
      (1 + t*(1-1)) * relu (b + t*(a - b)) + (-1 + t*(-1 - -1)) * relu (-b + t*(-a - -b))
      = relu x + b := by
  have e1 : x + t*(x-x) = x := by ring
  have e2 : -x + t*(-x - -x) = -x := by ring
  have e3 : -b + t*(-a - -b) = -(b + t*(a-b)) := by ring
  rw [e1, e2, e3]
  have h1 := relu_sub_relu_neg x
  have h2 := relu_sub_relu_neg (b + t*(a-b))
  linear_combination (-t)*h1 + h2 + (-t)*hx

/-- The intermediate configurations of the flip. -/
def flipP (U : Fin 2 → Fin 2 → ℝ) : Cfg 4 :=
  (![comparisonRow U, -comparisonRow U, baselineRow U, -baselineRow U], ![1, 0, 1, -1])

def flipQ (U : Fin 2 → Fin 2 → ℝ) : Cfg 4 :=
  (![comparisonRow U, -comparisonRow U, leftEndpointRow U, -leftEndpointRow U], ![0, 1, 1, -1])

lemma flip_seg (U : Fin 2 → Fin 2 → ℝ) : Conn U (flipP U) (flipQ U) := by
  apply conn_seg
  intro t _ _ φ _
  rw [Fin.sum_univ_four, target_eq_pos]
  have hx : dot (comparisonRow U) φ = dot (leftEndpointRow U) φ - dot (baselineRow U) φ := by
    rw [comparisonRow_eq_sub, dot_sub]
  have h := flip_real t (dot (comparisonRow U) φ) (dot (baselineRow U) φ)
    (dot (leftEndpointRow U) φ) hx
  rw [← dot_neg, ← dot_neg, ← dot_neg] at h
  exact h

lemma flipP_exact (U : Fin 2 → Fin 2 → ℝ) : ExactK U (flipP U).1 (flipP U).2 := by
  intro φ _
  unfold KSum
  rw [Fin.sum_univ_four, target_eq_pos]
  show 1 * relu (dot (comparisonRow U) φ) + 0 * relu (dot (-comparisonRow U) φ) +
    1 * relu (dot (baselineRow U) φ) + -1 * relu (dot (-baselineRow U) φ) = _
  rw [dot_neg (baselineRow U)]
  have h2 := relu_sub_relu_neg (dot (baselineRow U) φ)
  linear_combination h2

theorem conn_Eneg_Epos (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) :
    Conn U (Eneg U) (Epos U) := by
  have hP := flipP_exact U
  have hQ := (flip_seg U).exact_iff'.mp hP
  have c1 : Conn U (flipP U) (Epos U) :=
    unit_pos_at U hU _ _ hP 0 1 one_pos (one_smul ℝ _).symm (by show (1:ℝ) * 1 = 1; ring)
  have c2 : Conn U (flipQ U) (Eneg U) :=
    unit_neg_at U hU _ _ hQ 1 (-1) (by norm_num) (neg_one_smul ℝ _).symm
      (by show (1:ℝ) * (- -1) = 1; ring)
  exact c2.symm.trans ((flip_seg U).symm.trans c1)

/-- Any exact configuration with a unit comparison neuron joins the endpoint `Epos`. -/
theorem unit_atom_any (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) (W : Fin 4 → Feat)
    (w : Fin 4 → ℝ) (hex : ExactK U W w) (k : Fin 4) (α : ℝ) (hα : α ≠ 0)
    (h0 : W k = α • comparisonRow U) (hw : w k * |α| = 1) :
    Conn U (W, w) (Epos U) := by
  rcases lt_or_gt_of_ne hα with h | h
  · rw [abs_of_neg h] at hw
    exact (unit_neg_at U hU W w hex k α h h0 hw).trans (conn_Eneg_Epos U hU)
  · rw [abs_of_pos h] at hw
    exact unit_pos_at U hU W w hex k α h h0 hw

#print axioms unit_atom_any
end MaxCaterpillar.Fiber.C64
