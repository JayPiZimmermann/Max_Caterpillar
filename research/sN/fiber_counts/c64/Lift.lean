import research.sN.fiber_counts.c64.Collapse2
import research.sN.fiber_counts.c64.TwoDCan
import Mathlib.GroupTheory.Perm.Fin

/-! # Lifting quadrant moves to configurations with one fixed leading neuron -/
set_option autoImplicit false
noncomputable section
namespace MaxCaterpillar.Fiber.C64
open BigOperators Frontier Function
open MaxCaterpillar.Fiber.Count65.Paired

/-- A fixed leading row followed by three collapsed rows. -/
def liftW (r0 : Feat) (L : Feat) (x y : Fin 3 → ℝ) : Fin 4 → Feat :=
  Fin.cons r0 (fun i => colRow L (x i) (y i))

def liftw (w0 : ℝ) (w : Fin 3 → ℝ) : Fin 4 → ℝ := Fin.cons w0 w

lemma KSum_lift (r0 L : Feat) (x y w : Fin 3 → ℝ) (w0 : ℝ) (φ : Feat) :
    KSum (liftW r0 L x y) (liftw w0 w) φ =
      w0 * relu (dot r0 φ) + Sum2 x y w (dot (posPart L) φ) (dot (negPart L) φ) := by
  unfold KSum Sum2 liftW liftw
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, dot_colRow]

lemma segW_lift (r0 L : Feat) (x x' y y' : Fin 3 → ℝ) (t : ℝ) :
    segW (liftW r0 L x y) (liftW r0 L x' y') t = liftW r0 L (seg1 x x' t) (seg1 y y' t) := by
  funext k j
  refine Fin.cases ?_ ?_ k
  · simp [segW, liftW]
  · intro i
    simp only [segW, liftW, Fin.cons_succ, colRow, seg1]
    ring

lemma segw_lift (w0 : ℝ) (w w' : Fin 3 → ℝ) (t : ℝ) :
    segw (liftw w0 w) (liftw w0 w') t = liftw w0 (seg1 w w' t) := by
  funext k
  refine Fin.cases ?_ ?_ k
  · simp [segw, liftw]
  · intro i
    simp only [segw, liftw, Fin.cons_succ, seg1]

/-- Quadrant moves lift to moves of the full configuration, the leading neuron fixed. -/
theorem conn_lift (U : Fin 2 → Fin 2 → ℝ) (r0 : Feat) (w0 : ℝ) (L : Feat)
    (hat : ∀ φ, InK φ → w0 * relu (dot r0 φ) + dot L φ = target U φ)
    {c c' : Cfg2 3} (h : Conn2 c c') :
    Conn U (liftW r0 L c.1 c.2.1, liftw w0 c.2.2) (liftW r0 L c'.1 c'.2.1, liftw w0 c'.2.2) := by
  induction h with
  | rel a b hab =>
    cases hab with
    | seg x x' y y' w w' hseg =>
      apply EqvGen.rel
      apply Step.seg
      intro t h0 h1 φ hφ
      rw [segW_lift, segw_lift, KSum_lift,
        hseg t h0 h1 _ _ (dot_nonneg _ _ (posPart_nonneg L) hφ.1)
          (dot_nonneg _ _ (negPart_nonneg L) hφ.1), dot_posPart_sub]
      exact hat φ hφ
    | perm x y w σ =>
      have hp := conn_perm U (liftW r0 L x y) (liftw w0 w)
        (Equiv.Perm.decomposeFin.symm (0, σ))
      have e1 : (fun k => liftW r0 L x y ((Equiv.Perm.decomposeFin.symm (0, σ)) k)) =
          liftW r0 L (fun k => x (σ k)) (fun k => y (σ k)) := by
        funext k
        refine Fin.cases ?_ ?_ k
        · rw [Equiv.Perm.decomposeFin_symm_apply_zero]
          rfl
        · intro i
          rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self]
          rfl
      have e2 : (fun k => liftw w0 w ((Equiv.Perm.decomposeFin.symm (0, σ)) k)) =
          liftw w0 (fun k => w (σ k)) := by
        funext k
        refine Fin.cases ?_ ?_ k
        · rw [Equiv.Perm.decomposeFin_symm_apply_zero]
          rfl
        · intro i
          rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self]
          rfl
      rw [e1, e2] at hp
      exact hp
    | scale x y w s hs =>
      have hs' : ∀ k : Fin 4, 0 < (Fin.cons 1 s : Fin 4 → ℝ) k := by
        intro k
        refine Fin.cases ?_ ?_ k
        · simp
        · intro i
          simpa using hs i
      have hp := conn_scale U (liftW r0 L x y) (liftw w0 w) (Fin.cons 1 s) hs'
      have e1 : (fun k j => (Fin.cons 1 s : Fin 4 → ℝ) k * liftW r0 L x y k j) =
          liftW r0 L (fun k => s k * x k) (fun k => s k * y k) := by
        funext k j
        refine Fin.cases ?_ ?_ k
        · simp [liftW]
        · intro i
          simp only [liftW, Fin.cons_succ, colRow]
          ring
      have e2 : (fun k => liftw w0 w k / (Fin.cons 1 s : Fin 4 → ℝ) k) =
          liftw w0 (fun k => w k / s k) := by
        funext k
        refine Fin.cases ?_ ?_ k
        · simp [liftw]
        · intro i
          simp only [liftw, Fin.cons_succ]
      rw [e1, e2] at hp
      exact hp
  | refl _ => exact Conn.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

#print axioms conn_lift
end MaxCaterpillar.Fiber.C64
