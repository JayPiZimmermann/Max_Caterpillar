import research.sN.tr_two_layers.Defs
import Mathlib.Topology.Order.Lattice

/-! # Lane S, step S1: basic facts

Continuity of `Fd`, `source`, `chainSource`, `shallowSum`; the chamber `chamber m` is open,
nonempty, and its points have positive, strictly increasing (hence pairwise distinct)
coordinates.
-/

open BigOperators

namespace MaxCaterpillar.TR

private lemma continuous_relu' : Continuous relu := continuous_const.max continuous_id

/-- The maximum of the coordinates is continuous. -/
lemma continuous_Maximum (m : ℕ) : Continuous (fun x : Fin (m + 1) → ℝ => Maximum (m + 1) x) := by
  unfold Maximum
  exact Continuous.finset_sup'_apply (f := fun i (x : Fin (m + 1) → ℝ) => x i) _
    (fun i _ => continuous_apply i)

theorem continuous_Fd (m : ℕ) : Continuous (Fd m) := by
  unfold Fd
  exact continuous_relu'.comp (continuous_Maximum m).neg

theorem continuous_source (m : ℕ) (J : Finset (Fin m)) : Continuous (source m J) := by
  unfold source
  refine continuous_finset_sum _ (fun S _ => continuous_const.mul (continuous_relu'.comp ?_))
  refine ((continuous_apply 0).neg.sub ?_).sub ?_
  · exact continuous_finset_sum _ (fun j _ => continuous_apply _)
  · exact continuous_finset_sum _ (fun j _ => continuous_relu'.comp (continuous_apply _))

/-- Each coordinate of the coframe is continuous in `y`. -/
lemma continuous_coframe_apply {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m))
    (i : Fin (m + 1)) : Continuous (fun y : Fin (m + 1) → ℝ => coframe π M y i) := by
  unfold coframe
  by_cases h : (laterMasked M i).Nonempty
  · simp only [dif_pos h]
    exact (continuous_apply _).sub (continuous_apply _)
  · simp only [dif_neg h]
    exact (continuous_apply _).sub continuous_const

/-- The coframe `y ↦ L_{π,M}^{-T} y` is continuous. -/
lemma continuous_coframe {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m)) :
    Continuous (coframe π M) :=
  continuous_pi (fun i => continuous_coframe_apply π M i)

theorem continuous_chainSource {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m)) :
    Continuous (chainSource π M) := by
  unfold chainSource
  exact (continuous_source m (Jset π M)).comp (continuous_coframe π M)

theorem continuous_shallowSum (m : ℕ) : Continuous (shallowSum m) := by
  unfold shallowSum
  refine continuous_const.mul (continuous_finset_sum _ (fun π _ => ?_))
  exact continuous_finset_sum _ (fun M _ => continuous_const.mul (continuous_chainSource π M))

theorem isOpen_chamber (m : ℕ) : IsOpen (chamber m) := by
  have h : chamber m = {ξ : Fin (m + 1) → ℝ | 0 < ξ 0} ∩
      ⋂ i : Fin m, {ξ : Fin (m + 1) → ℝ | ξ (Fin.castSucc i) < ξ (Fin.succ i)} := by
    ext ξ
    simp [chamber]
  rw [h]
  refine (isOpen_lt continuous_const (continuous_apply 0)).inter ?_
  exact isOpen_iInter_of_finite (fun i => isOpen_lt (continuous_apply _) (continuous_apply _))

theorem chamber_nonempty (m : ℕ) : (chamber m).Nonempty := by
  refine ⟨fun i => (i : ℝ) + 1, ?_, ?_⟩
  · simp
  · intro i
    simp only [Fin.coe_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    linarith

theorem chamber_strictMono {m : ℕ} {ξ : Fin (m + 1) → ℝ} (h : ξ ∈ chamber m) : StrictMono ξ :=
  Fin.strictMono_iff_lt_succ.2 h.2

theorem chamber_pos {m : ℕ} {ξ : Fin (m + 1) → ℝ} (h : ξ ∈ chamber m) (i : Fin (m + 1)) :
    0 < ξ i := by
  rcases (Fin.zero_le i).eq_or_lt with h0 | h0
  · rw [← h0]; exact h.1
  · exact h.1.trans (chamber_strictMono h h0)

theorem chamber_injective {m : ℕ} {ξ : Fin (m + 1) → ℝ} (h : ξ ∈ chamber m) :
    Function.Injective ξ :=
  (chamber_strictMono h).injective

end MaxCaterpillar.TR

#print axioms MaxCaterpillar.TR.continuous_Fd
#print axioms MaxCaterpillar.TR.continuous_source
#print axioms MaxCaterpillar.TR.continuous_chainSource
#print axioms MaxCaterpillar.TR.continuous_shallowSum
#print axioms MaxCaterpillar.TR.isOpen_chamber
#print axioms MaxCaterpillar.TR.chamber_nonempty
#print axioms MaxCaterpillar.TR.chamber_pos
#print axioms MaxCaterpillar.TR.chamber_strictMono
#print axioms MaxCaterpillar.TR.chamber_injective
