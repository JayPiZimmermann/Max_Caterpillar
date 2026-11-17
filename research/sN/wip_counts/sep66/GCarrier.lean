import research.sN.wip_counts.sep66.GRoots
import MaxCaterpillar.Fiber.Count65.FrameTransport.CarrierAssembly

/-! # Completing an invariant frame to all six first rows, any second width

Generalization of `FrameTransport.CarrierAssembly` (`completed_rows_of_inactive_frame`)
from `Network 4 6 5` to `Network 4 6 h₂`.  The carrier completion
`coordinate_carrier_completion` is already stated for every `h₂` in the library.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipSep66

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Count65
open MaxCaterpillar.Fiber.Count65.FrameTransport

variable {h₂ : ℕ}

theorem invariant_carrier_enumeration_bijectiveG (net : Network 4 6 h₂)
    (e : Fin 4 ≃ invRows net) (p n : Fin 6) (hpn : p ≠ n)
    (hother : ∀ j, (∑ k, net.W₁ j k) = 0 ↔ j ≠ p ∧ j ≠ n) :
    Function.Bijective (Fin.append (fun j => (e j).val) ![p, n] : Fin 6 → Fin 6) := by
  classical
  let f : Fin 6 → Fin 6 := Fin.append (fun j => (e j).val) ![p, n]
  have hezero (j : Fin 4) : (∑ k, net.W₁ (e j).val k) = 0 :=
    (Finset.mem_filter.mp (e j).property).2
  have hinj : Function.Injective f := by
    intro a b
    refine Fin.addCases (m := 4) (n := 2)
      (motive := fun a : Fin 6 => f a = f b → a = b) (fun a => ?_) (fun a => ?_) a
    · refine Fin.addCases (m := 4) (n := 2)
        (motive := fun b : Fin 6 => f (Fin.castAdd 2 a) = f b → Fin.castAdd 2 a = b)
        (fun b => ?_) (fun b => ?_) b
      · intro hab
        simp only [f, Fin.append_left] at hab
        exact congrArg (Fin.castAdd 2) (e.injective (Subtype.ext hab))
      · intro hab
        simp only [f, Fin.append_left, Fin.append_right] at hab
        fin_cases b
        · exact False.elim (((hother _).mp (hezero a)).1 hab)
        · exact False.elim (((hother _).mp (hezero a)).2 hab)
    · refine Fin.addCases (m := 4) (n := 2)
        (motive := fun b : Fin 6 => f (Fin.natAdd 4 a) = f b → Fin.natAdd 4 a = b)
        (fun b => ?_) (fun b => ?_) b
      · intro hab
        simp only [f, Fin.append_left, Fin.append_right] at hab
        fin_cases a
        · exact False.elim (((hother _).mp (hezero b)).1 hab.symm)
        · exact False.elim (((hother _).mp (hezero b)).2 hab.symm)
      · intro hab
        simp only [f, Fin.append_right] at hab
        fin_cases a <;> fin_cases b
        · rfl
        · exact False.elim (hpn hab)
        · exact False.elim (hpn hab.symm)
        · rfl
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

theorem assemble_completed_rowsG (net : Network 4 6 h₂)
    (A : Fin 4 → Point 4) (i : Fin 4) (e : Fin 4 ≃ invRows net)
    (ρ : Fin 4 → ℝ) (q : Equiv.Perm (Fin 4)) (hρ : ∀ j, 0 < ρ j)
    (hrows : ∀ j, net.W₁ (e j).val = ρ j • (fun k => A j (q k)))
    (p n : Fin 6) (cp cm : ℝ) (hpn : p ≠ n) (hcp : 0 < cp) (hcm : 0 < cm)
    (hp : net.W₁ p = cp • (fun k => unitVec i (q k)))
    (hn : net.W₁ n = cm • (fun k => (-unitVec i) (q k)))
    (hother : ∀ j, (∑ k, net.W₁ j k) = 0 ↔ j ≠ p ∧ j ≠ n) :
    ∃ P : Equiv.Perm (Fin 6), ∃ s : Fin 6 → ℝ,
      (∀ j, 0 < s j) ∧
      ∀ j, net.W₁ (P j) = s j • (fun k => completedRows A i j (q k)) := by
  classical
  let f : Fin 6 → Fin 6 := Fin.append (fun j => (e j).val) ![p, n]
  let P : Equiv.Perm (Fin 6) := Equiv.ofBijective f
    (invariant_carrier_enumeration_bijectiveG net e p n hpn hother)
  let s : Fin 6 → ℝ := Fin.append ρ ![cp, cm]
  refine ⟨P, s, ?_, ?_⟩
  · intro j
    refine Fin.addCases (m := 4) (n := 2) (motive := fun j : Fin 6 => 0 < s j)
      (fun j => ?_) (fun j => ?_) j
    · simpa only [s, Fin.append_left] using hρ j
    · simp only [s, Fin.append_right]
      fin_cases j
      · exact hcp
      · exact hcm
  · intro j
    refine Fin.addCases (m := 4) (n := 2)
      (motive := fun j : Fin 6 => net.W₁ (P j) = s j • (fun k => completedRows A i j (q k)))
      (fun j => ?_) (fun j => ?_) j
    · change net.W₁ (f (Fin.castAdd 2 j)) = _
      simpa only [f, s, completedRows, Fin.append_left] using hrows j
    · change net.W₁ (f (Fin.natAdd 4 j)) = _
      simp only [f, s, completedRows, Fin.append_right]
      fin_cases j
      · exact hp
      · exact hn

/-- The full six-row normal form from four invariant rows and one strictly inactive
canonical input (any second width). -/
theorem completed_rows_of_inactive_frameG (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (A : Fin 4 → Point 4) (e : Fin 4 ≃ invRows net)
    (ρ : Fin 4 → ℝ) (q : Equiv.Perm (Fin 4)) (hρ : ∀ j, 0 < ρ j)
    (hrows : ∀ j, net.W₁ (e j).val = ρ j • (fun k => A j (q k)))
    (i : Fin 4) (z : Point 4) (hz : z i = Maximum 4 z)
    (hinactive : ∀ j, lin (A j) z < 0) :
    ∃ P : Equiv.Perm (Fin 6), ∃ s : Fin 6 → ℝ,
      (∀ j, 0 < s j) ∧
      ∀ j, net.W₁ (P j) = s j • (fun k => completedRows A i j (q k)) := by
  classical
  have hcard : (Finset.univ.filter fun j => (∑ k, net.W₁ j k) = 0).card = 4 := by
    have he := Fintype.card_congr e
    simpa only [Fintype.card_fin, Fintype.card_coe, invRows] using he.symm
  let x : Point 4 := fun k => z (q k)
  have hx : x (q.symm i) = Maximum 4 x := by
    change z (q (q.symm i)) = Maximum 4 (fun k => z (q k))
    rw [q.apply_symm_apply, maximum_permute q z, hz]
  have hactual : ∀ j, (∑ k, net.W₁ j k) = 0 → lin (net.W₁ j) x < 0 := by
    intro j hj
    have hjm : j ∈ invRows net := by
      simpa only [invRows, Finset.mem_filter, Finset.mem_univ, true_and] using hj
    let k : Fin 4 := e.symm ⟨j, hjm⟩
    have hek : (e k).val = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hjm⟩)
    rw [← hek, hrows k, lin_smul_left]
    have hlin : lin (fun l => A k (q l)) x = lin (A k) z := by
      exact Fintype.sum_equiv q _ _ (fun l => rfl)
    rw [hlin]
    exact mul_neg_of_pos_of_neg (hρ k) (hinactive k)
  obtain ⟨p, n, cp, cm, hpn, hcp, hcm, hp, hn, hother⟩ :=
    coordinate_carrier_completion net hnet hcard (q.symm i) x hx hactual
  have hunit : unitVec (q.symm i) = (fun k => unitVec i (q k)) := by
    funext k
    simp only [unitVec, q.eq_symm_apply]
  apply assemble_completed_rowsG net A i e ρ q hρ hrows p n cp cm hpn hcp hcm _ _ hother
  · simpa only [hunit] using hp
  · simpa only [hunit, Pi.neg_apply] using hn

#print axioms completed_rows_of_inactive_frameG
end MaxCaterpillar.Fiber.WipSep66
