import research.sN.wip_counts.sep66.GCarrier
import research.sN.wip_counts.sep66.GForms
import MaxCaterpillar.Fiber.Count65.FrameTransport.ForkNetworkExclusion
import MaxCaterpillar.Fiber.Count65.FrameTransport.ActualClassification

/-! # The two-root stratum for an arbitrary second width

Generalization of `FrameTransport.ForkNetworkExclusion` and
`network_two_root_count_impossible`: for `Network 4 6 h₂` the two-root stratum yields
the full normalized inward-fork first matrix `ForkForm`.  At second width five the library
excludes it by the gate count `ForkExclusion.not_exact_network`; for general `h₂` this
exclusion is not available and the form is kept.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipSep66

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Count65
open MaxCaterpillar.Fiber.Count65.FrameTransport MaxCaterpillar.Fiber.Count65.TwoRoots

variable {h₂ : ℕ}

/-- Four actual invariant fork rows force the signed coordinate carriers and the full
fork first matrix (any second width). -/
theorem forkForm_of_fork_frame (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (e : Fin 4 ≃ invRows net) (α β κ : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = 1)
    (hbound : max α β ≤ κ) (hκne : κ ≠ 1)
    (ρ : Fin 4 → ℝ) (q : Equiv.Perm (Fin 4)) (hρ : ∀ j, 0 < ρ j)
    (hrows : ∀ j, net.W₁ (e j).val = ρ j • (fun i => forkRows α β κ j (q i))) :
    ForkForm net := by
  have hακ : α ≤ κ := le_trans (le_max_left _ _) hbound
  have hκ : 0 < κ := lt_of_lt_of_le hα hακ
  obtain ⟨P, scale, hscale, hcomplete⟩ := completed_rows_of_inactive_frameG net hnet
    (forkRows α β κ) e ρ q hρ hrows 1 (forkInactivePoint κ)
    (fork_inactive_winner κ hκ) (fork_all_strictly_inactive α β κ hsum hκ)
  let Q : Equiv.Perm (Fin 4) := (Equiv.swap 1 2).trans q.symm
  have hphysical : ∀ j i, net.W₁ (P j) (Q i) =
      scale j * PhysicalExtraction.carrierRows (ForkExclusion.invariantRows α β κ) j i := by
    intro j i
    have he := congrFun (hcomplete j) (Q i)
    change net.W₁ (P j) (Q i) = scale j *
      completedRows (forkRows α β κ) 1 j (q (Q i)) at he
    simpa only [Q, Equiv.trans_apply, q.apply_symm_apply, completed_fork_anchor_swap] using he
  refine ⟨α, β, κ, hα, hβ, hsum, hbound, hκne, fun j => scale (P.symm j),
    fun j => hscale (P.symm j), P.symm, Q.symm, ?_⟩
  intro j i
  have h := hphysical (P.symm j) (Q.symm i)
  simpa only [P.apply_symm_apply, Q.apply_symm_apply] using h

private lemma twoRootRows_twoG (k : Fin 5) (s t : Point 4) : twoRootRows k s t 2 = s := by
  unfold twoRootRows
  split_ifs <;> rfl

private lemma twoRootRows_threeG (k : Fin 5) (s t : Point 4) : twoRootRows k s t 3 = t := by
  unfold twoRootRows
  split_ifs <;> rfl

/-- Every canonical two-root frame of an actual network of any second width is the
normalized inward fork, with its full first matrix. -/
theorem forkForm_of_two_root_frame (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (e : Fin 4 ≃ invRows net) (k : Fin 5) (s t : Point 4)
    (hs : Nonroot s) (ht : Nonroot t)
    (ρ : Fin 4 → ℝ) (q : Equiv.Perm (Fin 4)) (hρ : ∀ j, 0 < ρ j)
    (hrows : ∀ j, net.W₁ (e j).val = ρ j • (fun i => twoRootRows k s t j (q i))) :
    ForkForm net := by
  let A : Fin 4 → Point 4 := enumRows net e
  let B : Fin 4 → Point 4 := twoRootRows k s t
  have hfactor : ∀ j, A j = ρ j • (fun i => B j (q i)) := hrows
  have hrep : Represents B := represents_of_normalized_frame A B
    (enum_represents net hnet e) (fun j => j) ρ q hρ hfactor
  have hcover : ∀ i, ∃ j, B j i = 0 := cover_of_normalized_frame A B
    (fun j => j) ρ q (fun j => ne_of_gt (hρ j)) hfactor (enum_rows_cover net hnet e)
  have hsum (j : Fin 4) : ∑ i, B j i = 0 :=
    (sum_zero_of_normalized_row (A j) (B j) (ρ j) q (ne_of_gt (hρ j)) (hfactor j)).mp
      (enum_rows_zero_sum net e j)
  have hssum : ∑ i, s i = 0 := by simpa only [B, twoRootRows_twoG] using hsum 2
  have htsum : ∑ i, t i = 0 := by simpa only [B, twoRootRows_threeG] using hsum 3
  obtain ⟨α, β, κ, p, scale, hα, hβ, hab, hscale, hcanonical, hbound, _hκ, hκne, _hrep⟩ :=
    canonical_two_root_normalizes k s t hssum htsum hs ht hcover hrep
  let e' : Fin 4 ≃ invRows net := p.trans e
  let ρ' : Fin 4 → ℝ := fun j => ρ (p j) * scale j
  have hρ' : ∀ j, 0 < ρ' j := fun j => mul_pos (hρ (p j)) (hscale j)
  have hrows' : ∀ j, net.W₁ (e' j).val = ρ' j • (fun i => forkRows α β κ j (q i)) := by
    intro j
    funext i
    have he := congrFun (hrows (p j)) i
    change net.W₁ (e (p j)).val i = ρ (p j) * twoRootRows k s t (p j) (q i) at he
    rw [congrFun (hcanonical j) (q i)] at he
    change net.W₁ (e (p j)).val i = (ρ (p j) * scale j) * forkRows α β κ j (q i)
    change net.W₁ (e (p j)).val i = ρ (p j) * (scale j * forkRows α β κ j (q i)) at he
    rw [he]
    ring
  exact forkForm_of_fork_frame net hnet e' α β κ hα hβ hab hbound hκne ρ' q hρ' hrows'

/-- The actual two-root stratum, any second width: it is the inward fork. -/
theorem network_two_root_forkG (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x) (e : Fin 4 ≃ invRows net)
    (hc : (rootIndices (enumRows net e)).card = 2) : ForkForm net := by
  let nf := normalizedFrameG net hnet e
  obtain ⟨k, q, s, t, _hsum, _htsum, hs, ht, p, c, hcpos, hrows⟩ :=
    two_root_frame_transport nf (enum_rows_not_pos_proportional net hnet e) hc
  obtain ⟨e', hW⟩ := reorder_invariant_frameG net e (twoRootRows k s t) p c q.symm hrows
  exact forkForm_of_two_root_frame net hnet e' k s t hs ht
    (fun j => c (p.symm j)) q.symm (fun j => hcpos (p.symm j)) hW

#print axioms network_two_root_forkG
end MaxCaterpillar.Fiber.WipSep66
