import research.sN.wip_counts.sep66.GCarrier
import research.sN.wip_counts.sep66.GForms
import MaxCaterpillar.Fiber.Count65.FrameTransport.ThreeNetworkClassification
import MaxCaterpillar.Fiber.Count65.FrameTransport.ActualClassification

/-! # The three-root stratum for an arbitrary second width

Generalization of `FrameTransport.PathMatrixForm`, `StarNetworkExclusion` (its
first-matrix part) and `ThreeNetworkClassification` from `Network 4 6 5` to
`Network 4 6 h₂`.  At second width five the outward-star branch is excluded by the gate
count (`StarNonroot.network_excluded`); for general `h₂` it is kept as `SNForm`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipSep66

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Count65
open MaxCaterpillar.Fiber.Count65.FrameTransport MaxCaterpillar.Fiber.Count65.TwoRoots
open MaxCaterpillar.Fiber.Count65.ThreeRoots

variable {h₂ : ℕ}

/-! ## Paths: mixed or star -/

theorem path_mixed_matrix_formG (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (e : Fin 4 ≃ invRows net) (ρ : Fin 4 → ℝ)
    (q : Equiv.Perm (Fin 4)) (hρ : ∀ j, 0 < ρ j)
    (a b : ℝ) (ha : 0 < a) (hb : b < 0)
    (hrows : ∀ j, net.W₁ (e j).val =
      ρ j • (fun i => ThreeRoots.pathRows true true false a b 0 j (q i))) :
    MixedForm net := by
  obtain ⟨z, hz, hneg⟩ := canonical_path_strict_inactive a b ha
  obtain ⟨P, s, hs, hW⟩ := completed_rows_of_inactive_frameG net hnet
    (ThreeRoots.pathRows true true false a b 0) e ρ q hρ hrows 2 z hz hneg
  refine ⟨a/(-b), div_pos ha (neg_pos.mpr hb),
    (fun j => s (P.symm j) * fourthScale (-b) (P.symm j)),
    (fun j => mul_pos (hs _) (fourthScale_pos _ (neg_pos.mpr hb) _)), P.symm, q, ?_⟩
  intro j i
  calc
    net.W₁ j i = s (P.symm j) *
        completedRows (ThreeRoots.pathRows true true false a b 0) 2 (P.symm j) (q i) := by
      have hh := congrFun (hW (P.symm j)) i
      simpa only [P.apply_symm_apply, Pi.smul_apply, smul_eq_mul] using hh
    _ = (s (P.symm j) * fourthScale (-b) (P.symm j)) *
        Mixed65.firstRows (a/(-b)) (P.symm j) (q i) := by
      rw [completed_path_mixed_identity a b hb]
      ring

theorem path_star_matrix_formG (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (e : Fin 4 ≃ invRows net) (ρ : Fin 4 → ℝ)
    (q : Equiv.Perm (Fin 4)) (hρ : ∀ j, 0 < ρ j)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hrows : ∀ j, net.W₁ (e j).val =
      ρ j • (fun i => ThreeRoots.pathRows true true false a b 0 j (q i))) :
    StarForm net := by
  obtain ⟨z, hz, hneg⟩ := canonical_path_strict_inactive a b ha
  obtain ⟨P, s, hs, hW⟩ := completed_rows_of_inactive_frameG net hnet
    (ThreeRoots.pathRows true true false a b 0) e ρ q hρ hrows 2 z hz hneg
  refine ⟨b/a, div_pos hb ha, (div_le_one ha).mpr hba,
    (fun j => s (P.symm j) * fourthScale a (P.symm j)),
    (fun j => mul_pos (hs _) (fourthScale_pos _ ha _)), P.symm, q, ?_⟩
  intro j i
  calc
    net.W₁ j i = s (P.symm j) *
        completedRows (ThreeRoots.pathRows true true false a b 0) 2 (P.symm j) (q i) := by
      have hh := congrFun (hW (P.symm j)) i
      simpa only [P.apply_symm_apply, Pi.smul_apply, smul_eq_mul] using hh
    _ = (s (P.symm j) * fourthScale a (P.symm j)) *
        Star65.firstRows (b/a) (P.symm j) (q i) := by
      rw [completed_path_star_identity a b ha]
      ring

theorem path_matrix_form_of_nonroot_frameG (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (e : Fin 4 ≃ invRows net) (ρ : Fin 4 → ℝ)
    (q : Equiv.Perm (Fin 4)) (hρ : ∀ j, 0 < ρ j)
    (a b : ℝ)
    (hrows : ∀ j, net.W₁ (e j).val =
      ρ j • (fun i => ThreeRoots.pathRows true true false a b 0 j (q i)))
    (ht : Nonroot (pathFourth a b 0)) :
    MixedForm net ∨ StarForm net := by
  have hrep : Represents (ThreeRoots.pathRows true true false a b 0) :=
    represents_of_normalized_frame (enumRows net e) _
      (enum_represents net hnet e) (fun j => j) ρ q hρ hrows
  obtain ⟨ha, hbne, hba⟩ := path_ppm_nonroot_coefficient_bounds a b hrep ht
  rcases lt_or_gt_of_ne hbne with hb | hb
  · exact Or.inl (path_mixed_matrix_formG net hnet e ρ q hρ a b ha hb hrows)
  · exact Or.inr (path_star_matrix_formG net hnet e ρ q hρ a b ha hb hba.le hrows)

private def reversePathInputsG : Equiv.Perm (Fin 4) where
  toFun := ![3,2,1,0]
  invFun := ![3,2,1,0]
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def swapPathEndsG : Equiv.Perm (Fin 4) where
  toFun := ![2,1,0,3]
  invFun := ![2,1,0,3]
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private theorem reverse_path_rowsG (b c : ℝ) (j i : Fin 4) :
    ThreeRoots.pathRows true false false 0 b c (swapPathEndsG j) (reversePathInputsG i) =
      ThreeRoots.pathRows true true false (-c) (-b) 0 j i := by
  fin_cases j <;> fin_cases i <;>
    norm_num [ThreeRoots.pathRows,pathFourth,swapPathEndsG,reversePathInputsG,Fin.ext_iff] <;>
    ring
  all_goals rfl

private theorem reverse_path_fourthG (b c : ℝ) :
    (fun i => pathFourth 0 b c (reversePathInputsG i)) = pathFourth (-c) (-b) 0 := by
  funext i
  fin_cases i <;> norm_num [pathFourth,reversePathInputsG,Fin.ext_iff] <;> ring

private theorem ppm_matrix_formG (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (e : Fin 4 ≃ invRows net) (ρ : Fin 4 → ℝ)
    (q : Equiv.Perm (Fin 4)) (hρ : ∀ j, 0 < ρ j)
    (a b c : ℝ)
    (hrows : ∀ j, net.W₁ (e j).val =
      ρ j • (fun i => ThreeRoots.pathRows true true false a b c j (q i)))
    (ht : Nonroot (pathFourth a b c)) :
    MixedForm net ∨ StarForm net := by
  have hrep : Represents (ThreeRoots.pathRows true true false a b c) :=
    represents_of_normalized_frame (enumRows net e) _
      (enum_represents net hnet e) id ρ q hρ hrows
  have hc := path_ppm_last_zero a b c hrep
  subst c
  exact path_matrix_form_of_nonroot_frameG net hnet e ρ q hρ a b hrows ht

private theorem pmm_matrix_formG (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (e : Fin 4 ≃ invRows net) (ρ : Fin 4 → ℝ)
    (q : Equiv.Perm (Fin 4)) (hρ : ∀ j, 0 < ρ j)
    (a b c : ℝ)
    (hrows : ∀ j, net.W₁ (e j).val =
      ρ j • (fun i => ThreeRoots.pathRows true false false a b c j (q i)))
    (ht : Nonroot (pathFourth a b c)) :
    MixedForm net ∨ StarForm net := by
  have hrep : Represents (ThreeRoots.pathRows true false false a b c) :=
    represents_of_normalized_frame (enumRows net e) _
      (enum_represents net hnet e) id ρ q hρ hrows
  have ha := path_pmm_first_zero a b c hrep
  subst a
  let e' : Fin 4 ≃ invRows net := swapPathEndsG.trans e
  let ρ' : Fin 4 → ℝ := fun j => ρ (swapPathEndsG j)
  let q' : Equiv.Perm (Fin 4) := q.trans reversePathInputsG.symm
  have hrows' : ∀ j, net.W₁ (e' j).val =
      ρ' j • (fun i => ThreeRoots.pathRows true true false (-c) (-b) 0 j (q' i)) := by
    intro j
    change net.W₁ (e (swapPathEndsG j)).val = ρ (swapPathEndsG j) •
      (fun i => ThreeRoots.pathRows true true false (-c) (-b) 0 j
        (reversePathInputsG.symm (q i)))
    rw [hrows (swapPathEndsG j)]
    funext i
    change ρ (swapPathEndsG j) *
        ThreeRoots.pathRows true false false 0 b c (swapPathEndsG j) (q i) =
      ρ (swapPathEndsG j) * ThreeRoots.pathRows true true false (-c) (-b) 0 j
        (reversePathInputsG.symm (q i))
    have he := reverse_path_rowsG b c j (reversePathInputsG.symm (q i))
    rw [reversePathInputsG.apply_symm_apply] at he
    exact congrArg (fun r : ℝ => ρ (swapPathEndsG j) * r) he
  have ht' : Nonroot (pathFourth (-c) (-b) 0) := by
    rw [← reverse_path_fourthG b c]
    exact nonroot_permute _ reversePathInputsG ht
  exact path_matrix_form_of_nonroot_frameG net hnet e' ρ' q'
    (fun j => hρ (swapPathEndsG j)) (-c) (-b) hrows' ht'

/-! ## The outward star: the star-nonroot form -/

private def starInputPermutationG : Equiv.Perm (Fin 4) where
  toFun := ![1,2,0,3]
  invFun := ![2,0,1,3]
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private theorem completed_star_rowsG (t : Point 4) :
    completedRows (starRows false false false t) 0 =
      ![![-1,1,0,0],![-1,0,1,0],![-1,0,0,1],t,
        ![1,0,0,0],![-1,0,0,0]] := by
  let V : Fin 6 → Point 4 :=
    ![![-1,1,0,0],![-1,0,1,0],![-1,0,0,1],t,
      ![1,0,0,0],![-1,0,0,0]]
  change completedRows (starRows false false false t) 0 = V
  funext j
  refine Fin.addCases (m := 4) (n := 2)
    (motive := fun k => completedRows (starRows false false false t) 0 k = V k)
    (fun j => ?_) (fun j => ?_) j
  · simp only [completedRows,Fin.append_left]
    fin_cases j <;> funext i <;> fin_cases i <;>
      norm_num [V,starRows,orientation,Fin.ext_iff] <;> rfl
  · simp only [completedRows,Fin.append_right]
    fin_cases j <;> funext i <;> fin_cases i <;>
      norm_num [V,unitVec,Fin.ext_iff] <;> rfl

private theorem star_nonroot_rowsG (a b c : ℝ) :
    StarNonroot.firstRows a b c =
      ![![1,0,-1,0],![0,1,-1,0],![0,0,-1,1],![a,b,-a-b-c,c],
        ![0,0,1,0],![0,0,-1,0]] := by
  funext j
  fin_cases j
  · change ![(1 : ℝ),0,-1-0-0,0] = ![1,0,-1,0]
    norm_num
  · change ![(0 : ℝ),1,-0-1-0,0] = ![0,1,-1,0]
    norm_num
  · change ![(0 : ℝ),0,-0-0-1,1] = ![0,0,-1,1]
    norm_num
  · change ![a,b,-a-b-c,c] = ![a,b,-a-b-c,c]
    rfl
  · rfl
  · rfl

private theorem completed_star_rows_permuteG (t : Point 4)
    (h0 : t 0 = 0) (hsum : ∑ i, t i = 0) (j : Fin 6) (i : Fin 4) :
    completedRows (starRows false false false t) 0 j (starInputPermutationG i) =
      StarNonroot.firstRows (t 1) (t 2) (t 3) j i := by
  have hs : t 0+t 1+t 2+t 3=0 := by
    simpa [Fin.sum_univ_succ,add_assoc,
      show (Fin.succ (2 : Fin 3) : Fin 4)=3 from rfl] using hsum
  rw [completed_star_rowsG,star_nonroot_rowsG]
  fin_cases j <;> fin_cases i <;>
    norm_num [starInputPermutationG,Fin.ext_iff,h0]
  all_goals first | linarith only [hs,h0] | rfl

/-- The outward-star branch of an actual network of any second width has the full
star-nonroot first matrix. -/
theorem snForm_from_invariant_rows (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (e : Fin 4 ≃ invRows net) (ρ : Fin 4 → ℝ)
    (q : Equiv.Perm (Fin 4)) (hρ : ∀ j, 0 < ρ j)
    (t : Point 4) (hsum : ∑ i, t i = 0) (ht : Nonroot t)
    (hrows : ∀ j, net.W₁ (e j).val =
      ρ j • (fun i => starRows false false false t j (q i))) :
    SNForm net := by
  have hcover : ∀ i, ∃ j, starRows false false false t j i = 0 :=
    cover_of_normalized_frame (enumRows net e) (starRows false false false t)
      id ρ q (fun j => ne_of_gt (hρ j)) hrows (enum_rows_cover net hnet e)
  have h0 := star_cover_omits_center false false false t hcover
  obtain ⟨z, hz, hinactive⟩ := outward_star_strictly_inactive t hsum h0 ht
  obtain ⟨P, s, hs, hW⟩ := completed_rows_of_inactive_frameG net hnet
    (starRows false false false t) e ρ q hρ hrows 0 z hz hinactive
  obtain ⟨h1, h2, h3⟩ := star_nonroot_leaf_nonzero t hsum ht h0
  have hs4 : t 0 + t 1 + t 2 + t 3 = 0 := by
    simpa [Fin.sum_univ_succ, add_assoc,
      show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl] using hsum
  refine ⟨t 1, t 2, t 3, h1, h2, h3, by linarith, fun j => s (P.symm j),
    fun j => hs (P.symm j), P.symm, q.trans starInputPermutationG.symm, ?_⟩
  intro j i
  have hh := congrFun (hW (P.symm j)) i
  simp only [P.apply_symm_apply, Pi.smul_apply, smul_eq_mul] at hh
  have he := completed_star_rows_permuteG t h0 hsum (P.symm j)
    (starInputPermutationG.symm (q i))
  rw [starInputPermutationG.apply_symm_apply] at he
  change net.W₁ j i = s (P.symm j) *
    StarNonroot.firstRows (t 1) (t 2) (t 3) (P.symm j)
      (starInputPermutationG.symm (q i))
  rw [← he]
  exact hh

private theorem threeRootRows_sixG (t : Point 4) :
    threeRootRows 6 t = pathWithFourth true false false t := by rfl

private theorem threeRootRows_eightG (t : Point 4) :
    threeRootRows 8 t = pathWithFourth true true false t := by rfl

private theorem threeRootRows_thirteenG (t : Point 4) :
    threeRootRows 13 t = starRows false false false t := by rfl

/-- Every normalized three-root invariant frame of an actual network of any second width
yields the mixed, the star, or the star-nonroot full first matrix. -/
theorem three_root_matrix_form_of_frameG (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (e : Fin 4 ≃ invRows net) (ρ : Fin 4 → ℝ)
    (q : Equiv.Perm (Fin 4)) (hρ : ∀ j, 0 < ρ j)
    (k : Fin 21) (t : Point 4) (hsum : ∑ i, t i = 0) (ht : Nonroot t)
    (hrows : ∀ j, net.W₁ (e j).val =
      ρ j • (fun i => threeRootRows k t j (q i))) :
    MixedForm net ∨ StarForm net ∨ SNForm net := by
  have hrep : Represents (threeRootRows k t) :=
    represents_of_normalized_frame (enumRows net e) _
      (enum_represents net hnet e) id ρ q hρ hrows
  have hcover : ∀ i, ∃ j, threeRootRows k t j i = 0 :=
    cover_of_normalized_frame (enumRows net e) _ id ρ q
      (fun j => ne_of_gt (hρ j)) hrows (enum_rows_cover net hnet e)
  have htpath : Nonroot (pathFourth (t 0) (t 0+t 1) (-t 3)) := by
    rw [← zero_sum_eq_pathFourth t hsum]
    exact ht
  rcases canonical_three_root_branch k t hsum ht hcover hrep with hk | hk | hk
  · subst k
    have hrows' : ∀ j, net.W₁ (e j).val = ρ j •
        (fun i => ThreeRoots.pathRows true false false (t 0) (t 0+t 1) (-t 3) j (q i)) := by
      simpa only [threeRootRows_sixG,pathWithFourth_eq true false false t hsum] using hrows
    rcases pmm_matrix_formG net hnet e ρ q hρ _ _ _ hrows' htpath with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · subst k
    have hrows' : ∀ j, net.W₁ (e j).val = ρ j •
        (fun i => ThreeRoots.pathRows true true false (t 0) (t 0+t 1) (-t 3) j (q i)) := by
      simpa only [threeRootRows_eightG,pathWithFourth_eq true true false t hsum] using hrows
    rcases ppm_matrix_formG net hnet e ρ q hρ _ _ _ hrows' htpath with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · subst k
    exact Or.inr (Or.inr (snForm_from_invariant_rows net hnet e ρ q hρ t hsum ht
      (by simpa only [threeRootRows_thirteenG] using hrows)))

/-- The actual three-root stratum, any second width. -/
theorem network_three_root_count_formsG (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x) (e : Fin 4 ≃ invRows net)
    (hc : (rootIndices (enumRows net e)).card = 3) :
    MixedForm net ∨ StarForm net ∨ SNForm net := by
  let nf := normalizedFrameG net hnet e
  obtain ⟨k, q, t, hsum, ht, p, c, hcpos, hrows⟩ :=
    three_root_frame_transport nf (enum_rows_not_pos_proportional net hnet e) hc
  obtain ⟨e', hW⟩ := reorder_invariant_frameG net e (threeRootRows k t) p c q.symm hrows
  exact three_root_matrix_form_of_frameG net hnet e' (fun j => c (p.symm j)) q.symm
    (fun j => hcpos (p.symm j)) k t hsum ht hW

#print axioms network_three_root_count_formsG
end MaxCaterpillar.Fiber.WipSep66
