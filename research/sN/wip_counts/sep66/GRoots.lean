import research.sN.wip_counts.sep66.GFactor
import MaxCaterpillar.Fiber.Count65.ZeroOneRoots.Actual
import MaxCaterpillar.Fiber.Count65.FrameTransport.ActualFrames

/-! # Root selection and normalized frames for an arbitrary second width

Generalizations of `ZeroOneRoots.Actual`, `FrameTransport.RootSelection`,
`FrameTransport.EnumeratedRepresentation` and `FrameTransport.ActualFrames` from
`Network 4 6 5` to `Network 4 6 h₂`.  The underlying finite classification
(`ZeroOneRoots.no_four_features_with_three_nonroots`, `normalizeFeatureFrame`, ...) is
the library's and is free of the second width.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipSep66

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Count65
open MaxCaterpillar.Fiber.Count65.FrameTransport MaxCaterpillar.Fiber.Count65.TwoRoots

variable {h₂ : ℕ}

private theorem no_representation_with_three_large_rowsG (A : Fin 4 → Point 4)
    (ell : Point 4) (Phi : (Fin 4 → ℝ) → ℝ)
    (h : ∀ x, Maximum 4 x = lin ell x + Phi (fun j => relu (lin (A j) x)))
    (hph : ∀ z t, 0 < t → Phi (t • z) = t * Phi z)
    (hsum : ∀ j, ∑ i, A j i = 0)
    (hcover : ∀ i, ∃ j, A j i = 0)
    (hmin : ∀ j, 2 ≤ (nonzeroCoordinates (A j)).card)
    (hn : 3 ≤ (Finset.univ.filter fun j => 3 ≤ (nonzeroCoordinates (A j)).card).card) :
    False := by
  classical
  have hused : ∀ i, ∃ j k, j ≠ k ∧ A j i ≠ 0 ∧ A k i ≠ 0 := by
    by_cases hall : ∀ j, 3 ≤ (nonzeroCoordinates (A j)).card
    · exact four_large_rows_columns_used A hall hcover
    · push_neg at hall
      obtain ⟨r, hr⟩ := hall
      have hlarge : ∀ j, j ≠ r → 3 ≤ (nonzeroCoordinates (A j)).card := by
        intro j hjr
        by_contra hj
        have hsub : (Finset.univ.filter fun k => 3 ≤ (nonzeroCoordinates (A k)).card) ⊆
            ((Finset.univ : Finset (Fin 4)).erase r).erase j := by
          intro k hk
          have hk' := (Finset.mem_filter.mp hk).2
          apply Finset.mem_erase.mpr
          refine ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ k⟩⟩
          · intro hkj
            exact hj (hkj ▸ hk')
          · intro hkr
            exact not_le_of_gt hr (hkr ▸ hk')
        have hc := Finset.card_le_of_subset hsub
        have he : (((Finset.univ : Finset (Fin 4)).erase r).erase j).card = 2 := by
          simp [hjr]
        rw [he] at hc
        linarith only [hn, hc]
      obtain ⟨u, v, hu, hv, huv⟩ :=
        Finset.one_lt_card_iff.mp (show 1 < (nonzeroCoordinates (A r)).card by
          exact lt_of_lt_of_le (by norm_num : 1 < 2) (hmin r))
      exact three_large_rows_columns_used A r u v huv
        ((mem_nonzeroCoordinates (A r) u).mp hu)
        ((mem_nonzeroCoordinates (A r) v).mp hv) hlarge hcover
  exact ZeroOneRoots.no_four_features_with_three_nonroots A ell Phi h hph hsum hcover hused hn

/-- Every exact Max4 network of first width six and any second width in the
four-invariant-row stratum has two distinct invariant coordinate-difference rows. -/
theorem max4_four_invariant_rows_have_two_rootsG (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hcard : (invRows net).card = 4) :
    ∃ j k : Fin 6, j ≠ k ∧ (∑ i, net.W₁ j i) = 0 ∧ (∑ i, net.W₁ k i) = 0 ∧
      (nonzeroCoordinates (net.W₁ j)).card = 2 ∧
      (nonzeroCoordinates (net.W₁ k)).card = 2 := by
  classical
  obtain ⟨e, ell, Phi, hfactor, _, hph, _, hsum, hcover, _⟩ :=
    four_feature_factorizationG net hnet hcard
  let A : Fin 4 → Point 4 := fun j => net.W₁ (e j).val
  have hmin : ∀ j, 2 ≤ (nonzeroCoordinates (A j)).card := by
    intro j
    apply two_le_card_nonzeroCoordinates (A j) (hsum j)
    intro he
    obtain ⟨i, hi⟩ := net.first_row_ne_zero_of_max4_six hnet (e j).val
    exact hi (congr_fun he i)
  have hfirst : ∃ p, (nonzeroCoordinates (A p)).card = 2 := by
    by_contra hn
    push_neg at hn
    have hlarge : ∀ j, 3 ≤ (nonzeroCoordinates (A j)).card := by
      intro j
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (hmin j) (Ne.symm (hn j)))
    have hN : (Finset.univ.filter fun j => 3 ≤ (nonzeroCoordinates (A j)).card) =
        Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlarge j]
    apply no_representation_with_three_large_rowsG A ell Phi hfactor hph hsum hcover hmin
    rw [hN, Finset.card_univ, Fintype.card_fin]
    norm_num
  obtain ⟨p, hp⟩ := hfirst
  have hsecond : ∃ q, q ≠ p ∧ (nonzeroCoordinates (A q)).card = 2 := by
    by_contra hn
    push_neg at hn
    have hlarge : ∀ j, j ≠ p → 3 ≤ (nonzeroCoordinates (A j)).card := by
      intro j hj
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (hmin j) (Ne.symm (hn j hj)))
    have hsub : (Finset.univ : Finset (Fin 4)).erase p ⊆
        Finset.univ.filter fun j => 3 ≤ (nonzeroCoordinates (A j)).card := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlarge j (Finset.ne_of_mem_erase hj)⟩
    have hc := Finset.card_le_of_subset hsub
    have he : ((Finset.univ : Finset (Fin 4)).erase p).card = 3 := by simp
    rw [he] at hc
    exact no_representation_with_three_large_rowsG A ell Phi hfactor hph hsum hcover hmin hc
  obtain ⟨q, hqp, hq⟩ := hsecond
  refine ⟨(e p).val, (e q).val, ?_, hsum p, hsum q, hp, hq⟩
  intro he
  exact hqp (e.injective (Subtype.ext he)).symm

/-! ## Enumerated rows -/

noncomputable def enumRows (net : Network 4 6 h₂) (e : Fin 4 ≃ invRows net) :
    Fin 4 → Point 4 :=
  fun j => net.W₁ (e j).val

theorem enum_rows_zero_sum (net : Network 4 6 h₂) (e : Fin 4 ≃ invRows net) (j : Fin 4) :
    ∑ i, enumRows net e j i = 0 :=
  (Finset.mem_filter.mp (e j).property).2

theorem enum_rows_nonzero (net : Network 4 6 h₂) (hnet : ∀ x, net.eval x = Maximum 4 x)
    (e : Fin 4 ≃ invRows net) (j : Fin 4) : enumRows net e j ≠ 0 := by
  intro hz
  obtain ⟨i, hi⟩ := net.first_row_ne_zero_of_max4_six hnet (e j).val
  exact hi (congr_fun hz i)

theorem enum_rows_not_pos_proportional (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (e : Fin 4 ≃ invRows net) (j k : Fin 4) (hjk : j ≠ k) (c : ℝ) (hc : 0 < c) :
    enumRows net e j ≠ c • enumRows net e k := by
  apply net.first_rows_not_pos_proportional_of_max4_six hnet _ hc
  intro he
  exact hjk (e.injective (Subtype.ext he))

theorem enum_rows_cover (net : Network 4 6 h₂) (hnet : ∀ x, net.eval x = Maximum 4 x)
    (e : Fin 4 ≃ invRows net) : ∀ i, ∃ j, enumRows net e j i = 0 := by
  intro i
  obtain ⟨j, hj, hji⟩ := max4_invariant_row_at_top_tie net hnet i
  have hjm : j ∈ invRows net := by simp [invRows, hj]
  refine ⟨e.symm ⟨j, hjm⟩, ?_⟩
  simpa only [enumRows, Equiv.apply_symm_apply] using hji

theorem invRows_card_of_enum (net : Network 4 6 h₂) (e : Fin 4 ≃ invRows net) :
    (invRows net).card = 4 := by
  have he := Fintype.card_congr e
  simpa only [Fintype.card_fin, Fintype.card_coe] using he.symm

/-- The maximum representation for any enumeration of the four invariant rows. -/
theorem enum_represents (net : Network 4 6 h₂) (hnet : ∀ x, net.eval x = Maximum 4 x)
    (e : Fin 4 ≃ invRows net) : Represents (enumRows net e) := by
  obtain ⟨e₀, ell, Phi, hfactor, _⟩ :=
    four_feature_factorizationG net hnet (invRows_card_of_enum net e)
  have h₀ : Represents (enumRows net e₀) := ⟨ell, Phi, hfactor⟩
  have hh := h₀.reindex_rows (e.trans e₀.symm)
  simpa only [enumRows, Equiv.trans_apply, Equiv.apply_symm_apply] using hh

theorem enum_root_card_bounds (net : Network 4 6 h₂) (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hcard : (invRows net).card = 4) (e : Fin 4 ≃ invRows net) :
    2 ≤ (rootIndices (enumRows net e)).card ∧ (rootIndices (enumRows net e)).card ≤ 4 := by
  classical
  obtain ⟨j, k, hjk, hj, hk, hjs, hks⟩ :=
    max4_four_invariant_rows_have_two_rootsG net hnet hcard
  have hjm : j ∈ invRows net := by simp [invRows, hj]
  have hkm : k ∈ invRows net := by simp [invRows, hk]
  let p := e.symm ⟨j, hjm⟩
  let q := e.symm ⟨k, hkm⟩
  have hp : p ∈ rootIndices (enumRows net e) := by
    rw [mem_rootIndices]
    simpa [enumRows, p] using hjs
  have hq : q ∈ rootIndices (enumRows net e) := by
    rw [mem_rootIndices]
    simpa [enumRows, q] using hks
  have hpq : p ≠ q := by
    intro he
    have he' := congr_arg (fun v => (e v).val) he
    exact hjk (by simpa [p, q] using he')
  constructor
  · exact Finset.one_lt_card_iff.mpr ⟨p, q, hp, hq, hpq⟩
  · simpa using (rootIndices (enumRows net e)).card_le_univ

theorem enum_root_card_cases (net : Network 4 6 h₂) (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hcard : (invRows net).card = 4) (e : Fin 4 ≃ invRows net) :
    (rootIndices (enumRows net e)).card = 2 ∨ (rootIndices (enumRows net e)).card = 3 ∨
      (rootIndices (enumRows net e)).card = 4 := by
  obtain ⟨hlo, hhi⟩ := enum_root_card_bounds net hnet hcard e
  interval_cases h : (rootIndices (enumRows net e)).card <;> tauto

/-- The normalized frame of an actual network of any second width. -/
noncomputable def normalizedFrameG (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x) (e : Fin 4 ≃ invRows net) :
    NormalizedFeatureFrame (enumRows net e) :=
  normalizeFeatureFrame (enumRows net e)
    (enum_rows_zero_sum net e) (enum_rows_nonzero net hnet e)
    (enum_rows_not_pos_proportional net hnet e)
    (enum_represents net hnet e) (enum_rows_cover net hnet e)

theorem reorder_invariant_frameG (net : Network 4 6 h₂)
    (e : Fin 4 ≃ invRows net) (B : Fin 4 → Point 4)
    (p : Equiv.Perm (Fin 4)) (c : Fin 4 → ℝ) (q : Equiv.Perm (Fin 4))
    (hrows : ∀ j, net.W₁ (e j).val = c j • (fun i => B (p j) (q i))) :
    ∃ e' : Fin 4 ≃ invRows net,
      ∀ j, net.W₁ (e' j).val = c (p.symm j) • (fun i => B j (q i)) := by
  refine ⟨p.symm.trans e, fun j => ?_⟩
  simpa only [Equiv.trans_apply, p.apply_symm_apply] using hrows (p.symm j)

theorem all_invariant_roots_of_card_fourG (net : Network 4 6 h₂)
    (e : Fin 4 ≃ invRows net) (hc : (rootIndices (enumRows net e)).card = 4) :
    ∀ j, (∑ i, net.W₁ j i) = 0 → (nonzeroCoordinates (net.W₁ j)).card = 2 := by
  classical
  intro j hj
  have hjm : j ∈ invRows net := by
    simp only [invRows, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hj
  let k : Fin 4 := e.symm ⟨j, hjm⟩
  have hk : k ∈ rootIndices (enumRows net e) := by
    by_contra hnot
    have hsub : rootIndices (enumRows net e) ⊆ (Finset.univ : Finset (Fin 4)).erase k := by
      intro l hl
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro he
      exact hnot (he ▸ hl)
    have hle := Finset.card_le_of_subset hsub
    rw [hc] at hle
    have he : ((Finset.univ : Finset (Fin 4)).erase k).card = 3 := by simp
    rw [he] at hle
    linarith only [hle]
  have hroot := (mem_rootIndices (enumRows net e) k).mp hk
  simpa only [enumRows, k, e.apply_symm_apply] using hroot

#print axioms max4_four_invariant_rows_have_two_rootsG
#print axioms enum_represents
#print axioms enum_root_card_cases
end MaxCaterpillar.Fiber.WipSep66
