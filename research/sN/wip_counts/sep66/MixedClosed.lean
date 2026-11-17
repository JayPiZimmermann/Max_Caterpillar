import research.sN.wip_counts.sep66.AnyGate
import research.sN.wip_counts.sep66.SepClopen
import MaxCaterpillar.Fiber.Mixed65.PhysicalBlowup
import MaxCaterpillar.Fiber.Mixed65.Boundary

/-! # The mixed sector is clopen in the exact fiber, for every second width

* `physical_bound_any`: every exact `Network 4 6 m` (any `m`, any biases) with first matrix
  `Mixed65.firstRows t` has `1 ≤ t * coefficientSize`. This is the library's
  `Mixed65.physical_coefficient_bound` (stated for `m = 5`) for every second width, obtained
  from `any_gate_coefficient_bound`.
* `isClosed_setM`: the mixed first-matrix sector is closed in `ExactFiber 4 6 h₂`; the only
  finite boundary of the mixed cone (the paired wall `t = 0`) is excluded by the bound.
* `isClosed_setP`: the paired sector is closed.
* `isClopen_setM`, `setM_symmetryInvariant`, `component_ne_of_mixed`: a mixed network and a
  non-mixed network lie in different components of the symmetry quotient.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipSep66

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Count65
open MaxCaterpillar.Fiber.Mixed65 (firstRows coefficientSize scaledCoefficientSize
  physicalCoefficientSize rowScale mixedA mixedB ClosedRows)

variable {h₂ : ℕ}

/-! ## The coefficient bound for every second width -/

theorem physical_bound_any {m : ℕ} (net : Network 4 6 m) (t : ℝ) (ht : 0 < t)
    (hW : net.W₁ = firstRows t) (hmax : ∀ y, net.eval y = Maximum 4 y) :
    1 ≤ t * coefficientSize net := by
  classical
  obtain ⟨_, _, hrem⟩ := Mixed65.physical_recession_diagonal_extraction net t hW hmax
  have hrep : ∀ x : Mixed65.InvariantState, Mixed65.invariantTarget x =
      (∑ j, (fun j => if 0 < net.W₂ j 4 then net.w₃ j else 0) j *
        Mixed65.physicalInvariantPart net t j x) +
        ∑ j in Finset.univ.filter (fun j => net.W₂ j 4 = 0),
          net.w₃ j * relu (Mixed65.physicalInvariantPart net t j x) := by
    intro x
    convert (hrem x).1 using 1
    congr 1
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with hj <;> simp [hj]
  have hd := Mixed65.physicalResidualSystem_represents net t _ _ hrep
  exact (any_gate_coefficient_bound _ t ht hd).trans
    (mul_le_mul_of_nonneg_left (Mixed65.physicalResidualSystem_coefficientSize_le net _ _) ht.le)

/-- The bound for positively scaled mixed rows, in the scaled coefficient size. -/
theorem scaled_bound_any {m : ℕ} (net : Network 4 6 m) (hmax : ∀ y, net.eval y = Maximum 4 y)
    {t : ℝ} (ht : 0 < t) (s : Fin 6 → ℝ) (hs : ∀ j, 0 < s j)
    (hrows : net.W₁ = fun j i => s j * firstRows t j i) :
    1 ≤ t * scaledCoefficientSize net s := by
  have hex : ∀ y, (scaleFirst net (fun j => (s j)⁻¹)).eval y = Maximum 4 y := fun y =>
    (scaleFirst_eval net _ (fun j => inv_pos.mpr (hs j)) y).trans (hmax y)
  have hW : (scaleFirst net (fun j => (s j)⁻¹)).W₁ = firstRows t := by
    funext j i
    change (s j)⁻¹ * net.W₁ j i = _
    rw [hrows, ← mul_assoc, inv_mul_cancel (ne_of_gt (hs j)), one_mul]
  have h := physical_bound_any _ t ht hW hex
  have hc : coefficientSize (scaleFirst net (fun j => (s j)⁻¹)) =
      scaledCoefficientSize net s := by
    simp only [coefficientSize, scaledCoefficientSize, scaleFirst, div_inv_eq_mul, mul_assoc]
  rwa [hc] at h

/-- The bound with the denominator cleared, in the pivot coordinates of the first matrix. -/
theorem cleared_bound_any {m : ℕ} (net : Network 4 6 m) (hmax : ∀ y, net.eval y = Maximum 4 y)
    {t : ℝ} (ht : 0 < t) (s : Fin 6 → ℝ) (hs : ∀ j, 0 < s j)
    (hrows : net.W₁ = fun j i => s j * firstRows t j i) :
    mixedB net ≤ mixedA net * physicalCoefficientSize net := by
  have h := mul_le_mul_of_nonneg_left (scaled_bound_any net hmax ht s hs hrows) (hs 3).le
  have ha : mixedA net = s 3 * t := by
    change net.W₁ 3 0 = s 3 * t
    rw [hrows]
    rfl
  have hb : mixedB net = s 3 := by
    change net.W₁ 3 2 = s 3
    rw [hrows]
    change s 3 * 1 = s 3
    ring
  have hp : physicalCoefficientSize net = scaledCoefficientSize net s := by
    change scaledCoefficientSize net (rowScale net) = _
    rw [Mixed65.rowScale_of_scaled_firstRows net t s hrows]
  rw [ha, hb, hp]
  simpa only [mul_one, mul_assoc] using h

/-! ## The labeled scaled mixed set is closed -/

def labeledM (h₂ : ℕ) : Set (ExactFiber 4 6 h₂) :=
  {net | ∃ t : ℝ, 0 < t ∧ ∃ s : Fin 6 → ℝ,
    (∀ j, 0 < s j) ∧ net.val.W₁ = fun j i => s j * firstRows t j i}

theorem isClosed_labeledM (h₂ : ℕ) : IsClosed (labeledM h₂) := by
  apply isClosed_of_closure_subset
  intro net hn
  have hclosed : IsClosed ({n : ExactFiber 4 6 h₂ | ClosedRows n.val} ∩
      {n : ExactFiber 4 6 h₂ | mixedB n.val ≤ mixedA n.val * physicalCoefficientSize n.val}) :=
    Mixed65.isClosed_closedRows_exactFiber.inter
      (isClosed_le (Mixed65.continuous_mixedB.comp continuous_subtype_val)
        ((Mixed65.continuous_mixedA.comp continuous_subtype_val).mul
          (Mixed65.continuous_physicalCoefficientSize.comp continuous_subtype_val)))
  have hsub : labeledM h₂ ⊆ {n : ExactFiber 4 6 h₂ | ClosedRows n.val} ∩
      {n : ExactFiber 4 6 h₂ | mixedB n.val ≤ mixedA n.val * physicalCoefficientSize n.val} := by
    rintro n ⟨t, ht, s, hs, hrows⟩
    exact ⟨Mixed65.closedRows_of_scaled_firstRows n.val ht s hs hrows,
      cleared_bound_any n.val n.property ht s hs hrows⟩
  obtain ⟨hrows, hineq'⟩ := closure_minimal hsub hclosed hn
  have hineq : mixedB net.val ≤ mixedA net.val * physicalCoefficientSize net.val := hineq'
  have hrows : ClosedRows net.val := hrows
  have hb := Mixed65.closedRows_b_pos net.val net.property hrows
  have ha : 0 < mixedA net.val := by
    by_contra hna
    have ha0 : mixedA net.val = 0 :=
      le_antisymm (le_of_not_gt hna) (Mixed65.closedRows_a_nonneg net.val hrows)
    rw [ha0, zero_mul] at hineq
    exact (not_le_of_gt hb) hineq
  obtain ⟨ht, hs, hw⟩ := Mixed65.closedRows_pos_scaled net.val net.property hrows ha
  exact ⟨mixedA net.val / mixedB net.val, ht, rowScale net.val, hs, hw⟩

/-! ## Permutations -/

def permHomeo (p : Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 4)) :
    ExactFiber 4 6 h₂ ≃ₜ ExactFiber 4 6 h₂ :=
  (permuteHiddenHomeomorph p (Equiv.refl _)).trans (permuteInputsHomeomorph q)

@[simp] theorem permHomeo_W₁ (p : Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 4))
    (net : ExactFiber 4 6 h₂) (j : Fin 6) (i : Fin 4) :
    (permHomeo p q net).val.W₁ j i = net.val.W₁ (p j) (q i) := rfl

@[simp] theorem permHomeo_symm_W₁ (p : Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 4))
    (net : ExactFiber 4 6 h₂) (j : Fin 6) (i : Fin 4) :
    ((permHomeo p q).symm net).val.W₁ j i = net.val.W₁ (p.symm j) (q.symm i) := rfl

/-! ## The mixed sector -/

def setM (h₂ : ℕ) : Set (ExactFiber 4 6 h₂) := {net | MixedForm net.val}

theorem setM_eq (h₂ : ℕ) :
    setM h₂ = ⋃ p : Equiv.Perm (Fin 6), ⋃ q : Equiv.Perm (Fin 4),
      permHomeo p q '' labeledM h₂ := by
  ext net
  constructor
  · rintro ⟨t, ht, c, hc, p, q, hrows⟩
    apply Set.mem_iUnion.mpr
    refine ⟨p, Set.mem_iUnion.mpr ⟨q, ?_⟩⟩
    refine ⟨(permHomeo p q).symm net, ?_, (permHomeo p q).apply_symm_apply net⟩
    refine ⟨t, ht, (fun j => c (p.symm j)), (fun j => hc (p.symm j)), ?_⟩
    funext j i
    rw [permHomeo_symm_W₁, hrows]
    simp only [Equiv.apply_symm_apply]
  · intro hn
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hn
    obtain ⟨q, b, ⟨t, ht, c, hc, hrows⟩, hb⟩ := Set.mem_iUnion.mp hp
    subst net
    refine ⟨t, ht, (fun j => c (p j)), (fun j => hc (p j)), p, q, ?_⟩
    intro j i
    rw [permHomeo_W₁, hrows]

theorem isClosed_setM (h₂ : ℕ) : IsClosed (setM h₂) := by
  rw [setM_eq]
  apply isClosed_iUnion_of_finite
  intro p
  apply isClosed_iUnion_of_finite
  intro q
  exact (permHomeo p q).isClosedMap _ (isClosed_labeledM h₂)

/-! ## The paired sector -/

def setP (h₂ : ℕ) : Set (ExactFiber 4 6 h₂) := {net | PairedForm net.val}

theorem PairedForm.of_SP {net net' : Network 4 6 h₂} (hSP : SP net.W₁ net'.W₁)
    (h : PairedForm net') : PairedForm net := by
  obtain ⟨a, b, c, d, hd, h⟩ := h
  exact ⟨a, b, c, d, hd, SP.trans' hSP h⟩

theorem MixedForm.of_SP {net net' : Network 4 6 h₂} (hSP : SP net.W₁ net'.W₁)
    (h : MixedForm net') : MixedForm net := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, SP.trans' hSP h⟩

theorem setP_eq (h₂ : ℕ) : setP h₂ = ⋃ p : Equiv.Perm (Fin 6), ⋃ q : Equiv.Perm (Fin 4),
    {net : ExactFiber 4 6 h₂ | SectorSeparation.PairedClosedRows (permNet net.val p q).W₁} := by
  ext net
  simp only [setP, Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · intro h
    exact coneP_of_pairedForm net.val h
  · rintro ⟨p, q, hc⟩
    have hex := permNet_exact net.val net.property p q
    apply PairedForm.of_SP (SP_permNet net.val p q)
    obtain ⟨a, b, c, d, hd, s, hs, hA⟩ := SectorSeparation.labeled_of_pairedClosedRows _
      (rows_ne_of_exact _ hex)
      (fun j k hjk t ht => (permNet net.val p q).first_rows_not_pos_proportional_of_max4_six
        hex hjk ht) hc
    exact ⟨a, b, c, d, hd, s, hs, Equiv.refl _, Equiv.refl _,
      fun j i => congrFun (congrFun hA j) i⟩

theorem isClosed_setP (h₂ : ℕ) : IsClosed (setP h₂) := by
  rw [setP_eq]
  apply isClosed_iUnion_of_finite
  intro p
  apply isClosed_iUnion_of_finite
  intro q
  exact SectorSeparation.isClosed_pairedClosedRows.preimage (continuous_permW₁ p q)

/-! ## Clopen and invariant -/

theorem setM_compl (h₂ : ℕ) : (setM h₂)ᶜ = setX h₂ ∪ setP h₂ := by
  ext net
  simp only [setM, setX, setP, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · intro hM
    rcases inX_or_inPM net.val net.property with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hM
  · rintro (hX | hP) hM
    · exact inX_inPM_disjoint net.val ⟨hX, Or.inr hM⟩
    · exact hM.not_np2 hP.np2

theorem isClopen_setM (h₂ : ℕ) : IsClopen (setM h₂) := by
  refine ⟨?_, isClosed_setM h₂⟩
  rw [← isClosed_compl_iff, setM_compl]
  exact (isClosed_setX h₂).union (isClosed_setP h₂)

theorem mixed_iff_of_SP {a b : Network 4 6 h₂} (hab : SP a.W₁ b.W₁) (hba : SP b.W₁ a.W₁) :
    MixedForm a ↔ MixedForm b :=
  ⟨fun h => MixedForm.of_SP hba h, fun h => MixedForm.of_SP hab h⟩

theorem setM_symmetryInvariant (h₂ : ℕ) : SymmetryInvariant (setM h₂) := by
  apply symmetryInvariant_of_step
  intro a b hab
  change MixedForm a.val ↔ MixedForm b.val
  cases hab with
  | first s hs =>
    apply mixed_iff_of_SP
    · exact ⟨fun j => 1 / s j, fun j => one_div_pos.mpr (hs j), Equiv.refl _, Equiv.refl _,
        fun j i => by
          change a.val.W₁ j i = 1 / s j * (s j * a.val.W₁ j i)
          field_simp [ne_of_gt (hs j)]
          ring⟩
    · exact ⟨s, hs, Equiv.refl _, Equiv.refl _, fun j i => rfl⟩
  | second s hs =>
    exact Iff.rfl
  | hidden p q =>
    apply mixed_iff_of_SP
    · exact ⟨fun _ => 1, fun _ => one_pos, p.symm, Equiv.refl _, fun j i => by
        change a.val.W₁ j i = 1 * a.val.W₁ (p (p.symm j)) i
        rw [p.apply_symm_apply, one_mul]⟩
    · exact ⟨fun _ => 1, fun _ => one_pos, p, Equiv.refl _, fun j i => by
        change a.val.W₁ (p j) i = 1 * a.val.W₁ (p j) i
        rw [one_mul]⟩
  | input p =>
    apply mixed_iff_of_SP
    · exact ⟨fun _ => 1, fun _ => one_pos, Equiv.refl _, p.symm, fun j i => by
        change a.val.W₁ j i = 1 * a.val.W₁ j (p (p.symm i))
        rw [p.apply_symm_apply, one_mul]⟩
    · exact ⟨fun _ => 1, fun _ => one_pos, Equiv.refl _, p, fun j i => by
        change a.val.W₁ j (p i) = 1 * a.val.W₁ j (p i)
        rw [one_mul]⟩

/-- **A mixed network and a non-mixed network lie in different components of the symmetry
quotient, for every second width.** -/
theorem component_ne_of_mixed (a b : ExactFiber 4 6 h₂) (ha : MixedForm a.val)
    (hb : ¬ MixedForm b.val) :
    (ConnectedComponents.mk (quotientMk a) :
      ConnectedComponents (SymmetryQuotient 4 6 h₂)) ≠
      ConnectedComponents.mk (quotientMk b) := by
  intro hab
  have hsat : ∀ x y, quotientMk x = quotientMk y → (x ∈ setM h₂ ↔ y ∈ setM h₂) :=
    fun x y hxy => setM_symmetryInvariant h₂ x y ((quotientMk_eq_iff x y).mp hxy)
  have hQ : IsClopen (quotientMk '' setM h₂) :=
    isClopen_image_of_saturated quotientMk_quotientMap hsat (isClopen_setM h₂)
  have hcc := hQ.connectedComponent_subset (x := quotientMk a) ⟨a, ha, rfl⟩
  have hbmem : quotientMk b ∈ connectedComponent (quotientMk a) := by
    rw [ConnectedComponents.coe_eq_coe] at hab
    rw [hab]
    exact mem_connectedComponent
  obtain ⟨c, hc, hcb⟩ := hcc hbmem
  exact hb ((hsat c b hcb).mp hc)

#print axioms physical_bound_any
#print axioms isClopen_setM
#print axioms component_ne_of_mixed

end MaxCaterpillar.Fiber.WipSep66
