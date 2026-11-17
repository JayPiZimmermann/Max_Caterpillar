import research.sN.wip_counts.sep66.SepExact
import MaxCaterpillar.Fiber.Separation

/-! # The star-type sector `X = star ∪ star-nonroot ∪ fork` is clopen, for every second width

`setX h₂ = {net ∈ ExactFiber 4 6 h₂ | InX net}` is closed (finite union of closed cones,
each containing only `X`-networks), its complement `{InPM}` is closed (paired wedge and
mixed cone), and it is invariant under the genuine symmetries.  Hence it is a union of
connected components of the symmetry quotient: an `X`-network and a paired or mixed network
are never in the same component (`component_ne_of_inX`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MaxCaterpillar.Fiber.WipSep66

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Count65

variable {h₂ : ℕ}

def setX (h₂ : ℕ) : Set (ExactFiber 4 6 h₂) := {net | InX net.val}

def setPM (h₂ : ℕ) : Set (ExactFiber 4 6 h₂) := {net | InPM net.val}

theorem continuous_permW₁ (p : Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 4)) :
    Continuous fun net : ExactFiber 4 6 h₂ => (permNet net.val p q).W₁ := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  exact (continuous_apply (q i)).comp ((continuous_apply (p j)).comp
    (continuous_W₁.comp continuous_subtype_val))

theorem setX_eq (h₂ : ℕ) : setX h₂ = ⋃ p : Equiv.Perm (Fin 6), ⋃ q : Equiv.Perm (Fin 4),
    {net : ExactFiber 4 6 h₂ | ConeS (permNet net.val p q).W₁ ∨
      ConeSN (permNet net.val p q).W₁ ∨ ConeF (permNet net.val p q).W₁} := by
  ext net
  simp only [setX, Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · rintro (h | h | h)
    · obtain ⟨p, q, hc⟩ := coneS_of_starForm net.val h
      exact ⟨p, q, Or.inl hc⟩
    · obtain ⟨p, q, hc⟩ := coneSN_of_snForm net.val h
      exact ⟨p, q, Or.inr (Or.inl hc)⟩
    · obtain ⟨p, q, hc⟩ := coneF_of_forkForm net.val h
      exact ⟨p, q, Or.inr (Or.inr hc)⟩
  · rintro ⟨p, q, hc⟩
    have hex := permNet_exact net.val net.property p q
    apply InX.of_SP (SP_permNet net.val p q)
    rcases hc with hc | hc | hc
    · exact inX_of_coneS _ hex hc
    · exact inX_of_coneSN _ hex hc
    · exact inX_of_coneF _ hex hc

theorem setPM_eq (h₂ : ℕ) : setPM h₂ = ⋃ p : Equiv.Perm (Fin 6), ⋃ q : Equiv.Perm (Fin 4),
    {net : ExactFiber 4 6 h₂ | SectorSeparation.PairedClosedRows (permNet net.val p q).W₁ ∨
      ConeM (permNet net.val p q).W₁} := by
  ext net
  simp only [setPM, Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · rintro (h | h)
    · obtain ⟨p, q, hc⟩ := coneP_of_pairedForm net.val h
      exact ⟨p, q, Or.inl hc⟩
    · obtain ⟨p, q, hc⟩ := coneM_of_mixedForm net.val h
      exact ⟨p, q, Or.inr hc⟩
  · rintro ⟨p, q, hc⟩
    have hex := permNet_exact net.val net.property p q
    apply InPM.of_SP (SP_permNet net.val p q)
    rcases hc with hc | hc
    · exact inPM_of_coneP _ hex hc
    · exact inPM_of_coneM _ hex hc

theorem isClosed_setX (h₂ : ℕ) : IsClosed (setX h₂) := by
  rw [setX_eq]
  apply isClosed_iUnion_of_finite
  intro p
  apply isClosed_iUnion_of_finite
  intro q
  simp only [Set.setOf_or]
  exact ((isClosed_coneS.preimage (continuous_permW₁ p q)).union
    ((isClosed_coneSN.preimage (continuous_permW₁ p q)).union
      (isClosed_coneF.preimage (continuous_permW₁ p q))))

theorem isClosed_setPM (h₂ : ℕ) : IsClosed (setPM h₂) := by
  rw [setPM_eq]
  apply isClosed_iUnion_of_finite
  intro p
  apply isClosed_iUnion_of_finite
  intro q
  simp only [Set.setOf_or]
  exact (SectorSeparation.isClosed_pairedClosedRows.preimage (continuous_permW₁ p q)).union
    (isClosed_coneM.preimage (continuous_permW₁ p q))

theorem setX_compl (h₂ : ℕ) : (setX h₂)ᶜ = setPM h₂ := by
  ext net
  simp only [setX, setPM, Set.mem_compl_iff, Set.mem_setOf_eq]
  constructor
  · intro h
    rcases inX_or_inPM net.val net.property with h' | h'
    · exact absurd h' h
    · exact h'
  · intro h hX
    exact inX_inPM_disjoint net.val ⟨hX, h⟩

/-- **The star-type sector is clopen in the exact fiber, for every second width.** -/
theorem isClopen_setX (h₂ : ℕ) : IsClopen (setX h₂) := by
  refine ⟨?_, isClosed_setX h₂⟩
  rw [← isClosed_compl_iff, setX_compl]
  exact isClosed_setPM h₂

/-! ## Symmetry invariance -/

theorem inX_iff_of_SP {a b : Network 4 6 h₂} (hab : SP a.W₁ b.W₁) (hba : SP b.W₁ a.W₁) :
    InX a ↔ InX b :=
  ⟨fun h => InX.of_SP hba h, fun h => InX.of_SP hab h⟩

theorem setX_symmetryInvariant (h₂ : ℕ) : SymmetryInvariant (setX h₂) := by
  apply symmetryInvariant_of_step
  intro a b hab
  change InX a.val ↔ InX b.val
  cases hab with
  | first s hs =>
    apply inX_iff_of_SP
    · exact ⟨fun j => 1 / s j, fun j => one_div_pos.mpr (hs j), Equiv.refl _, Equiv.refl _,
        fun j i => by
          change a.val.W₁ j i = 1 / s j * (s j * a.val.W₁ j i)
          field_simp [ne_of_gt (hs j)]
          ring⟩
    · exact ⟨s, hs, Equiv.refl _, Equiv.refl _, fun j i => rfl⟩
  | second s hs =>
    exact Iff.rfl
  | hidden p q =>
    apply inX_iff_of_SP
    · exact ⟨fun _ => 1, fun _ => one_pos, p.symm, Equiv.refl _, fun j i => by
        change a.val.W₁ j i = 1 * a.val.W₁ (p (p.symm j)) i
        rw [p.apply_symm_apply, one_mul]⟩
    · exact ⟨fun _ => 1, fun _ => one_pos, p, Equiv.refl _, fun j i => by
        change a.val.W₁ (p j) i = 1 * a.val.W₁ (p j) i
        rw [one_mul]⟩
  | input p =>
    apply inX_iff_of_SP
    · exact ⟨fun _ => 1, fun _ => one_pos, Equiv.refl _, p.symm, fun j i => by
        change a.val.W₁ j i = 1 * a.val.W₁ j (p (p.symm i))
        rw [p.apply_symm_apply, one_mul]⟩
    · exact ⟨fun _ => 1, fun _ => one_pos, Equiv.refl _, p, fun j i => by
        change a.val.W₁ j (p i) = 1 * a.val.W₁ j (p i)
        rw [one_mul]⟩

/-! ## Separation of components -/

/-- **An `X`-network and a non-`X` (paired or mixed) network lie in different connected
components of the symmetry quotient, for every second width.** -/
theorem component_ne_of_inX (a b : ExactFiber 4 6 h₂) (ha : InX a.val) (hb : ¬ InX b.val) :
    (ConnectedComponents.mk (quotientMk a) :
      ConnectedComponents (SymmetryQuotient 4 6 h₂)) ≠
      ConnectedComponents.mk (quotientMk b) := by
  intro hab
  have hsat : ∀ x y, quotientMk x = quotientMk y → (x ∈ setX h₂ ↔ y ∈ setX h₂) :=
    fun x y hxy => setX_symmetryInvariant h₂ x y ((quotientMk_eq_iff x y).mp hxy)
  have hQ : IsClopen (quotientMk '' setX h₂) :=
    isClopen_image_of_saturated quotientMk_quotientMap hsat (isClopen_setX h₂)
  have hcc := hQ.connectedComponent_subset (x := quotientMk a) ⟨a, ha, rfl⟩
  have hbmem : quotientMk b ∈ connectedComponent (quotientMk a) := by
    rw [ConnectedComponents.coe_eq_coe] at hab
    rw [hab]
    exact mem_connectedComponent
  obtain ⟨c, hc, hcb⟩ := hcc hbmem
  exact hb ((hsat c b hcb).mp hc)

end MaxCaterpillar.Fiber.WipSep66
