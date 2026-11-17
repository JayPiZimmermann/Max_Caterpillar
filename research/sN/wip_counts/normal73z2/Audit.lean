import research.sN.wip_counts.normal73z2.Main
import research.sN.wip_counts.code73.Defs

/-! # Independent audit of normal73z2

The headline `MaxCaterpillar.Fiber.WipNormal73z2.normalFormP7_z2` is restated three times, with
no project namespace opened and every project name fully qualified (only `BigOperators` is opened,
for the `∑` notation):

* `Normal73z2Audit.normalFormP7_z2_lib`: the package-local definitions `P7Form`, `ref73` (and the
  library predicate `Network.HasZeroBiases`) are replaced by their bodies; the remaining notions
  are the library's `ExactFiber`, `SymmetryQuotient`, `quotientMk`, `ConnectedComponents`.
* `Normal73z2Audit.normalFormP7_z2_unfolded`: in addition `ExactFiber 4 7 3` is the subtype of
  all-input exact networks (`Network.eval x = Maximum 4 x` for every real `x`),
  `SymmetryQuotient 4 7 3` is `Quotient (symmetrySetoid 4 7 3)`, `quotientMk` is `Quotient.mk`,
  and the topology of the quotient is written out as the quotient topology of the subspace
  topology of the parameter topology.
* `Normal73z2Audit.normalFormP7_z2_code73`: the same statement with the consumer's interface
  `WipCode73.P7Form`, `WipCode73.ref73` (the later assembly with `codeMoveToId`).

All three are proved by the package theorem itself, so they type-check only if the package's
statement is definitionally this one. Nonvacuity of the stratum hypothesis: an exact `(7,3)`
network, built here from `maxFourNet` without package code, has exactly two zero-sum rows.
-/

set_option autoImplicit false

open BigOperators

/-! ## The library notions in the statement -/

example (net : MaxCaterpillar.Network 4 7 3) (x : Fin 4 → ℝ) :
    net.eval x =
      (∑ k, net.w₃ k * MaxCaterpillar.relu
        ((∑ j, net.W₂ k j * MaxCaterpillar.relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) +
          net.b₂ k)) + net.b₃ := rfl

example (t : ℝ) : MaxCaterpillar.relu t = max 0 t := rfl

example (x : Fin 4 → ℝ) : MaxCaterpillar.Maximum 4 x = Finset.univ.sup' Finset.univ_nonempty x :=
  rfl

example : MaxCaterpillar.Fiber.SymmetryQuotient 4 7 3 =
    Quotient (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3) := rfl

example : (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3).r =
    EqvGen (@MaxCaterpillar.Fiber.SymmetryStep 4 7 3 _) := rfl

example (net : MaxCaterpillar.Fiber.ExactFiber 4 7 3) :
    MaxCaterpillar.Fiber.quotientMk net =
      Quotient.mk (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3) net := rfl

example : MaxCaterpillar.Fiber.ExactFiber 4 7 3 =
    {n : MaxCaterpillar.Network 4 7 3 //
      ∀ x : Fin 4 → ℝ, n.eval x = MaxCaterpillar.Maximum 4 x} := rfl

example : (inferInstance : TopologicalSpace (MaxCaterpillar.Fiber.SymmetryQuotient 4 7 3)) =
    TopologicalSpace.coinduced (Quotient.mk (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3))
      (TopologicalSpace.induced
        (Subtype.val : MaxCaterpillar.Fiber.ExactFiber 4 7 3 → MaxCaterpillar.Network 4 7 3)
        (TopologicalSpace.induced (MaxCaterpillar.Fiber.networkEquivParameters 4 7 3)
          inferInstance)) := rfl

/-! ## The package-local interface is the consumer's one -/

example (net : MaxCaterpillar.Network 4 7 3) :
    MaxCaterpillar.Fiber.WipNormal73z2.P7Form net ↔ MaxCaterpillar.Fiber.WipCode73.P7Form net :=
  Iff.rfl

example : MaxCaterpillar.Fiber.WipNormal73z2.ref73 = MaxCaterpillar.Fiber.WipCode73.ref73 := rfl

example : MaxCaterpillar.Fiber.WipNormal73z2.ref73.val =
    MaxCaterpillar.Network.padFirst 1 MaxCaterpillar.Frontier.maxFourNet := rfl

/-! ## The headline with the package-local definitions unfolded -/

theorem Normal73z2Audit.normalFormP7_z2_lib (net : MaxCaterpillar.Fiber.ExactFiber 4 7 3)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 2) :
    (ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk net) :
        ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 7 3)) =
        ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk
          (⟨MaxCaterpillar.Network.padFirst 1 MaxCaterpillar.Frontier.maxFourNet, fun x =>
            (MaxCaterpillar.Network.padFirst_eval 1 MaxCaterpillar.Frontier.maxFourNet x).trans
              (MaxCaterpillar.Frontier.maxFourNet_eval x)⟩ :
            MaxCaterpillar.Fiber.ExactFiber 4 7 3)) ∨
      ∃ net' : MaxCaterpillar.Fiber.ExactFiber 4 7 3,
        ((net'.val.b₁ = 0 ∧ net'.val.b₂ = 0 ∧ net'.val.b₃ = 0) ∧ net'.val.w₃ = ![1, -1, 1] ∧
          ∃ (U : Fin 2 → Fin 2 → ℝ) (α β : ℝ), U 0 0 * U 1 1 - U 0 1 * U 1 0 ≠ 0 ∧
            α * U 0 0 + β * U 1 0 = 1 ∧ α * U 0 1 + β * U 1 1 = -1 ∧
            net'.val.W₁ 0 = ![1, -1, 0, 0] ∧ net'.val.W₁ 1 = ![0, 0, 1, -1] ∧
            net'.val.W₁ 2 = ![0, U 0 0, 0, U 0 1] ∧ net'.val.W₁ 3 = ![0, -U 0 0, 0, -U 0 1] ∧
            net'.val.W₁ 4 = ![0, U 1 0, 0, U 1 1] ∧ net'.val.W₁ 5 = ![0, -U 1 0, 0, -U 1 1] ∧
            net'.val.W₂ 2 = ![1, -1, α, -α, β, -β, 0]) ∧
        (ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk net) :
            ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 7 3)) =
          ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk net') :=
  MaxCaterpillar.Fiber.WipNormal73z2.normalFormP7_z2 net hz

/-! ## The headline with the quotient and its topology unfolded -/

theorem Normal73z2Audit.normalFormP7_z2_unfolded
    (net : {n : MaxCaterpillar.Network 4 7 3 //
      ∀ x : Fin 4 → ℝ, n.eval x = MaxCaterpillar.Maximum 4 x})
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 2) :
    @ConnectedComponents.mk (Quotient (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3))
        (TopologicalSpace.coinduced (Quotient.mk (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3))
          (TopologicalSpace.induced
            (Subtype.val : MaxCaterpillar.Fiber.ExactFiber 4 7 3 → MaxCaterpillar.Network 4 7 3)
            (TopologicalSpace.induced (MaxCaterpillar.Fiber.networkEquivParameters 4 7 3)
              inferInstance)))
        (Quotient.mk (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3) net) =
      @ConnectedComponents.mk (Quotient (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3))
        (TopologicalSpace.coinduced (Quotient.mk (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3))
          (TopologicalSpace.induced
            (Subtype.val : MaxCaterpillar.Fiber.ExactFiber 4 7 3 → MaxCaterpillar.Network 4 7 3)
            (TopologicalSpace.induced (MaxCaterpillar.Fiber.networkEquivParameters 4 7 3)
              inferInstance)))
        (Quotient.mk (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3)
          ⟨MaxCaterpillar.Network.padFirst 1 MaxCaterpillar.Frontier.maxFourNet, fun x =>
            (MaxCaterpillar.Network.padFirst_eval 1 MaxCaterpillar.Frontier.maxFourNet x).trans
              (MaxCaterpillar.Frontier.maxFourNet_eval x)⟩) ∨
    ∃ net' : {n : MaxCaterpillar.Network 4 7 3 //
        ∀ x : Fin 4 → ℝ, n.eval x = MaxCaterpillar.Maximum 4 x},
      ((net'.val.b₁ = 0 ∧ net'.val.b₂ = 0 ∧ net'.val.b₃ = 0) ∧ net'.val.w₃ = ![1, -1, 1] ∧
        ∃ (U : Fin 2 → Fin 2 → ℝ) (α β : ℝ), U 0 0 * U 1 1 - U 0 1 * U 1 0 ≠ 0 ∧
          α * U 0 0 + β * U 1 0 = 1 ∧ α * U 0 1 + β * U 1 1 = -1 ∧
          net'.val.W₁ 0 = ![1, -1, 0, 0] ∧ net'.val.W₁ 1 = ![0, 0, 1, -1] ∧
          net'.val.W₁ 2 = ![0, U 0 0, 0, U 0 1] ∧ net'.val.W₁ 3 = ![0, -U 0 0, 0, -U 0 1] ∧
          net'.val.W₁ 4 = ![0, U 1 0, 0, U 1 1] ∧ net'.val.W₁ 5 = ![0, -U 1 0, 0, -U 1 1] ∧
          net'.val.W₂ 2 = ![1, -1, α, -α, β, -β, 0]) ∧
      @ConnectedComponents.mk (Quotient (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3))
          (TopologicalSpace.coinduced (Quotient.mk (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3))
            (TopologicalSpace.induced
              (Subtype.val : MaxCaterpillar.Fiber.ExactFiber 4 7 3 → MaxCaterpillar.Network 4 7 3)
              (TopologicalSpace.induced (MaxCaterpillar.Fiber.networkEquivParameters 4 7 3)
                inferInstance)))
          (Quotient.mk (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3) net) =
        @ConnectedComponents.mk (Quotient (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3))
          (TopologicalSpace.coinduced (Quotient.mk (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3))
            (TopologicalSpace.induced
              (Subtype.val : MaxCaterpillar.Fiber.ExactFiber 4 7 3 → MaxCaterpillar.Network 4 7 3)
              (TopologicalSpace.induced (MaxCaterpillar.Fiber.networkEquivParameters 4 7 3)
                inferInstance)))
          (Quotient.mk (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3) net') :=
  MaxCaterpillar.Fiber.WipNormal73z2.normalFormP7_z2 net hz

/-! ## The headline with the consumer's interface (`code73`) -/

theorem Normal73z2Audit.normalFormP7_z2_code73 (net : MaxCaterpillar.Fiber.ExactFiber 4 7 3)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 2) :
    (ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk net) :
        ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 7 3)) =
        ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk
          MaxCaterpillar.Fiber.WipCode73.ref73) ∨
      ∃ net' : MaxCaterpillar.Fiber.ExactFiber 4 7 3,
        MaxCaterpillar.Fiber.WipCode73.P7Form net'.val ∧
        (ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk net) :
            ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 7 3)) =
          ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk net') :=
  MaxCaterpillar.Fiber.WipNormal73z2.normalFormP7_z2 net hz

/-! ## Nonvacuity of the stratum hypothesis (independent of the package) -/

/-- `maxFourNet` with a seventh first-hidden-layer neuron of input row `x₂` and zero outgoing
weights. -/
noncomputable def Normal73z2Audit.witness : MaxCaterpillar.Network 4 (6 + 1) 3 :=
  ⟨Fin.append MaxCaterpillar.Frontier.maxFourNet.W₁ (fun _ => ![0, 0, 1, 0]),
    Fin.append MaxCaterpillar.Frontier.maxFourNet.b₁ (fun _ => 0),
    fun k => Fin.append (MaxCaterpillar.Frontier.maxFourNet.W₂ k) (fun _ => 0),
    MaxCaterpillar.Frontier.maxFourNet.b₂, MaxCaterpillar.Frontier.maxFourNet.w₃,
    MaxCaterpillar.Frontier.maxFourNet.b₃⟩

theorem Normal73z2Audit.witness_eval (x : Fin 4 → ℝ) :
    Normal73z2Audit.witness.eval x = MaxCaterpillar.Maximum 4 x := by
  rw [← MaxCaterpillar.Frontier.maxFourNet_eval x]
  unfold MaxCaterpillar.Network.eval Normal73z2Audit.witness
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero, add_zero]

theorem Normal73z2Audit.stratum_nonempty : ∃ net : MaxCaterpillar.Fiber.ExactFiber 4 7 3,
    (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 2 := by
  refine ⟨⟨Normal73z2Audit.witness, Normal73z2Audit.witness_eval⟩, ?_⟩
  have hset : (Finset.univ.filter fun j : Fin (6 + 1) =>
      (∑ i, Normal73z2Audit.witness.W₁ j i) = 0) =
      {Fin.castAdd 1 (0 : Fin 6), Fin.castAdd 1 (1 : Fin 6)} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have hW : Normal73z2Audit.witness.W₁ (Fin.castAdd 1 i) =
          MaxCaterpillar.Frontier.maxFourNet.W₁ i := by
        show Fin.append MaxCaterpillar.Frontier.maxFourNet.W₁
          (fun _ : Fin 1 => (![0, 0, 1, 0] : Fin 4 → ℝ)) (Fin.castAdd 1 i) = _
        rw [Fin.append_left]
      rw [hW]
      fin_cases i <;> simp [MaxCaterpillar.Frontier.maxFourNet, Fin.sum_univ_four, Fin.ext_iff]
    · have hW : Normal73z2Audit.witness.W₁ (Fin.natAdd 6 i) = ![0, 0, 1, 0] := by
        show Fin.append MaxCaterpillar.Frontier.maxFourNet.W₁
          (fun _ : Fin 1 => (![0, 0, 1, 0] : Fin 4 → ℝ)) (Fin.natAdd 6 i) = _
        rw [Fin.append_right]
      rw [hW]
      fin_cases i
      simp [Fin.sum_univ_four, Fin.ext_iff]
  exact (congrArg Finset.card hset).trans (by decide)

/-! ## Receipts -/

#check @MaxCaterpillar.Fiber.WipNormal73z2.normalFormP7_z2
#print MaxCaterpillar.Fiber.WipNormal73z2.P7Form
#print MaxCaterpillar.Fiber.WipNormal73z2.ref73
#print axioms MaxCaterpillar.Fiber.WipNormal73z2.normalFormP7_z2
#print axioms Normal73z2Audit.normalFormP7_z2_lib
#print axioms Normal73z2Audit.normalFormP7_z2_unfolded
#print axioms Normal73z2Audit.normalFormP7_z2_code73
#print axioms Normal73z2Audit.stratum_nonempty
