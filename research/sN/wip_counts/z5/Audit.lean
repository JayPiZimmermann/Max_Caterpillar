import research.sN.wip_counts.z5.Main
import research.sN.wip_counts.coord.P7
import research.sN.wip_counts.normal73z2.Main
import research.sN.wip_counts.sep66.Count

/-! # z5 audit: independent restatement of `z5_component`

Checker file; it declares nothing (only `example`s, `#print`, `#check` and read-only `#eval`
meta commands). Everything is elaborated in the root namespace with fully qualified names, with
no `open Classical` and no package namespace open, so no local declaration can shadow a name of
the statement. Besides `z5.Main` it imports `coord.P7` and the three imports of `coord.R2` (which
has no olean), so the headline is checked in one environment with `p7_component` and
`normalFormP7_z2` (joint importability for the assembly).
-/

set_option autoImplicit false

open BigOperators

/-! ## 1. The target, verbatim, with fully qualified names -/

example (net : MaxCaterpillar.Fiber.ExactFiber 4 7 3)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 5) :
    (ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk net) :
        ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk
        (MaxCaterpillar.Fiber.quotientMk MaxCaterpillar.Fiber.WipPlanar73.ref73) :=
  MaxCaterpillar.Fiber.WipZ5.z5_component net hz

/-! ## 2. Syntactic identity of the stored type with the target elaborated here -/

open Lean Elab Command Term Meta in
#eval show CommandElabM Unit from do
  let stx ← `(term| ∀ (net : MaxCaterpillar.Fiber.ExactFiber 4 7 3)
      (_hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 5),
      (ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk net) :
          ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 7 3)) =
        ConnectedComponents.mk
          (MaxCaterpillar.Fiber.quotientMk MaxCaterpillar.Fiber.WipPlanar73.ref73))
  liftTermElabM do
    let e ← Term.elabTerm stx none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let ci ← getConstInfo ``MaxCaterpillar.Fiber.WipZ5.z5_component
    let same : Bool := e == ci.type
    logInfo m!"AUDIT syntactic: stored type of z5_component alpha-equivalent to the target: {same}; universe parameters: {ci.levelParams}; has mvars: {e.hasMVar}"

/-! ## 3. Provenance of every constant reachable from the statement

Breadth-first over the statement type, the bodies of project definitions and the constructors
of project inductives (theorem proofs are not entered). A constant from a `z5` module other
than the headline itself would be a local redefinition. -/

open Lean Elab Command Meta in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let ci ← getConstInfo ``MaxCaterpillar.Fiber.WipZ5.z5_component
  let modOf : Name → Name := fun n =>
    match env.getModuleIdxFor? n with
    | some i => env.allImportedModuleNames[i.toNat]!
    | none => `thisFile
  let isProj : Name → Bool := fun m =>
    m.getRoot == `MaxCaterpillar || m.getRoot == `MaxNN || m.getRoot == `research
  let mut seen : NameSet := {}
  let mut todo : Array Name := ci.type.getUsedConstants
  let mut proj : Array String := #[]
  let mut z5hits : Array Name := #[]
  let mut fuel : Nat := 200000
  while !todo.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let m := modOf n
    if !isProj m then continue
    let some c := env.find? n | continue
    let kind : String := match c with
      | .defnInfo _ => "def"
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "AXIOM"
      | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quot"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "ctor"
      | .recInfo _ => "rec"
    proj := proj.push s!"{n} [{kind}] from {m}"
    if (`research.sN.wip_counts.z5).isPrefixOf m then z5hits := z5hits.push n
    todo := todo ++ c.type.getUsedConstants
    match c with
    | .defnInfo d => todo := todo ++ d.value.getUsedConstants
    | .inductInfo d => todo := todo ++ d.ctors.toArray
    | .ctorInfo d => todo := todo.push d.induct
    | _ => pure ()
  let provText : String := String.intercalate "\n" (proj.qsort (· < ·)).toList
  logInfo m!"AUDIT provenance ({proj.size} project constants, fuel left {fuel}):\n{provText}"
  logInfo m!"AUDIT constants from z5 modules reachable from the statement: {z5hits}"
  let direct := ci.type.getUsedConstants
  let directText : String :=
    String.intercalate "\n" (direct.toList.map fun n => s!"{n} ({modOf n})")
  logInfo m!"AUDIT constants occurring directly in the statement:\n{directText}"
  logInfo m!"AUDIT z5_component defined in module: {modOf ``MaxCaterpillar.Fiber.WipZ5.z5_component}"

/-! ## 4. The statement with project definitions unfolded to library notions -/

/-- Exactness is the explicit two-hidden-layer ReLU formula equal to `max₄` on all of `ℝ⁴`. -/
example (net : MaxCaterpillar.Network 4 7 3) :
    net ∈ MaxCaterpillar.Fiber.ExactSet 4 7 3 ↔ ∀ x : Fin 4 → ℝ,
      (∑ k, net.w₃ k * max 0 ((∑ j, net.W₂ k j * max 0 ((∑ i, net.W₁ j i * x i) + net.b₁ j))
        + net.b₂ k)) + net.b₃ = max (max (x 0) (x 1)) (max (x 2) (x 3)) := by
  show (∀ x, net.eval x = MaxCaterpillar.Maximum 4 x) ↔ _
  refine forall_congr' fun x => ?_
  rw [MaxCaterpillar.Frontier.Maximum_four x]
  exact Iff.rfl

example : MaxCaterpillar.Fiber.ExactFiber 4 7 3 =
    {net : MaxCaterpillar.Network 4 7 3 // net ∈ MaxCaterpillar.Fiber.ExactSet 4 7 3} := rfl

/-- The quotient is by the equivalence closure of the four symmetry steps. -/
example : MaxCaterpillar.Fiber.SymmetryQuotient 4 7 3 =
    Quotient (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3) := rfl

example : (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3).r =
    EqvGen (@MaxCaterpillar.Fiber.SymmetryStep 4 7 3 _) := rfl

example : (@MaxCaterpillar.Fiber.quotientMk 4 7 3 _) =
    Quotient.mk (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3) := rfl

/-- Quotient topology of the subspace topology of the product topology on the six arrays. -/
example : (inferInstance : TopologicalSpace (MaxCaterpillar.Fiber.SymmetryQuotient 4 7 3)) =
    TopologicalSpace.coinduced (Quotient.mk (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3))
      (TopologicalSpace.induced
        (Subtype.val : MaxCaterpillar.Fiber.ExactFiber 4 7 3 → MaxCaterpillar.Network 4 7 3)
        (TopologicalSpace.induced (MaxCaterpillar.Fiber.networkEquivParameters 4 7 3)
          (inferInstance : TopologicalSpace ((Fin 7 → Fin 4 → ℝ) × (Fin 7 → ℝ) ×
            (Fin 3 → Fin 7 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ)))) := rfl

/-- `ConnectedComponents.mk` equality is membership in the connected component. -/
example (net : MaxCaterpillar.Fiber.ExactFiber 4 7 3)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 5) :
    MaxCaterpillar.Fiber.quotientMk net ∈
      connectedComponent (MaxCaterpillar.Fiber.quotientMk MaxCaterpillar.Fiber.WipPlanar73.ref73) :=
  ConnectedComponents.coe_eq_coe'.mp (MaxCaterpillar.Fiber.WipZ5.z5_component net hz)

/-- The reference point: `maxFourNet` with one appended zero first neuron, zero biases. -/
example : MaxCaterpillar.Fiber.WipPlanar73.ref73.val =
    MaxCaterpillar.Network.padFirst 1 MaxCaterpillar.Frontier.maxFourNet := rfl

example : MaxCaterpillar.Fiber.WipPlanar73.ref73.val.W₁ =
    ![![1, -1, 0, 0], ![0, 0, 1, -1], ![0, 1, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1],
      ![0, 0, 0, -1], ![0, 0, 0, 0]] := by
  funext j i; fin_cases j <;> fin_cases i <;> rfl

example : MaxCaterpillar.Fiber.WipPlanar73.ref73.val.W₂ =
    ![![0, 1, 0, 0, 1, -1, 0], ![0, -1, 0, 0, -1, 1, 0], ![1, -1, 1, -1, -1, 1, 0]] := by
  funext k j; fin_cases k <;> fin_cases j <;> rfl

example : MaxCaterpillar.Fiber.WipPlanar73.ref73.val.w₃ = ![1, -1, 1] := rfl

example : MaxCaterpillar.Fiber.WipPlanar73.ref73.val.b₁ = 0 ∧
    MaxCaterpillar.Fiber.WipPlanar73.ref73.val.b₂ = 0 ∧
    MaxCaterpillar.Fiber.WipPlanar73.ref73.val.b₃ = 0 :=
  ⟨by funext j; fin_cases j <;> rfl, rfl, rfl⟩

/-- The same reference point as the coordinator's modules. -/
example : MaxCaterpillar.Fiber.WipNormal73z2.ref73 = MaxCaterpillar.Fiber.WipPlanar73.ref73 := rfl
example : MaxCaterpillar.Fiber.WipCode73.ref73 = MaxCaterpillar.Fiber.WipPlanar73.ref73 := rfl

/-! ## 5. Definitions as stored in the environment, the elaborated type, and axioms -/

#print MaxCaterpillar.Fiber.SymmetryStep
#print MaxCaterpillar.Fiber.scaleFirst
#print MaxCaterpillar.Fiber.scaleSecond
#print MaxCaterpillar.Fiber.permuteHidden
#print MaxCaterpillar.Fiber.permuteInputs
#print MaxCaterpillar.Network.eval
#print MaxCaterpillar.Maximum
#print MaxCaterpillar.Fiber.ExactSet
#print MaxCaterpillar.Frontier.maxFourNet
#print MaxCaterpillar.Network.padFirst

set_option pp.fullNames true in
set_option pp.explicit true in
#check @MaxCaterpillar.Fiber.WipZ5.z5_component

#check @MaxCaterpillar.Fiber.WipCoord.p7_component
#check @MaxCaterpillar.Fiber.WipNormal73z2.normalFormP7_z2

#print axioms MaxCaterpillar.Fiber.WipZ5.z5_component
