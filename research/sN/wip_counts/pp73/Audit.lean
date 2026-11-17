import research.sN.wip_counts.pp73.Main
import research.sN.wip_counts.z5.Main
import research.sN.wip_counts.coord.R2

/-! # pp73 audit: independent restatement of `pp73`

Checker file. Besides `example`s, `#print`, `#check` and read-only `#eval` meta commands it
declares only theorems in the namespace `PP73Audit` (restatements proved by the package theorem
itself, and an independent nonvacuity proof). Everything is elaborated outside the package
namespace with fully qualified project names, so no package-local declaration can shadow a name
of the statement. Besides `pp73.Main` it imports `z5.Main` and `coord.R2` (the `z = 5` and
`z = 2` headlines of the (7,3) count), as a joint-importability check for the assembly.
-/

set_option autoImplicit false

open BigOperators

/-! ## 1. The target, verbatim, with fully qualified names -/

example (net : MaxCaterpillar.Fiber.ExactFiber 4 7 3)
    (h : MaxCaterpillar.Fiber.WipPP73.CForm net.val) :
    (ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk net) :
        ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk
        (MaxCaterpillar.Fiber.quotientMk MaxCaterpillar.Fiber.WipPlanar73.ref73) :=
  MaxCaterpillar.Fiber.WipPP73.pp73 net h

/-! ## 2. Stored type of `pp73` and stored body of `CForm` versus fresh elaborations

Observed (2026-11-12): the stored type of `pp73` is alpha-equivalent to the target. The stored
body of `CForm` is definitionally equal to the fully qualified interface body; syntactically it
differs only in the four occurrences of the instance proof of `NeZero (3 + 1)` (for the literals
`x 0, …, x 3`), which Lean abstracted into the auxiliary theorem `CForm.proof_1` (proof
irrelevance). -/

open Lean Elab Command Term Meta in
#eval show CommandElabM Unit from do
  let stx ← `(term| ∀ (net : MaxCaterpillar.Fiber.ExactFiber 4 7 3)
      (_h : MaxCaterpillar.Fiber.WipPP73.CForm net.val),
      (ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk net) :
          ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 7 3)) =
        ConnectedComponents.mk
          (MaxCaterpillar.Fiber.quotientMk MaxCaterpillar.Fiber.WipPlanar73.ref73))
  let body ← `(term| fun (net : MaxCaterpillar.Network 4 7 3) =>
      MaxCaterpillar.Network.HasZeroBiases net ∧ ∃ (c : Fin 3) (j0 k0 : Fin 7) (ca cb μ : ℝ),
        0 < ca ∧ 0 < cb ∧ 0 < μ ∧
        net.W₁ j0 = ![ca, -ca, 0, 0] ∧ net.W₁ k0 = ![0, 0, cb, -cb] ∧ net.w₃ c * μ = 1 ∧
        ∀ x : Fin 4 → ℝ, (∑ j, net.W₂ c j * MaxCaterpillar.relu (∑ i, net.W₁ j i * x i)) =
          μ * (max (x 0) (x 1) - max (x 2) (x 3)))
  liftTermElabM do
    let e ← Term.elabTerm stx none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let ci ← getConstInfo ``MaxCaterpillar.Fiber.WipPP73.pp73
    let same : Bool := e == ci.type
    let dfq ← isDefEq e ci.type
    let isThm : Bool := match ci with
      | .thmInfo _ => true
      | _ => false
    logInfo m!"AUDIT pp73 type: alpha-equivalent to the target: {same}; defeq: {dfq}; universe parameters: {ci.levelParams}; has mvars: {e.hasMVar}; kind theorem: {isThm}"
    let b ← Term.elabTerm body none
    Term.synthesizeSyntheticMVarsNoPostponing
    let b ← instantiateMVars b
    let cf ← getConstInfo ``MaxCaterpillar.Fiber.WipPP73.CForm
    let v := cf.value!
    let sameB : Bool := b == v
    let dfqB ← isDefEq b v
    let isDef : Bool := match cf with
      | .defnInfo _ => true
      | _ => false
    -- structural comparison: every pair of maximal differing subterms
    let mut stack : Array (Expr × Expr) := #[(b, v)]
    let mut diffs : Array MessageData := #[]
    let mut fuel : Nat := 100000
    while !stack.isEmpty && fuel > 0 && diffs.size < 20 do
      fuel := fuel - 1
      let (x, y) := stack.back
      stack := stack.pop
      if x == y then continue
      match x, y with
      | .app f1 a1, .app f2 a2 => stack := (stack.push (a1, a2)).push (f1, f2)
      | .lam _ t1 b1 _, .lam _ t2 b2 _ => stack := (stack.push (b1, b2)).push (t1, t2)
      | .forallE _ t1 b1 _, .forallE _ t2 b2 _ => stack := (stack.push (b1, b2)).push (t1, t2)
      | .mdata _ e1, _ => stack := stack.push (e1, y)
      | _, .mdata _ e2 => stack := stack.push (x, e2)
      | _, _ => diffs := diffs.push m!"[fresh: {x} | stored: {y}]"
    logInfo m!"AUDIT CForm: stored body alpha-equivalent to the fully qualified interface body: {sameB}; defeq: {dfqB}; kind def: {isDef}; universe parameters: {cf.levelParams}; type: {cf.type}; differing subterm pairs ({diffs.size}, fuel left {fuel}): {diffs}"

/-! ## 3. `CForm` is the shared interface

(a) The interface text verbatim, elaborated in the root namespace under the prescribed `open`
(the package namespace is not open, so no package declaration is in scope).
(b) The same with `Network.HasZeroBiases` and `relu` unfolded to library notions. -/

section Interface

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber

example (net : Network 4 7 3) : MaxCaterpillar.Fiber.WipPP73.CForm net ↔
    (net.HasZeroBiases ∧ ∃ (c : Fin 3) (j0 k0 : Fin 7) (ca cb μ : ℝ), 0 < ca ∧ 0 < cb ∧ 0 < μ ∧
    net.W₁ j0 = ![ca, -ca, 0, 0] ∧ net.W₁ k0 = ![0, 0, cb, -cb] ∧ net.w₃ c * μ = 1 ∧
    ∀ x : Fin 4 → ℝ, (∑ j, net.W₂ c j * relu (∑ i, net.W₁ j i * x i)) =
      μ * (max (x 0) (x 1) - max (x 2) (x 3))) := Iff.rfl

end Interface

example (net : MaxCaterpillar.Network 4 7 3) : MaxCaterpillar.Fiber.WipPP73.CForm net ↔
    ((net.b₁ = 0 ∧ net.b₂ = 0 ∧ net.b₃ = 0) ∧
      ∃ (c : Fin 3) (j0 k0 : Fin 7) (ca cb μ : ℝ), 0 < ca ∧ 0 < cb ∧ 0 < μ ∧
        net.W₁ j0 = ![ca, -ca, 0, 0] ∧ net.W₁ k0 = ![0, 0, cb, -cb] ∧ net.w₃ c * μ = 1 ∧
        ∀ x : Fin 4 → ℝ, (∑ j, net.W₂ c j * max 0 (∑ i, net.W₁ j i * x i)) =
          μ * (max (x 0) (x 1) - max (x 2) (x 3))) := Iff.rfl

/-! ## 4. The library notions in the statement -/

example (t : ℝ) : MaxCaterpillar.relu t = max 0 t := rfl

example (net : MaxCaterpillar.Network 4 7 3) (x : Fin 4 → ℝ) :
    net.eval x =
      (∑ k, net.w₃ k * max 0
        ((∑ j, net.W₂ k j * max 0 ((∑ i, net.W₁ j i * x i) + net.b₁ j)) + net.b₂ k)) +
        net.b₃ := rfl

example (x : Fin 4 → ℝ) : MaxCaterpillar.Maximum 4 x = max (max (x 0) (x 1)) (max (x 2) (x 3)) :=
  MaxCaterpillar.Frontier.Maximum_four x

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
    {n : MaxCaterpillar.Network 4 7 3 //
      ∀ x : Fin 4 → ℝ, n.eval x = MaxCaterpillar.Maximum 4 x} := rfl

/-- The quotient is by the equivalence closure of the four symmetry steps. -/
example : MaxCaterpillar.Fiber.SymmetryQuotient 4 7 3 =
    Quotient (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3) := rfl

example : (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3).r =
    EqvGen (@MaxCaterpillar.Fiber.SymmetryStep 4 7 3 _) := rfl

example (net : MaxCaterpillar.Fiber.ExactFiber 4 7 3) :
    MaxCaterpillar.Fiber.quotientMk net =
      Quotient.mk (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3) net := rfl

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
    (h : MaxCaterpillar.Fiber.WipPP73.CForm net.val) :
    MaxCaterpillar.Fiber.quotientMk net ∈
      connectedComponent (MaxCaterpillar.Fiber.quotientMk MaxCaterpillar.Fiber.WipPlanar73.ref73) :=
  ConnectedComponents.coe_eq_coe'.mp (MaxCaterpillar.Fiber.WipPP73.pp73 net h)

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

/-- The same reference point as the consumers' modules. -/
example : MaxCaterpillar.Fiber.WipNormal73z2.ref73 = MaxCaterpillar.Fiber.WipPlanar73.ref73 := rfl
example : MaxCaterpillar.Fiber.WipCode73.ref73 = MaxCaterpillar.Fiber.WipPlanar73.ref73 := rfl

/-! ## 5. The headline with every project definition unfolded

The fiber is the subtype of networks whose explicit formula equals `Maximum 4` everywhere, the
hypothesis is the body of `CForm` with `HasZeroBiases` and `relu` unfolded, the quotient is
`Quotient (symmetrySetoid 4 7 3)` with its topology written out, and the reference point is the
padded `maxFourNet`. Proved by the package theorem, so it type-checks only if `pp73` states
definitionally this. -/

theorem PP73Audit.pp73_unfolded
    (net : {n : MaxCaterpillar.Network 4 7 3 // ∀ x : Fin 4 → ℝ,
      (∑ k, n.w₃ k * max 0 ((∑ j, n.W₂ k j * max 0 ((∑ i, n.W₁ j i * x i) + n.b₁ j))
        + n.b₂ k)) + n.b₃ = MaxCaterpillar.Maximum 4 x})
    (h : (net.val.b₁ = 0 ∧ net.val.b₂ = 0 ∧ net.val.b₃ = 0) ∧
      ∃ (c : Fin 3) (j0 k0 : Fin 7) (ca cb μ : ℝ), 0 < ca ∧ 0 < cb ∧ 0 < μ ∧
        net.val.W₁ j0 = ![ca, -ca, 0, 0] ∧ net.val.W₁ k0 = ![0, 0, cb, -cb] ∧
        net.val.w₃ c * μ = 1 ∧
        ∀ x : Fin 4 → ℝ, (∑ j, net.val.W₂ c j * max 0 (∑ i, net.val.W₁ j i * x i)) =
          μ * (max (x 0) (x 1) - max (x 2) (x 3))) :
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
              (MaxCaterpillar.Frontier.maxFourNet_eval x)⟩) :=
  MaxCaterpillar.Fiber.WipPP73.pp73 net h

/-! ## 6. Nonvacuity (independent of the package): the reference network is in `CForm` -/

theorem PP73Audit.ref73_CForm :
    MaxCaterpillar.Fiber.WipPP73.CForm MaxCaterpillar.Fiber.WipPlanar73.ref73.val := by
  show MaxCaterpillar.Fiber.WipPP73.CForm
    (MaxCaterpillar.Network.padFirst 1 MaxCaterpillar.Frontier.maxFourNet)
  have hb1 : (MaxCaterpillar.Network.padFirst 1 MaxCaterpillar.Frontier.maxFourNet).b₁ = 0 := by
    funext j; fin_cases j <;> rfl
  have r : ∀ (j : Fin 7) (a b c d : ℝ),
      (MaxCaterpillar.Network.padFirst 1 MaxCaterpillar.Frontier.maxFourNet).W₁ j =
        ![a, b, c, d] → ∀ x : Fin 4 → ℝ,
      (∑ i, (MaxCaterpillar.Network.padFirst 1 MaxCaterpillar.Frontier.maxFourNet).W₁ j i * x i) =
        a * x 0 + b * x 1 + c * x 2 + d * x 3 := by
    intro j a b c d hj x
    rw [hj, Fin.sum_univ_four]
    rfl
  have r0 : (MaxCaterpillar.Network.padFirst 1 MaxCaterpillar.Frontier.maxFourNet).W₁ 0 =
      ![1, -1, 0, 0] := by funext i; fin_cases i <;> rfl
  have r1 : (MaxCaterpillar.Network.padFirst 1 MaxCaterpillar.Frontier.maxFourNet).W₁ 1 =
      ![0, 0, 1, -1] := by funext i; fin_cases i <;> rfl
  have r2 : (MaxCaterpillar.Network.padFirst 1 MaxCaterpillar.Frontier.maxFourNet).W₁ 2 =
      ![0, 1, 0, 0] := by funext i; fin_cases i <;> rfl
  have r3 : (MaxCaterpillar.Network.padFirst 1 MaxCaterpillar.Frontier.maxFourNet).W₁ 3 =
      ![0, -1, 0, 0] := by funext i; fin_cases i <;> rfl
  have r4 : (MaxCaterpillar.Network.padFirst 1 MaxCaterpillar.Frontier.maxFourNet).W₁ 4 =
      ![0, 0, 0, 1] := by funext i; fin_cases i <;> rfl
  have r5 : (MaxCaterpillar.Network.padFirst 1 MaxCaterpillar.Frontier.maxFourNet).W₁ 5 =
      ![0, 0, 0, -1] := by funext i; fin_cases i <;> rfl
  have r6 : (MaxCaterpillar.Network.padFirst 1 MaxCaterpillar.Frontier.maxFourNet).W₁ 6 =
      ![0, 0, 0, 0] := by funext i; fin_cases i <;> rfl
  refine ⟨⟨hb1, rfl, rfl⟩, 2, 0, 1, 1, 1, 1, one_pos, one_pos, one_pos, r0, r1, ?_, ?_⟩
  · show (1 : ℝ) * 1 = 1
    exact mul_one 1
  · intro x
    rw [Fin.sum_univ_seven, r 0 _ _ _ _ r0 x, r 1 _ _ _ _ r1 x, r 2 _ _ _ _ r2 x,
      r 3 _ _ _ _ r3 x, r 4 _ _ _ _ r4 x, r 5 _ _ _ _ r5 x, r 6 _ _ _ _ r6 x]
    show (1 : ℝ) * MaxCaterpillar.relu (1 * x 0 + -1 * x 1 + 0 * x 2 + 0 * x 3) +
        -1 * MaxCaterpillar.relu (0 * x 0 + 0 * x 1 + 1 * x 2 + -1 * x 3) +
        1 * MaxCaterpillar.relu (0 * x 0 + 1 * x 1 + 0 * x 2 + 0 * x 3) +
        -1 * MaxCaterpillar.relu (0 * x 0 + -1 * x 1 + 0 * x 2 + 0 * x 3) +
        -1 * MaxCaterpillar.relu (0 * x 0 + 0 * x 1 + 0 * x 2 + 1 * x 3) +
        1 * MaxCaterpillar.relu (0 * x 0 + 0 * x 1 + 0 * x 2 + -1 * x 3) +
        0 * MaxCaterpillar.relu (0 * x 0 + 0 * x 1 + 0 * x 2 + 0 * x 3) =
      1 * (max (x 0) (x 1) - max (x 2) (x 3))
    have e0 : 1 * x 0 + -1 * x 1 + 0 * x 2 + 0 * x 3 = x 0 - x 1 := by ring
    have e1 : 0 * x 0 + 0 * x 1 + 1 * x 2 + -1 * x 3 = x 2 - x 3 := by ring
    have e2 : 0 * x 0 + 1 * x 1 + 0 * x 2 + 0 * x 3 = x 1 := by ring
    have e3 : 0 * x 0 + -1 * x 1 + 0 * x 2 + 0 * x 3 = -x 1 := by ring
    have e4 : 0 * x 0 + 0 * x 1 + 0 * x 2 + 1 * x 3 = x 3 := by ring
    have e5 : 0 * x 0 + 0 * x 1 + 0 * x 2 + -1 * x 3 = -x 3 := by ring
    rw [e0, e1, e2, e3, e4, e5, max_comm (x 0) (x 1), max_comm (x 2) (x 3)]
    have h1 := MaxCaterpillar.Frontier.relu_sub_relu_neg (x 1)
    have h3 := MaxCaterpillar.Frontier.relu_sub_relu_neg (x 3)
    have m1 := MaxCaterpillar.Frontier.relu_sub_add (x 1) (x 0)
    have m2 := MaxCaterpillar.Frontier.relu_sub_add (x 3) (x 2)
    linear_combination h1 - h3 + m1 - m2

/-! ## 7. Provenance of every constant reachable from the statement

Breadth-first over the statement type, the bodies of project definitions and the constructors
of project inductives (theorem proofs are not entered). The only constant from a `pp73` module
should be the interface copy `CForm`. -/

open Lean Elab Command Meta in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let ci ← getConstInfo ``MaxCaterpillar.Fiber.WipPP73.pp73
  let modOf : Name → Name := fun n =>
    match env.getModuleIdxFor? n with
    | some i => env.allImportedModuleNames[i.toNat]!
    | none => `thisFile
  let isProj : Name → Bool := fun m =>
    m.getRoot == `MaxCaterpillar || m.getRoot == `MaxNN || m.getRoot == `research
  let mut seen : NameSet := {}
  let mut todo : Array Name := ci.type.getUsedConstants
  let mut proj : Array String := #[]
  let mut pphits : Array Name := #[]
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
    if (`research.sN.wip_counts.pp73).isPrefixOf m then pphits := pphits.push n
    todo := todo ++ c.type.getUsedConstants
    match c with
    | .defnInfo d => todo := todo ++ d.value.getUsedConstants
    | .inductInfo d => todo := todo ++ d.ctors.toArray
    | .ctorInfo d => todo := todo.push d.induct
    | _ => pure ()
  let provText : String := String.intercalate "\n" (proj.qsort (· < ·)).toList
  logInfo m!"AUDIT provenance ({proj.size} project constants, fuel left {fuel}):\n{provText}"
  logInfo m!"AUDIT constants from pp73 modules reachable from the statement: {pphits}"
  let direct := ci.type.getUsedConstants
  let directText : String :=
    String.intercalate "\n" (direct.toList.map fun n => s!"{n} ({modOf n})")
  logInfo m!"AUDIT constants occurring directly in the statement:\n{directText}"
  logInfo m!"AUDIT pp73 defined in module: {modOf ``MaxCaterpillar.Fiber.WipPP73.pp73}; CForm defined in module: {modOf ``MaxCaterpillar.Fiber.WipPP73.CForm}"

/-! ## 8. Local declarations of the package, and name collisions with the opened namespaces

Every non-internal constant of a `pp73` module, with its kind; a constant
`MaxCaterpillar.Fiber.WipPP73.s` is reported as a collision if `s` also exists in the root
namespace or under `MaxCaterpillar`, `MaxCaterpillar.Frontier` or `MaxCaterpillar.Fiber`. -/

open Lean Elab Command Meta in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let modOf : Name → Name := fun n =>
    match env.getModuleIdxFor? n with
    | some i => env.allImportedModuleNames[i.toNat]!
    | none => `thisFile
  let mods := env.header.moduleNames
  let pre : Name := `MaxCaterpillar.Fiber.WipPP73
  let bases : List Name := [Name.anonymous, `MaxCaterpillar, `MaxCaterpillar.Frontier,
    `MaxCaterpillar.Fiber]
  let mut nondefs : Array String := #[]
  let mut ncount : Nat := 0
  let mut outside : Array Name := #[]
  let mut collisions : Array String := #[]
  let mut ppmods : Array Name := #[]
  for i in [:mods.size] do
    let m := mods[i]!
    if !(`research.sN.wip_counts.pp73).isPrefixOf m then continue
    ppmods := ppmods.push m
    let md := env.header.moduleData[i]!
    for n in md.constNames do
      if n.isInternal then continue
      ncount := ncount + 1
      if !pre.isPrefixOf n then outside := outside.push n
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
      if kind != "theorem" then nondefs := nondefs.push s!"{n} [{kind}] ({m})"
      let s := n.replacePrefix pre Name.anonymous
      for base in bases do
        let cand := Name.append base s
        if cand != n && env.contains cand then
          collisions := collisions.push s!"{n} ~ {cand} [{kind}] ({modOf cand})"
  let nondefText : String := String.intercalate "\n" (nondefs.qsort (· < ·)).toList
  let collText : String := String.intercalate "\n" collisions.toList
  logInfo m!"AUDIT pp73 modules imported here: {ppmods}"
  logInfo m!"AUDIT pp73 non-internal constants: {ncount}; outside the package namespace: {outside}"
  logInfo m!"AUDIT pp73 non-theorem constants:\n{nondefText}"
  logInfo m!"AUDIT pp73 name collisions with opened namespaces ({collisions.size}):\n{collText}"

/-! ## 9. Receipts -/

set_option pp.fullNames true in
#print MaxCaterpillar.Fiber.WipPP73.CForm
set_option pp.explicit true in
#check @MaxCaterpillar.Fiber.WipPP73.CForm.proof_1
#print MaxCaterpillar.Fiber.WipPlanar73.ref73
#print MaxCaterpillar.Network.HasZeroBiases
#print MaxCaterpillar.Fiber.SymmetryStep

set_option pp.fullNames true in
set_option pp.explicit true in
#check @MaxCaterpillar.Fiber.WipPP73.pp73

#check @MaxCaterpillar.Fiber.WipZ5.z5_component
#check @MaxCaterpillar.Fiber.WipCoord.z2_component

#print axioms MaxCaterpillar.Fiber.WipPP73.pp73
#print axioms PP73Audit.pp73_unfolded
#print axioms PP73Audit.ref73_CForm
