import research.sN.tr_two_layers.F_Main

/-! # Final independent audit of the assembled TR theorem (imported by nobody)

Checks, against a dependency-ordered rebuild of every relay module from source:

* the stored types of `MaxCaterpillar.TR.tr_net` and `MaxCaterpillar.TR.shallow_identity` are
  alpha-equivalent to independently elaborated copies of the targets, written with fully qualified
  constants, and the same copies are inhabited by the theorems (`example`s);
* the model definitions the statements use (`relu`, `Network`, `Network.eval`,
  `Network.HasRationalWeights`, `Network.HasZeroBiases`, `Maximum`, `firstWidth`) live in
  `MaxCaterpillar.Definitions`, the TR definitions (`trSecondWidth`, `Fd`, `shallowSum`,
  `chainSource`, `source`, `Jset`, `coframe`, `laterMasked`) live in the shared `Defs`, and each
  stored body is the source text (`rfl` restatements);
* `Maximum N x` is the largest coordinate; `trSecondWidth N` is the paper's
  `2 + ∑_{r=1}^{N−1} (r−1)! (4^r − 3^r)` for every `N`; Table 1 of the paper;
* no constant of the non-Mathlib import closure is an axiom, an opaque constant, unsafe,
  `implemented_by` or `extern`, or contains `sorryAx`, apart from the unsafe code-generator
  auxiliaries with internal names (`…._spec_N`, `…._elambda_N`) that the compiler stores as unsafe
  axioms and that no safe declaration can mention;
* the transitive axioms of both theorems are `propext`, `Classical.choice`, `Quot.sound`.
-/

open BigOperators

open Lean Elab Command Meta in
/-- `#final_assert_type n : T` fails unless the stored type of `n` is alpha-equivalent to `T`. -/
elab "#final_assert_type " n:ident " : " t:term : command => do
  let env ← getEnv
  let some ci := env.find? n.getId | throwError "missing declaration {n.getId}"
  liftTermElabM do
    let e ← Term.elabTerm t none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar then throwError "expected type still has metavariables: {e}"
    unless e == ci.type do
      throwError "type mismatch for {n.getId}:\nstored   {ci.type}\nexpected {e}"
    logInfo m!"{n.getId}: stored type is alpha-equivalent to the expected type{indentExpr e}"

open Lean Elab Command in
/-- `#final_assert_module n in M` fails unless the declaration `n` was declared in module `M`. -/
elab "#final_assert_module " n:ident " in " m:ident : command => do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? n.getId | throwError "{n.getId} is not imported"
  let mod := env.header.moduleNames[idx.toNat]!
  unless mod == m.getId do throwError "{n.getId} is declared in {mod}, not in {m.getId}"
  logInfo m!"{n.getId} is declared in {mod}"

open Lean Elab Command in
/-- `#final_assert_axioms n` fails unless every axiom `n` depends on is `propext`,
`Classical.choice` or `Quot.sound`. -/
elab "#final_assert_axioms " n:ident : command => do
  let env ← getEnv
  unless env.contains n.getId do throwError "missing declaration {n.getId}"
  let (_, s) := ((CollectAxioms.collect n.getId).run env).run {}
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := s.axioms.filter fun a => !allowed.contains a
  unless bad.isEmpty do throwError "{n.getId} depends on non-standard axioms {bad.toList}"
  logInfo m!"{n.getId} depends only on {s.axioms.toList}"

open Lean Elab Command in
/-- `#final_scan_closure` inspects every imported constant declared in a module whose root is
`research`, `MaxNN` or `MaxCaterpillar` and fails on an axiom, an opaque constant, an unsafe
constant, an `implemented_by` or `extern` attribute, or a type or value containing `sorryAx`. -/
elab "#final_scan_closure" : command => do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut bad : Array String := #[]
  let mut count := 0
  let mut aux := 0
  let mut seen : NameSet := {}
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := mods[idx.toNat]!
    let root := mod.getRoot
    unless root == `research || root == `MaxNN || root == `MaxCaterpillar do continue
    count := count + 1
    seen := seen.insert mod
    -- Code-generator auxiliaries (unsafe constants with an internal name such as
    -- `List.foldrTR._at.MaxCaterpillar.TR.Jset._spec_7`, `…._elambda_5`, `…._cstage2`) are
    -- counted, not failed: the old compiler stores them as unsafe axioms, and the kernel forbids
    -- every safe declaration from mentioning an unsafe constant.
    let isCodegenAux := ci.isUnsafe && n.isInternal
    if isCodegenAux then aux := aux + 1
    match ci with
    | .axiomInfo _ => unless isCodegenAux do bad := bad.push s!"axiom {n} ({mod})"
    | .opaqueInfo _ => bad := bad.push s!"opaque {n} ({mod})"
    | _ => pure ()
    if ci.isUnsafe && !isCodegenAux then bad := bad.push s!"unsafe {n} ({mod})"
    if (Compiler.implementedByAttr.getParam? env n).isSome then
      bad := bad.push s!"implemented_by {n} ({mod})"
    if isExtern env n then bad := bad.push s!"extern {n} ({mod})"
    if ci.type.hasSorry || (ci.value?.map Expr.hasSorry).getD false then
      bad := bad.push s!"sorryAx in {n} ({mod})"
  unless bad.isEmpty do throwError "closure scan failed:\n{String.intercalate "\n" bad.toList}"
  logInfo m!"closure scan: {count} constants in {seen.size} non-Mathlib modules, of which {aux} are unsafe code-generator auxiliaries with internal names; otherwise no axiom, opaque, unsafe, implemented_by, extern or sorryAx"

/-! ## 1. The two headline statements, verbatim -/

#final_assert_type MaxCaterpillar.TR.tr_net :
  ∀ (N : ℕ) [NeZero N],
    ∃ net : MaxCaterpillar.Network N (MaxCaterpillar.firstWidth N) (MaxCaterpillar.TR.trSecondWidth N),
      (∀ x, net.eval x = MaxCaterpillar.Maximum N x) ∧ net.HasRationalWeights ∧ net.HasZeroBiases

#final_assert_type MaxCaterpillar.TR.shallow_identity :
  ∀ (m : ℕ) (x : Fin (m + 1) → ℝ), MaxCaterpillar.TR.Fd m x = MaxCaterpillar.TR.shallowSum m x

example (N : ℕ) [NeZero N] :
    ∃ net : MaxCaterpillar.Network N (MaxCaterpillar.firstWidth N) (MaxCaterpillar.TR.trSecondWidth N),
      (∀ x, net.eval x = MaxCaterpillar.Maximum N x) ∧ net.HasRationalWeights ∧ net.HasZeroBiases :=
  MaxCaterpillar.TR.tr_net N

example (m : ℕ) (x : Fin (m + 1) → ℝ) : MaxCaterpillar.TR.Fd m x = MaxCaterpillar.TR.shallowSum m x :=
  MaxCaterpillar.TR.shallow_identity m x

/-- Nonvacuity: the instance argument is found for concrete arities. -/
example : ∃ net : MaxCaterpillar.Network 5 (MaxCaterpillar.firstWidth 5)
      (MaxCaterpillar.TR.trSecondWidth 5),
    (∀ x, net.eval x = MaxCaterpillar.Maximum 5 x) ∧ net.HasRationalWeights ∧ net.HasZeroBiases :=
  MaxCaterpillar.TR.tr_net 5

#check @MaxCaterpillar.TR.tr_net
#check @MaxCaterpillar.TR.shallow_identity

/-! ## 2. Where the constants live -/

#final_assert_module MaxCaterpillar.TR.tr_net in research.sN.tr_two_layers.F_Main
#final_assert_module MaxCaterpillar.TR.shallow_identity in research.sN.tr_two_layers.F_Shallow
#final_assert_module MaxCaterpillar.relu in MaxCaterpillar.Definitions
#final_assert_module MaxCaterpillar.Network in MaxCaterpillar.Definitions
#final_assert_module MaxCaterpillar.Network.eval in MaxCaterpillar.Definitions
#final_assert_module MaxCaterpillar.Network.HasRationalWeights in MaxCaterpillar.Definitions
#final_assert_module MaxCaterpillar.Network.HasZeroBiases in MaxCaterpillar.Definitions
#final_assert_module MaxCaterpillar.Maximum in MaxCaterpillar.Definitions
#final_assert_module MaxCaterpillar.firstWidth in MaxCaterpillar.Definitions
#final_assert_module MaxCaterpillar.TR.trSecondWidth in research.sN.tr_two_layers.Defs
#final_assert_module MaxCaterpillar.TR.Fd in research.sN.tr_two_layers.Defs
#final_assert_module MaxCaterpillar.TR.shallowSum in research.sN.tr_two_layers.Defs
#final_assert_module MaxCaterpillar.TR.chainSource in research.sN.tr_two_layers.Defs
#final_assert_module MaxCaterpillar.TR.source in research.sN.tr_two_layers.Defs
#final_assert_module MaxCaterpillar.TR.Jset in research.sN.tr_two_layers.Defs
#final_assert_module MaxCaterpillar.TR.coframe in research.sN.tr_two_layers.Defs
#final_assert_module MaxCaterpillar.TR.laterMasked in research.sN.tr_two_layers.Defs

/-! ## 3. The model, restated from `MaxCaterpillar/Definitions.lean` -/

namespace MaxCaterpillar.TR.AuditFinal

open MaxCaterpillar

-- The network has exactly the six parameter arrays of `Definitions.lean`.
#final_assert_type MaxCaterpillar.Network.mk :
  ∀ {N h₁ h₂ : ℕ}, (Fin h₁ → Fin N → ℝ) → (Fin h₁ → ℝ) → (Fin h₂ → Fin h₁ → ℝ) →
    (Fin h₂ → ℝ) → (Fin h₂ → ℝ) → ℝ → MaxCaterpillar.Network N h₁ h₂

example (t : ℝ) : relu t = max 0 t := rfl

example {N h₁ h₂ : ℕ} (net : Network N h₁ h₂) (x : Point N) :
    net.eval x = (∑ k, net.w₃ k * relu
      ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) + net.b₂ k)) + net.b₃ :=
  rfl

example {N h₁ h₂ : ℕ} (net : Network N h₁ h₂) :
    net.HasRationalWeights = ((∀ j i, ∃ q : ℚ, (q : ℝ) = net.W₁ j i) ∧
      (∀ k j, ∃ q : ℚ, (q : ℝ) = net.W₂ k j) ∧ ∀ k, ∃ q : ℚ, (q : ℝ) = net.w₃ k) :=
  rfl

example {N h₁ h₂ : ℕ} (net : Network N h₁ h₂) :
    net.HasZeroBiases = (net.b₁ = 0 ∧ net.b₂ = 0 ∧ net.b₃ = 0) :=
  rfl

example (N : ℕ) [NeZero N] (x : Point N) :
    Maximum N x = Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩, Finset.mem_univ _⟩ x :=
  rfl

/-- `Maximum N x` is the largest coordinate of `x`. -/
example (N : ℕ) [NeZero N] (x : Point N) :
    (∀ i, x i ≤ Maximum N x) ∧ ∃ i, Maximum N x = x i := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold Maximum
    exact Finset.le_sup' x (Finset.mem_univ i)
  · unfold Maximum
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
      ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩, Finset.mem_univ _⟩ x
    exact ⟨i, hi⟩

example (N : ℕ) : firstWidth N = N.choose 2 + N + 1 := rfl

/-! ## 4. The TR definitions, restated from `Defs.lean` -/

example (N : ℕ) : trSecondWidth N =
    2 + ∑ m in Finset.range (N - 1), Nat.factorial m * (4 ^ (m + 1) - 3 ^ (m + 1)) := rfl

/-- The second width in the paper's form (1.3), `2 + ∑_{r=1}^{N−1} (r−1)! (4^r − 3^r)`. -/
theorem trSecondWidth_eq_paper (N : ℕ) :
    trSecondWidth N = 2 + ∑ r in Finset.Icc 1 (N - 1), Nat.factorial (r - 1) * (4 ^ r - 3 ^ r) := by
  unfold trSecondWidth
  congr 1
  rcases N with _ | n
  · simp
  · rw [Nat.succ_sub_one, ← Nat.Ico_succ_right, Finset.sum_Ico_eq_sum_range, Nat.succ_sub_one]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_sub_cancel_left, add_comm 1 k]

/-- Table 1 of the paper (first and second width bounds for `n = 2, …, 6` and `n = 13`). -/
example : firstWidth 2 = 4 ∧ firstWidth 3 = 7 ∧ firstWidth 4 = 11 ∧ firstWidth 5 = 16 ∧
    firstWidth 6 = 22 ∧ firstWidth 13 = 92 := by decide
example : trSecondWidth 2 = 3 ∧ trSecondWidth 3 = 10 ∧ trSecondWidth 4 = 84 ∧
    trSecondWidth 5 = 1134 ∧ trSecondWidth 6 = 19878 := by decide
example : trSecondWidth 13 = 663425974306638 := by decide
example : trSecondWidth 1 = 2 := by decide

example (m : ℕ) (x : Fin (m + 1) → ℝ) : Fd m x = relu (-(Maximum (m + 1) x)) := rfl

example (m : ℕ) (J : Finset (Fin m)) (u : Fin (m + 1) → ℝ) :
    source m J u = ∑ S in J.powerset, (-1 : ℝ) ^ S.card *
      relu (-(u 0) - ∑ j in S, u (Fin.succ j) - ∑ j in Finset.univ \ S, relu (u (Fin.succ j))) :=
  rfl

example {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m)) :
    Jset π M = M ∪ Finset.univ.filter (fun j => π 0 < π (Fin.succ j)) := rfl

example {m : ℕ} (M : Finset (Fin m)) (i : Fin (m + 1)) :
    laterMasked M i = M.filter (fun j => i < Fin.succ j) := rfl

example {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m)) (y : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) :
    coframe π M y i = y (π i) - (if h : (laterMasked M i).Nonempty
      then y (π (Fin.succ ((laterMasked M i).min' h))) else 0) := rfl

example {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m)) (x : Fin (m + 1) → ℝ) :
    chainSource π M x = source m (Jset π M) (coframe π M x) := rfl

example (m : ℕ) (x : Fin (m + 1) → ℝ) :
    shallowSum m x = (1 / (Nat.factorial (m + 1) : ℝ)) *
      ∑ π : Equiv.Perm (Fin (m + 1)), ∑ M : Finset (Fin m), (-1 : ℝ) ^ M.card * chainSource π M x :=
  rfl

end MaxCaterpillar.TR.AuditFinal

/-! ## 5. Closure scan and axioms -/

#final_scan_closure

#final_assert_axioms MaxCaterpillar.TR.tr_net
#final_assert_axioms MaxCaterpillar.TR.shallow_identity
#final_assert_axioms MaxCaterpillar.TR.tr_net_of_shallow
#final_assert_axioms MaxCaterpillar.TR.laplace_uniqueness
#final_assert_axioms MaxCaterpillar.TR.ae_zero_Iio_of_moments
#final_assert_axioms MaxCaterpillar.TR.maximum_eq_root_add_sum
#final_assert_axioms MaxCaterpillar.TR.chain_identity
#final_assert_axioms MaxCaterpillar.TR.laplace_Fd
#final_assert_axioms MaxCaterpillar.TR.laplace_chainSource

#print axioms MaxCaterpillar.TR.tr_net
#print axioms MaxCaterpillar.TR.shallow_identity
