import research.sN.wip_counts.sep66.Count

/-! # sep66: receipt

Headlines (namespace `MaxCaterpillar.Fiber.WipSep66`), each restated with its full type:

* `max4_6_6_components_ge` : at least 3 components at widths (6,6);
* `max4_6_7_components_ge` : at least 3 components at widths (6,7);
* `max4_6_components_ge_three` : at least 3 components at every second width `5 + m`.

Representatives: padded star branch I, padded paired `(6,3)` network, padded mixed chart A.
Separations: the star-type sector (star, star-nonroot, fork first matrices) is clopen at every
second width (`isClopen_setX`, re-verified copy of the archived r1_sep66 chain); the mixed sector
is clopen at every second width (`isClopen_setM`), from the coefficient divergence bound for
mixed residual identities with any number of gates (`any_gate_coefficient_bound`).
-/

set_option autoImplicit false

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber MaxCaterpillar.Fiber.WipSep66

example : ∃ f : Fin 3 → ConnectedComponents (SymmetryQuotient 4 6 6), Function.Injective f :=
  max4_6_6_components_ge

example : ∃ f : Fin 3 → ConnectedComponents (SymmetryQuotient 4 6 7), Function.Injective f :=
  max4_6_7_components_ge

example (m : ℕ) :
    ∃ f : Fin 3 → ConnectedComponents (SymmetryQuotient 4 6 (5 + m)), Function.Injective f :=
  max4_6_components_ge_three m

/-! ## Supporting results -/

example {ι : Type*} [Fintype ι] (d : Mixed65.ResidualSystem ι) (t : ℝ) (ht : 0 < t)
    (h : d.Represents t) : 1 ≤ t * d.coefficientSize :=
  any_gate_coefficient_bound d t ht h

example {m : ℕ} (net : Network 4 6 m) (t : ℝ) (ht : 0 < t)
    (hW : net.W₁ = Mixed65.firstRows t) (hmax : ∀ y, net.eval y = Maximum 4 y) :
    1 ≤ t * Mixed65.coefficientSize net :=
  physical_bound_any net t ht hW hmax

example (h₂ : ℕ) : IsClopen {net : ExactFiber 4 6 h₂ | MixedForm net.val} :=
  isClopen_setM h₂

example (h₂ : ℕ) :
    IsClopen {net : ExactFiber 4 6 h₂ | StarForm net.val ∨ SNForm net.val ∨ ForkForm net.val} :=
  isClopen_setX h₂

example (h₂ : ℕ) (a b : ExactFiber 4 6 h₂) (ha : MixedForm a.val) (hb : ¬ MixedForm b.val) :
    (ConnectedComponents.mk (quotientMk a) : ConnectedComponents (SymmetryQuotient 4 6 h₂)) ≠
      ConnectedComponents.mk (quotientMk b) :=
  component_ne_of_mixed a b ha hb

example (h₂ : ℕ) (a b : ExactFiber 4 6 h₂) (ha : InX a.val) (hb : ¬ InX b.val) :
    (ConnectedComponents.mk (quotientMk a) : ConnectedComponents (SymmetryQuotient 4 6 h₂)) ≠
      ConnectedComponents.mk (quotientMk b) :=
  component_ne_of_inX a b ha hb

#check @max4_6_6_components_ge
#check @max4_6_7_components_ge
#print axioms max4_6_6_components_ge
#print axioms max4_6_7_components_ge
#print axioms max4_6_components_ge_three
#print axioms any_gate_coefficient_bound
#print axioms physical_bound_any
#print axioms isClopen_setM
#print axioms isClopen_setX
#print axioms component_ne_of_mixed
#print axioms component_ne_of_inX
