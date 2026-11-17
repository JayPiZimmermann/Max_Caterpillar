import research.sN.wip_counts.branch66.Count

/-! # branch66: receipt

Headline (namespace `MaxCaterpillar.Fiber.WipBranch66`):

* `max4_6_6_components_ge_four` : at least 4 connected components of the MAX4 symmetry quotient
  at widths (6,6). Representatives: padded star branch I, padded paired network, padded mixed
  chart A (`t = k = 1`), padded mixed chart B (`t = 1`, `r = 2`).

The new separation (chart A versus chart B) is `component_ne_of_A`: the chart label is a clopen,
symmetry-invariant subset of the exact (6,6) fiber (`isClopen_setA`, `setP_symmetryInvariant`),
because on every exact (6,6) network with mixed first-hidden-layer weights exactly one chart label
holds (`mixed_dichotomy`, from `net_dichotomy`, `wide6_dichotomy`, `junction_classification`).
-/

set_option autoImplicit false

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber MaxCaterpillar.Fiber.WipBranch66

/-! ## Headline, fully qualified -/

example : ∃ f : Fin 4 → ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6),
    Function.Injective f :=
  MaxCaterpillar.Fiber.WipBranch66.max4_6_6_components_ge_four

/-- Meaning for the exact count: any component count at (6,6) is at least 4. -/
example (n : ℕ) (h : MaxCaterpillar.Fiber.HasComponentCount 4 6 6 n) : 4 ≤ n := by
  obtain ⟨e⟩ : Nonempty
      (ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6) ≃ Fin n) := h
  obtain ⟨f, hf⟩ := MaxCaterpillar.Fiber.WipBranch66.max4_6_6_components_ge_four
  have hcard := Fintype.card_le_of_injective (e ∘ f) (e.injective.comp hf)
  simpa using hcard

/-! ## Supporting results -/

example (net : ExactFiber 4 6 6) (hM : WipSep66.MixedForm net.val) :
    (MixedA net.val ∨ MixedB net.val) ∧ ¬ (MixedA net.val ∧ MixedB net.val) :=
  mixed_dichotomy net hM

example : IsClopen {n : ExactFiber 4 6 6 | MixedA n.val} := isClopen_setA

example : SymmetryInvariant {n : ExactFiber 4 6 6 | MixedA n.val} :=
  setP_symmetryInvariant chartA

example (a b : ExactFiber 4 6 6) (ha : MixedA a.val) (hb : ¬ MixedA b.val) :
    (ConnectedComponents.mk (quotientMk a) : ConnectedComponents (SymmetryQuotient 4 6 6)) ≠
      ConnectedComponents.mk (quotientMk b) :=
  component_ne_of_A a b ha hb

example (net : Network 4 6 6) (t : ℝ) (ht : 0 < t) (hW : net.W₁ = Mixed65.firstRows t)
    (hmax : ∀ y, net.eval y = Maximum 4 y) :
    (PAg t 1 net.W₂ net.w₃ ∨ PBg t 1 net.W₂ net.w₃) ∧
      ¬ (PAg t 1 net.W₂ net.w₃ ∧ PBg t 1 net.W₂ net.w₃) :=
  net_dichotomy net t ht hW hmax

example : MixedA (WipSep66.mixedPad 1) := mixedPad_A
example : MixedB mixedPadB := mixedPadB_B
example : ¬ MixedA mixedPadB := mixedPadB_not_A

#check @max4_6_6_components_ge_four
#print axioms max4_6_6_components_ge_four
#print axioms mixed_dichotomy
#print axioms isClopen_setA
#print axioms setP_symmetryInvariant
#print axioms component_ne_of_A
#print axioms net_dichotomy
#print axioms wide6_dichotomy
#print axioms junction_classification
#print axioms mixedPad_A
#print axioms mixedPadB_B
