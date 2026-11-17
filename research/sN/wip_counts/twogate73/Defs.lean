import research.sN.wip_counts.pp73.Defs
import research.sN.wip_counts.normal73z2.Kink
import research.sN.wip_counts.relay73.Defs

/-! # twogate73 / Defs: the shared interface of lane B of the `(7,3)` relay

* `CForm` : the comparator form of the `(7,3)` packages (copied verbatim from the shared
  interface; `cForm_iff_pp73`, `cForm_iff_relay73` identify it with `WipPP73.CForm` and
  lane A's `WipRelay73.CForm` by `Iff.rfl`).
* `OneGateEnd` : the effective one-gate `+∞` end, defined as lane A's
  `WipRelay73.OneGateEnd` (`relay73/Defs.lean`), so `oneGateEnd_iff_relay73` is `Iff.rfl` and
  the assembly needs no bridge. For the unique second-hidden-layer neuron `m` with negative
  output weight, either its slope `Tp m` along `+1` is nonzero, or its far-field intercept
  `Gp m` (of the network with its biases dropped) has constant sign (`oneGateEnd_iff`).
  Its negation is the residual R1 of `z4/NOTES.md` (genuine two-gate `+∞` end),
  `not_oneGateEnd_iff`.
* `neg_neuron_unique`, `oneGateEnd_iff_exists` : the negative neuron is unique, so the
  universal and the existential reading of `OneGateEnd` agree.
* Nonvacuity of `OneGateEnd`: lane A's `WipRelay73.exo_oneGateEnd` (`exo w`) and
  `WipRelay73.ex4_oneGateEnd`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber

def CForm (net : Network 4 7 3) : Prop :=
  net.HasZeroBiases ∧ ∃ (c : Fin 3) (j0 k0 : Fin 7) (ca cb μ : ℝ), 0 < ca ∧ 0 < cb ∧ 0 < μ ∧
    net.W₁ j0 = ![ca, -ca, 0, 0] ∧ net.W₁ k0 = ![0, 0, cb, -cb] ∧ net.w₃ c * μ = 1 ∧
    ∀ x : Fin 4 → ℝ, (∑ j, net.W₂ c j * relu (∑ i, net.W₁ j i * x i)) =
      μ * (max (x 0) (x 1) - max (x 2) (x 3))

theorem cForm_iff_pp73 (net : Network 4 7 3) : CForm net ↔ WipPP73.CForm net := Iff.rfl

theorem cForm_iff_relay73 (net : Network 4 7 3) : CForm net ↔ WipRelay73.CForm net := Iff.rfl

/-- **Effective one-gate `+∞` end** (lane A's definition). For every second-hidden-layer
neuron `m` with negative output weight (there is exactly one, `neg_neuron_unique`), the slope
`Tp m` of its preactivation along `+1` is nonzero, or it is zero and the far-field intercept
`Gp m` has constant sign. Both refer to the network with its biases dropped
(`Network.toZ`). -/
def OneGateEnd (net : ExactFiber 4 7 3) : Prop := WipRelay73.OneGateEnd net

theorem oneGateEnd_iff_relay73 (net : ExactFiber 4 7 3) :
    OneGateEnd net ↔ WipRelay73.OneGateEnd net := Iff.rfl

/-- `OneGateEnd`, written out. -/
theorem oneGateEnd_iff (net : ExactFiber 4 7 3) : OneGateEnd net ↔
    ∀ m : Fin 3, net.val.w₃ m < 0 →
      net.val.toZ.Tp m ≠ 0 ∨ (∀ x : Point 4, 0 ≤ net.val.toZ.Gp m x) ∨
        (∀ x : Point 4, net.val.toZ.Gp m x ≤ 0) := by
  unfold OneGateEnd WipRelay73.OneGateEnd WipRelay73.OneGateAt
  constructor
  · intro h m hm
    rcases h m hm with h1 | ⟨-, h1⟩
    · exact Or.inl h1
    · exact Or.inr h1
  · intro h m hm
    rcases h m hm with h1 | h1
    · exact Or.inl h1
    · by_cases hT : net.val.toZ.Tp m = 0
      · exact Or.inr ⟨hT, h1⟩
      · exact Or.inl hT

/-- **The genuine two-gate `+∞` end** (negation of `OneGateEnd`): the negative neuron has
zero slope along `+1` and its far-field intercept takes both signs. -/
theorem not_oneGateEnd_iff (net : ExactFiber 4 7 3) : ¬ OneGateEnd net ↔
    ∃ m : Fin 3, net.val.w₃ m < 0 ∧ net.val.toZ.Tp m = 0 ∧
      (∃ x : Point 4, net.val.toZ.Gp m x < 0) ∧ ∃ x : Point 4, 0 < net.val.toZ.Gp m x := by
  rw [oneGateEnd_iff]
  constructor
  · intro h
    by_contra hc
    apply h
    intro m hm
    by_contra hc'
    push_neg at hc'
    obtain ⟨hT, ⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ := hc'
    exact hc ⟨m, hm, hT, ⟨x1, hx1⟩, ⟨x2, hx2⟩⟩
  · rintro ⟨m, hm, hT, ⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ h
    rcases h m hm with h1 | h1 | h1
    · exact h1 hT
    · linarith [h1 x1]
    · linarith [h1 x2]

/-- An exact `(7,3)` network has exactly one second-hidden-layer neuron with negative output
weight. -/
theorem exists_neg_neuron (net : ExactFiber 4 7 3) : ∃ m : Fin 3, net.val.w₃ m < 0 := by
  obtain ⟨-, m, -, -, -, -, -, -, -, hdm, -⟩ :=
    WipNormal73z2.C73.max4_7_3_roles net.val (exactFiber_eval net)
  exact ⟨m, hdm⟩

theorem neg_neuron_unique (net : ExactFiber 4 7 3) {m m' : Fin 3} (hm : net.val.w₃ m < 0)
    (hm' : net.val.w₃ m' < 0) : m = m' := by
  obtain ⟨n, m0, k, hnm, hnk, hmk, -, hdn, -, -, -, hdk, -⟩ :=
    WipNormal73z2.C73.max4_7_3_roles net.val (exactFiber_eval net)
  have key : ∀ p : Fin 3, net.val.w₃ p < 0 → p = m0 := by
    intro p hp
    rcases WipNormal73z2.C73.fin3_cases n m0 k p hnm hnk hmk with e | e | e
    · rw [e] at hp
      linarith
    · exact e
    · rw [e] at hp
      linarith
  rw [key m hm, key m' hm']

/-- The existential reading of `OneGateEnd`. -/
theorem oneGateEnd_iff_exists (net : ExactFiber 4 7 3) : OneGateEnd net ↔
    ∃ m : Fin 3, net.val.w₃ m < 0 ∧ (net.val.toZ.Tp m ≠ 0 ∨
      (∀ x : Point 4, 0 ≤ net.val.toZ.Gp m x) ∨ (∀ x : Point 4, net.val.toZ.Gp m x ≤ 0)) := by
  rw [oneGateEnd_iff]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := exists_neg_neuron net
    exact ⟨m, hm, h m hm⟩
  · rintro ⟨m, hm, hP⟩ m' hm'
    rw [← neg_neuron_unique net hm hm']
    exact hP

end MaxCaterpillar.Fiber.WipTwoGate73
