import research.sN.wip_counts.z5.Struct2
import research.sN.fiber_padding.Paths

/-! # z5 / Path5: paths of zero-bias networks and the collapse

* `zfib`, `zpath` : a continuous one-parameter family of exact zero-bias networks joins its
  endpoints in the symmetry quotient.
* `base_identity` : the two base neurons compute `max(x_r, x_s)`.
* `colN` : the collapse of the coordinates `p, q` onto the pair `r, s`, keeping the
  comparison neuron (`colN_exact`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators Classical MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 MaxCaterpillar.Fiber.WipNormal73z2

/-- The zero-bias network with the weights of `nt`. -/
def znw (nt : ZNet 4 7 3) : Network 4 7 3 := ⟨nt.A, 0, nt.W, 0, nt.d, 0⟩

lemma znw_eval (nt : ZNet 4 7 3) (x : Point 4) : (znw nt).eval x = nt.eval x :=
  Network.zeroBias_eval (znw nt) x

/-- The exact fiber point of an exact bias-free network. -/
def zfib (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) : ExactFiber 4 7 3 :=
  ⟨znw nt, fun x => (znw_eval nt x).trans (h x)⟩

lemma zfib_eq (net : ExactFiber 4 7 3) (hzb : net.val.HasZeroBiases)
    (h : ∀ x, net.val.toZ.eval x = Maximum 4 x) : zfib net.val.toZ h = net := by
  apply Subtype.ext
  obtain ⟨h1, h2, h3⟩ := hzb
  show (⟨net.val.W₁, 0, net.val.W₂, 0, net.val.w₃, 0⟩ : Network 4 7 3) = net.val
  rcases net with ⟨⟨W1, b1, W2, b2, w3, b3⟩, _⟩
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

lemma zfib_congr {nt nt' : ZNet 4 7 3} (e : nt = nt') (h : ∀ x, nt.eval x = Maximum 4 x)
    (h' : ∀ x, nt'.eval x = Maximum 4 x) : zfib nt h = zfib nt' h' := by
  subst e; rfl

/-- **Path lemma.** -/
theorem zpath (f : ℝ → ZNet 4 7 3) (hA : Continuous fun t => (f t).A)
    (hW : Continuous fun t => (f t).W) (hd : Continuous fun t => (f t).d)
    (hex : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x, (f t).eval x = Maximum 4 x) :
    (ConnectedComponents.mk (quotientMk (zfib (f 0) (hex 0 le_rfl zero_le_one))) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (zfib (f 1) (hex 1 zero_le_one le_rfl))) := by
  let γ : unitInterval → ExactFiber 4 7 3 := fun t => zfib (f t) (hex t t.2.1 t.2.2)
  have hγ : Continuous γ := by
    have hc : Continuous (fun t : unitInterval => (t : ℝ)) := continuous_subtype_val
    have hn : Continuous (fun t : unitInterval => znw (f t)) := by
      rw [continuous_network_iff]
      exact ⟨hA.comp hc, continuous_const, hW.comp hc, continuous_const, hd.comp hc,
        continuous_const⟩
    exact hn.subtype_mk _
  have hJ : Joined (γ 0) (γ 1) :=
    ⟨{ toFun := γ, continuous_toFun := hγ, source' := rfl, target' := rfl }⟩
  exact Padding.quotient_component_eq_of_joined hJ

/-- `max₄ = max(x_r,x_s) + σ(Φ)`. -/
lemma max_split (p q r s : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) (x : Point 4) :
    Maximum 4 x = max (x r) (x s) + relu (max (x p) (x q) - max (x r) (x s)) := by
  rw [max4_pqrs p q r s hpq hpr hps hqr hqs hrs, max_eq_relu_add']
  ring

variable {nt : ZNet 4 7 3} (D : Z5Data nt)

/-- **The base identity.** -/
lemma base_identity (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3} (hnm : n ≠ m)
    (hnc : n ≠ c) (hmc : m ≠ c) {p q r s : Fin 4} (C : CompData nt D c p q r s) (x : Point 4) :
    nt.d n * relu (preact nt n x) + nt.d m * relu (preact nt m x) = max (x r) (x s) := by
  have e := h x
  rw [eval_eq_preact, sum3 _ hnm hnc hmc,
    max_split p q r s C.hpq C.hpr C.hps C.hqr C.hqs C.hrs] at e
  have e2 : nt.d c * relu (preact nt c x) = relu (max (x p) (x q) - max (x r) (x s)) := by
    rw [← relu_mul_pos C.hdc, C.hΦ x]
  linarith

/-! ## The collapse -/

section Collapse

variable (p q r s : Fin 4) (ν3 : Point 4)

/-- The parameter `γ/α` of `ν₃ = β(e_p - e_q) + α(e_q - e_s) + γ(e_r - e_s)`. -/
noncomputable def gam : ℝ := ν3 r / (ν3 p + ν3 q)

noncomputable def dlt (t : ℝ) : ℝ := (t - 1) * gam p q r ν3

/-- The collapsed row. -/
noncomputable def Tt (t : ℝ) (A : Point 4) : Point 4 :=
  pt p q r (t * A p) (t * A q) (A r + (A p + A q) * dlt p q r ν3 t)
    (A s + (A p + A q) * (1 - t - dlt p q r ν3 t))

/-- The collapse map on points. -/
noncomputable def Nt (t : ℝ) (x : Point 4) : Point 4 :=
  pt p q r (x s + t * (x q - x s) + dlt p q r ν3 t * (x r - x s) + t * (x p - x q))
    (x s + t * (x q - x s) + dlt p q r ν3 t * (x r - x s)) (x r) (x s)

variable {p q r s} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
  (hrs : r ≠ s)

lemma lin_pt_left (va vb vc vd : ℝ) (x : Point 4) :
    lin (pt p q r va vb vc vd) x = va * x p + vb * x q + vc * x r + vd * x s := by
  unfold lin
  rw [sum4' p q r s hpq hpr hps hqr hqs hrs, pt_a, pt_b p q r hpq, pt_c p q r hpr hqr,
    pt_d p q r s hps hqs hrs]

lemma lin_Tt (t : ℝ) (A x : Point 4) :
    lin (Tt p q r s ν3 t A) x = lin A (Nt p q r s ν3 t x) := by
  rw [Tt, Nt, lin_pt_left hpq hpr hps hqr hqs hrs, lin_pt p q r s hpq hpr hps hqr hqs hrs]
  ring

end Collapse

end MaxCaterpillar.Fiber.WipZ5
