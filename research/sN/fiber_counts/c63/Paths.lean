import MaxCaterpillar.Fiber.Count65.Paired.QuotientPaths
import research.sN.fiber_counts.c63.Normalize

/-! # Paths inside the exact (6,3) fiber at a fixed anchor code

`Conn x y`: the two fiber points lie in the same connected component of the genuine
symmetry quotient. Each of the forms S and P1 over a fixed code is convex in the second
weight matrix; a hybrid-form network is joined to a split-form network; the canonical
networks `canon sg U β κ` are in form S (`sg = true`) or P1 (`sg = false`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.C63

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Count65.Paired

abbrev Q63 := SymmetryQuotient 4 6 3

/-- Same connected component of the symmetry quotient. -/
def Conn (x y : Fib) : Prop :=
  ((quotientMk x : Q63) : ConnectedComponents Q63) = ((quotientMk y : Q63) : ConnectedComponents Q63)

lemma Conn.of_sym {x y : Fib} (h : Sym x y) : Conn x y := by
  unfold Conn
  rw [(quotientMk_eq_iff x y).mpr h]

lemma Conn.of_joined {x y : Fib} (h : Joined (quotientMk x : Q63) (quotientMk y)) : Conn x y :=
  ConnectedComponents.coe_eq_coe.mpr
    (connectedComponent_eq (pathComponent_subset_component _ h))

lemma Conn.of_joinedIn {x y : Fib} (h : JoinedIn (ExactSet 4 6 3) x.val y.val) : Conn x y :=
  Conn.of_joined (joinedIn_exact_quotient x y h)

/-- The same relation for bare networks, carrying the exactness proofs. -/
def ConnN (n n' : Network 4 6 3) : Prop :=
  ∃ (h : n ∈ ExactSet 4 6 3) (h' : n' ∈ ExactSet 4 6 3), Conn ⟨n, h⟩ ⟨n', h'⟩

lemma ConnN.trans {a b c : Network 4 6 3} (h1 : ConnN a b) (h2 : ConnN b c) : ConnN a c := by
  obtain ⟨ha, hb, h⟩ := h1
  obtain ⟨_, hc, h'⟩ := h2
  exact ⟨ha, hc, Eq.trans h h'⟩

lemma ConnN.symm {a b : Network 4 6 3} (h : ConnN a b) : ConnN b a := by
  obtain ⟨ha, hb, h⟩ := h
  exact ⟨hb, ha, Eq.symm h⟩

lemma ConnN.of_sym {x y : Fib} (h : Sym x y) : ConnN x.val y.val :=
  ⟨x.property, y.property, Conn.of_sym h⟩

lemma ConnN.of_line (f : ℝ → Network 4 6 3) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hex : ∀ τ ∈ Set.Icc (0 : ℝ) 1, f τ ∈ ExactSet 4 6 3) : ConnN (f 0) (f 1) := by
  refine ⟨hex 0 ⟨le_rfl, zero_le_one⟩, hex 1 ⟨zero_le_one, le_rfl⟩, Conn.of_joinedIn ?_⟩
  refine JoinedIn.ofLine hf rfl rfl ?_
  rintro _ ⟨τ, hτ, rfl⟩
  exact hex τ hτ

lemma net_ext (n n' : Network 4 6 3) (h1 : n.W₁ = n'.W₁) (h2 : n.b₁ = n'.b₁)
    (h3 : n.W₂ = n'.W₂) (h4 : n.b₂ = n'.b₂) (h5 : n.w₃ = n'.w₃) (h6 : n.b₃ = n'.b₃) :
    n = n' := by
  cases n
  cases n'
  simp only [Network.mk.injEq]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## Segments in the second weight matrix -/

/-- Straight segment in the second weight matrix; all other parameters are those of `n`. -/
def seg (n n' : Network 4 6 3) (τ : ℝ) : Network 4 6 3 where
  W₁ := n.W₁
  b₁ := n.b₁
  W₂ := fun k j => (1 - τ) * n.W₂ k j + τ * n'.W₂ k j
  b₂ := n.b₂
  w₃ := n.w₃
  b₃ := n.b₃

lemma continuous_seg (n n' : Network 4 6 3) : Continuous (seg n n') := by
  apply (continuous_network_iff _).mpr
  refine ⟨continuous_const, continuous_const, ?_, continuous_const, continuous_const,
    continuous_const⟩
  exact continuous_pi fun k => continuous_pi fun j =>
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)

lemma seg_zero (n n' : Network 4 6 3) : seg n n' 0 = n := by
  refine net_ext _ _ rfl rfl ?_ rfl rfl rfl
  funext k j
  show (1 - 0) * n.W₂ k j + 0 * n'.W₂ k j = n.W₂ k j
  ring

lemma seg_one (n n' : Network 4 6 3) (h1 : n.W₁ = n'.W₁) (h2 : n.b₁ = n'.b₁)
    (h4 : n.b₂ = n'.b₂) (h5 : n.w₃ = n'.w₃) (h6 : n.b₃ = n'.b₃) : seg n n' 1 = n' := by
  refine net_ext _ _ h1 h2 ?_ h4 h5 h6
  funext k j
  show (1 - 1) * n.W₂ k j + 1 * n'.W₂ k j = n'.W₂ k j
  ring

lemma cI_seg (n n' : Network 4 6 3) (τ : ℝ) (U : Code) (a b : ℝ) (k : Fin 3) :
    codeIntercept (seg n n' τ).W₂ U a b k =
      (1 - τ) * codeIntercept n.W₂ U a b k + τ * codeIntercept n'.W₂ U a b k := by
  show codeIntercept (fun k j => (1 - τ) * n.W₂ k j + τ * n'.W₂ k j) U a b k = _
  unfold codeIntercept
  ring

lemma seg_W₂ (n n' : Network 4 6 3) (τ : ℝ) (k : Fin 3) (j : Fin 6) :
    (seg n n' τ).W₂ k j = (1 - τ) * n.W₂ k j + τ * n'.W₂ k j := rfl

lemma BaseForm.seg {U : Code} {n n' : Network 4 6 3} (h : BaseForm U n) (h' : BaseForm U n')
    (τ : ℝ) : BaseForm U (seg n n' τ) := by
  refine ⟨h.hW, h.hb, h.hw, ?_, ?_, ?_⟩
  · rw [seg_W₂, h.c0, h'.c0]; ring
  · rw [seg_W₂, h.c1, h'.c1]; ring
  · intro a b
    rw [cI_seg, h.cI, h'.cI]; ring

lemma connN_seg {U : Code} {n n' : Network 4 6 3} (h : BaseForm U n) (h' : BaseForm U n')
    (hex : ∀ τ ∈ Set.Icc (0 : ℝ) 1, seg n n' τ ∈ ExactSet 4 6 3) : ConnN n n' := by
  have hc := ConnN.of_line (seg n n') (continuous_seg n n').continuousOn hex
  rw [seg_zero, seg_one n n' (h.hW.trans h'.hW.symm) (h.hb.1.trans h'.hb.1.symm)
    (h.hb.2.1.trans h'.hb.2.1.symm) (h.hw.trans h'.hw.symm) (h.hb.2.2.trans h'.hb.2.2.symm)] at hc
  exact hc

lemma SForm.seg {U : Code} {n n' : Network 4 6 3} (h : SForm U n) (h' : SForm U n')
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : SForm U (seg n n' τ) := by
  rcases hτ with ⟨h0, h1⟩
  refine { toBaseForm := h.toBaseForm.seg h'.toBaseForm τ, a0 := ?_, a1 := ?_, b0 := ?_, b1 := ?_, n1 := ?_, n2neg := ?_, n2pos := ?_ }
  · rw [seg_W₂, h.a0, h'.a0]; ring
  · rw [seg_W₂, h.a1, h'.a1]; ring
  · rw [seg_W₂, h.b0, h'.b0]; ring
  · rw [seg_W₂, h.b1, h'.b1]; ring
  · intro a b
    rw [cI_seg, h.n1, h'.n1]; ring
  · intro a b hb
    rw [cI_seg, h.n2neg a b hb, h'.n2neg a b hb]; ring
  · intro a b hb
    rw [cI_seg]
    have e1 := h.n2pos a b hb
    have e2 := h'.n2pos a b hb
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (neg_nonneg.mpr e1), mul_nonneg h0 (neg_nonneg.mpr e2)]

lemma P1Form.seg {U : Code} {n n' : Network 4 6 3} (h : P1Form U n) (h' : P1Form U n')
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : P1Form U (seg n n' τ) := by
  rcases hτ with ⟨h0, h1⟩
  have h1' : 0 ≤ 1 - τ := sub_nonneg.mpr h1
  refine { toBaseForm := h.toBaseForm.seg h'.toBaseForm τ, b1nn := ?_, a1 := ?_, a0 := ?_, b0nn := ?_, n1nn := ?_, n2nn := ?_, diff := ?_ }
  · rw [seg_W₂]
    exact add_nonneg (mul_nonneg h1' h.b1nn) (mul_nonneg h0 h'.b1nn)
  · rw [seg_W₂, seg_W₂, h.a1, h'.a1]; ring
  · rw [seg_W₂, seg_W₂, h.a0, h'.a0]
  · rw [seg_W₂]
    exact add_nonneg (mul_nonneg h1' h.b0nn) (mul_nonneg h0 h'.b0nn)
  · intro a b
    rw [cI_seg]
    exact add_nonneg (mul_nonneg h1' (h.n1nn a b)) (mul_nonneg h0 (h'.n1nn a b))
  · intro a b
    rw [cI_seg]
    exact add_nonneg (mul_nonneg h1' (h.n2nn a b)) (mul_nonneg h0 (h'.n2nn a b))
  · intro a b
    rw [cI_seg, cI_seg]
    linear_combination (1 - τ) * h.diff a b + τ * h'.diff a b

theorem SForm.connN {U : Code} {n n' : Network 4 6 3} (h : SForm U n) (h' : SForm U n') :
    ConnN n n' :=
  connN_seg h.toBaseForm h'.toBaseForm (fun _ hτ => (h.seg h' hτ).exact)

theorem P1Form.connN {U : Code} {n n' : Network 4 6 3} (h : P1Form U n) (h' : P1Form U n') :
    ConnN n n' :=
  connN_seg h.toBaseForm h'.toBaseForm (fun _ hτ => (h.seg h' hτ).exact)

/-! ## Linear functionals through the anchor code -/

lemma lin_of_half (U : Code) (c : Fin 2 → ℝ) (p q : ℝ)
    (h1 : c 0 * U 0 0 + c 1 * U 1 0 = p) (h2 : c 0 * U 0 1 + c 1 * U 1 1 = q) (a b : ℝ) :
    c 0 * relu (U 0 0 * a + U 0 1 * b) + -c 0 * relu (-(U 0 0 * a + U 0 1 * b)) +
      c 1 * relu (U 1 0 * a + U 1 1 * b) + -c 1 * relu (-(U 1 0 * a + U 1 1 * b)) =
      p * a + q * b := by
  linear_combination c 0 * relu_sub_relu_neg (U 0 0 * a + U 0 1 * b) +
    c 1 * relu_sub_relu_neg (U 1 0 * a + U 1 1 * b) + a * h1 + b * h2

/-- `β` reads off `x3` and `κ` reads off `x1 - x3` from the code coordinates. -/
def Dual (U : Code) (β κ : Fin 2 → ℝ) : Prop :=
  (β 0 * U 0 0 + β 1 * U 1 0 = 0 ∧ β 0 * U 0 1 + β 1 * U 1 1 = 1) ∧
    (κ 0 * U 0 0 + κ 1 * U 1 0 = 1 ∧ κ 0 * U 0 1 + κ 1 * U 1 1 = -1)

/-! ## Hybrid form is joined to split form -/

/-- Replace the negative base row by the row whose intercept is the positive part. -/
def hyb (n : Network 4 6 3) (β : Fin 2 → ℝ) : Network 4 6 3 where
  W₁ := n.W₁
  b₁ := n.b₁
  W₂ := ![n.W₂ 0,
    ![0, 0, n.W₂ 0 2 - β 0, n.W₂ 0 3 + β 0, n.W₂ 0 4 - β 1, n.W₂ 0 5 + β 1], n.W₂ 2]
  b₂ := n.b₂
  w₃ := n.w₃
  b₃ := n.b₃

lemma hyb_cI0 (n : Network 4 6 3) (β : Fin 2 → ℝ) (U : Code) (a b : ℝ) :
    codeIntercept (hyb n β).W₂ U a b 0 = codeIntercept n.W₂ U a b 0 := rfl

lemma hyb_cI2 (n : Network 4 6 3) (β : Fin 2 → ℝ) (U : Code) (a b : ℝ) :
    codeIntercept (hyb n β).W₂ U a b 2 = codeIntercept n.W₂ U a b 2 := rfl

lemma hyb_cI1 (n : Network 4 6 3) (β : Fin 2 → ℝ) (U : Code)
    (h1 : β 0 * U 0 0 + β 1 * U 1 0 = 0) (h2 : β 0 * U 0 1 + β 1 * U 1 1 = 1) (a b : ℝ) :
    codeIntercept (hyb n β).W₂ U a b 1 = codeIntercept n.W₂ U a b 0 - b := by
  have hl := lin_of_half U β 0 1 h1 h2 a b
  show (n.W₂ 0 2 - β 0) * relu (U 0 0 * a + U 0 1 * b) +
      (n.W₂ 0 3 + β 0) * relu (-(U 0 0 * a + U 0 1 * b)) +
      (n.W₂ 0 4 - β 1) * relu (U 1 0 * a + U 1 1 * b) +
      (n.W₂ 0 5 + β 1) * relu (-(U 1 0 * a + U 1 1 * b)) = codeIntercept n.W₂ U a b 0 - b
  unfold codeIntercept
  linear_combination -hl

lemma relu_mix (c τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    relu ((1 - τ) * c + τ * relu c) = relu c := by
  rcases le_total 0 c with hc | hc
  · rw [relu_of_nonneg hc]
    have e : (1 - τ) * c + τ * c = c := by ring
    rw [e, relu_of_nonneg hc]
  · rw [relu_of_nonpos hc, mul_zero, add_zero]
    exact relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) hc)

lemma P2Form.hyb_base {U : Code} {n : Network 4 6 3} (h : P2Form U n) (β : Fin 2 → ℝ) :
    BaseForm U (hyb n β) :=
  ⟨h.hW, h.hb, h.hw, h.c0, h.c1, h.cI⟩

lemma P2Form.hyb_P1 {U : Code} {n : Network 4 6 3} (h : P2Form U n) (β : Fin 2 → ℝ)
    (h1 : β 0 * U 0 0 + β 1 * U 1 0 = 0) (h2 : β 0 * U 0 1 + β 1 * U 1 1 = 1) :
    P1Form U (hyb n β) := by
  refine { toBaseForm := h.hyb_base β, b1nn := ?_, a1 := ?_, a0 := ?_, b0nn := ?_, n1nn := ?_, n2nn := ?_, diff := ?_ }
  · show (0 : ℝ) ≤ 0
    exact le_rfl
  · show n.W₂ 0 1 = 1 + 0
    rw [h.a1, add_zero]
  · show n.W₂ 0 0 = 0
    exact h.a0
  · show (0 : ℝ) ≤ 0
    exact le_rfl
  · intro a b
    rw [hyb_cI0]
    exact h.n1nn a b
  · intro a b
    rw [hyb_cI1 n β U h1 h2, h.star a b]
    have := relu_nonneg (codeIntercept n.W₂ U a b 1)
    linarith
  · intro a b
    rw [hyb_cI0, hyb_cI1 n β U h1 h2]
    ring

lemma P2Form.seg_hyb {U : Code} {n : Network 4 6 3} (h : P2Form U n) (β : Fin 2 → ℝ)
    (h1 : β 0 * U 0 0 + β 1 * U 1 0 = 0) (h2 : β 0 * U 0 1 + β 1 * U 1 1 = 1)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : P2Form U (seg n (hyb n β) τ) := by
  rcases hτ with ⟨t0, t1⟩
  have c0 : ∀ a b, codeIntercept (seg n (hyb n β) τ).W₂ U a b 0 = codeIntercept n.W₂ U a b 0 := by
    intro a b
    rw [cI_seg, hyb_cI0]; ring
  refine { toBaseForm := h.toBaseForm.seg (h.hyb_base β) τ, a0 := ?_, a1 := ?_, b0 := ?_, b1 := ?_, n1nn := ?_, star := ?_ }
  · show (1 - τ) * n.W₂ 0 0 + τ * n.W₂ 0 0 = 0
    rw [h.a0]; ring
  · show (1 - τ) * n.W₂ 0 1 + τ * n.W₂ 0 1 = 1
    rw [h.a1]; ring
  · show (1 - τ) * n.W₂ 1 0 + τ * 0 = 0
    rw [h.b0]; ring
  · show (1 - τ) * n.W₂ 1 1 + τ * 0 = 0
    rw [h.b1]; ring
  · intro a b
    rw [c0]
    exact h.n1nn a b
  · intro a b
    rw [c0, cI_seg, hyb_cI1 n β U h1 h2]
    have hs := h.star a b
    have e : codeIntercept n.W₂ U a b 0 - b = relu (codeIntercept n.W₂ U a b 1) := by linarith
    rw [e, relu_mix _ _ t0 t1]
    exact hs

theorem P2Form.connN_hyb {U : Code} {n : Network 4 6 3} (h : P2Form U n) (β : Fin 2 → ℝ)
    (h1 : β 0 * U 0 0 + β 1 * U 1 0 = 0) (h2 : β 0 * U 0 1 + β 1 * U 1 1 = 1) :
    ConnN n (hyb n β) :=
  connN_seg h.toBaseForm (h.hyb_base β) (fun _ hτ => (h.seg_hyb β h1 h2 hτ).exact)

/-! ## Canonical networks -/

/-- Canonical signed network over the code `U`. -/
def canonS (U : Code) (β κ : Fin 2 → ℝ) : Network 4 6 3 where
  W₁ := pairedRows U
  b₁ := 0
  W₂ := ![![0, 1, β 0, -β 0, β 1, -β 1], ![0, -1, -β 0, β 0, -β 1, β 1],
    ![1, -1, κ 0, -κ 0, κ 1, -κ 1]]
  b₂ := 0
  w₃ := ![1, -1, 1]
  b₃ := 0

/-- Canonical split network over the code `U`. -/
noncomputable def canonP (U : Code) (β κ : Fin 2 → ℝ) : Network 4 6 3 where
  W₁ := pairedRows U
  b₁ := 0
  W₂ := ![![0, 1, relu (β 0), relu (-β 0), relu (β 1), relu (-β 1)],
    ![0, 0, relu (-β 0), relu (β 0), relu (-β 1), relu (β 1)],
    ![1, -1, κ 0, -κ 0, κ 1, -κ 1]]
  b₂ := 0
  w₃ := ![1, -1, 1]
  b₃ := 0

/-- The canonical network of either type. -/
noncomputable def canon (sg : Bool) (U : Code) (β κ : Fin 2 → ℝ) : Network 4 6 3 :=
  cond sg (canonS U β κ) (canonP U β κ)

lemma canonS_base {U : Code} {β κ : Fin 2 → ℝ} (hD : Dual U β κ) : BaseForm U (canonS U β κ) := by
  refine ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, ?_⟩
  intro a b
  have hl := lin_of_half U κ 1 (-1) hD.2.1 hD.2.2 a b
  show κ 0 * relu (U 0 0 * a + U 0 1 * b) + -κ 0 * relu (-(U 0 0 * a + U 0 1 * b)) +
      κ 1 * relu (U 1 0 * a + U 1 1 * b) + -κ 1 * relu (-(U 1 0 * a + U 1 1 * b)) = a - b
  linarith

theorem canonS_form {U : Code} {β κ : Fin 2 → ℝ} (hD : Dual U β κ) : SForm U (canonS U β κ) := by
  have hl := fun a b => lin_of_half U β 0 1 hD.1.1 hD.1.2 a b
  have hc1 : ∀ a b, codeIntercept (canonS U β κ).W₂ U a b 1 = -b := by
    intro a b
    show -β 0 * relu (U 0 0 * a + U 0 1 * b) + β 0 * relu (-(U 0 0 * a + U 0 1 * b)) +
      -β 1 * relu (U 1 0 * a + U 1 1 * b) + β 1 * relu (-(U 1 0 * a + U 1 1 * b)) = -b
    linarith [hl a b]
  refine { toBaseForm := canonS_base hD, a0 := rfl, a1 := rfl, b0 := rfl, b1 := rfl, n1 := ?_, n2neg := ?_, n2pos := ?_ }
  · intro a b
    show β 0 * relu (U 0 0 * a + U 0 1 * b) + -β 0 * relu (-(U 0 0 * a + U 0 1 * b)) +
      β 1 * relu (U 1 0 * a + U 1 1 * b) + -β 1 * relu (-(U 1 0 * a + U 1 1 * b)) = b
    linarith [hl a b]
  · intro a b _
    exact hc1 a b
  · intro a b hb
    rw [hc1]
    linarith

lemma canonP_base {U : Code} {β κ : Fin 2 → ℝ} (hD : Dual U β κ) : BaseForm U (canonP U β κ) := by
  refine ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, ?_⟩
  intro a b
  have hl := lin_of_half U κ 1 (-1) hD.2.1 hD.2.2 a b
  show κ 0 * relu (U 0 0 * a + U 0 1 * b) + -κ 0 * relu (-(U 0 0 * a + U 0 1 * b)) +
      κ 1 * relu (U 1 0 * a + U 1 1 * b) + -κ 1 * relu (-(U 1 0 * a + U 1 1 * b)) = a - b
  linarith

theorem canonP_form {U : Code} {β κ : Fin 2 → ℝ} (hD : Dual U β κ) : P1Form U (canonP U β κ) := by
  refine { toBaseForm := canonP_base hD, b1nn := ?_, a1 := ?_, a0 := rfl, b0nn := ?_, n1nn := ?_, n2nn := ?_, diff := ?_ }
  · show (0 : ℝ) ≤ 0
    exact le_rfl
  · show (1 : ℝ) = 1 + 0
    rw [add_zero]
  · show (0 : ℝ) ≤ 0
    exact le_rfl
  · intro a b
    show 0 ≤ relu (β 0) * relu (U 0 0 * a + U 0 1 * b) +
      relu (-β 0) * relu (-(U 0 0 * a + U 0 1 * b)) +
      relu (β 1) * relu (U 1 0 * a + U 1 1 * b) + relu (-β 1) * relu (-(U 1 0 * a + U 1 1 * b))
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (relu_nonneg _) (relu_nonneg _))
      (mul_nonneg (relu_nonneg _) (relu_nonneg _))) (mul_nonneg (relu_nonneg _) (relu_nonneg _)))
      (mul_nonneg (relu_nonneg _) (relu_nonneg _))
  · intro a b
    show 0 ≤ relu (-β 0) * relu (U 0 0 * a + U 0 1 * b) +
      relu (β 0) * relu (-(U 0 0 * a + U 0 1 * b)) +
      relu (-β 1) * relu (U 1 0 * a + U 1 1 * b) + relu (β 1) * relu (-(U 1 0 * a + U 1 1 * b))
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (relu_nonneg _) (relu_nonneg _))
      (mul_nonneg (relu_nonneg _) (relu_nonneg _))) (mul_nonneg (relu_nonneg _) (relu_nonneg _)))
      (mul_nonneg (relu_nonneg _) (relu_nonneg _))
  · intro a b
    have hl := lin_of_half U β 0 1 hD.1.1 hD.1.2 a b
    show relu (β 0) * relu (U 0 0 * a + U 0 1 * b) +
        relu (-β 0) * relu (-(U 0 0 * a + U 0 1 * b)) +
        relu (β 1) * relu (U 1 0 * a + U 1 1 * b) +
        relu (-β 1) * relu (-(U 1 0 * a + U 1 1 * b)) -
      (relu (-β 0) * relu (U 0 0 * a + U 0 1 * b) +
        relu (β 0) * relu (-(U 0 0 * a + U 0 1 * b)) +
        relu (-β 1) * relu (U 1 0 * a + U 1 1 * b) +
        relu (β 1) * relu (-(U 1 0 * a + U 1 1 * b))) = b
    linear_combination
      (relu (U 0 0 * a + U 0 1 * b) - relu (-(U 0 0 * a + U 0 1 * b))) * relu_sub_relu_neg (β 0) +
      (relu (U 1 0 * a + U 1 1 * b) - relu (-(U 1 0 * a + U 1 1 * b))) * relu_sub_relu_neg (β 1) +
      hl

theorem canon_exact (sg : Bool) {U : Code} {β κ : Fin 2 → ℝ} (hD : Dual U β κ) :
    canon sg U β κ ∈ ExactSet 4 6 3 := by
  cases sg
  · exact (canonP_form hD).exact
  · exact (canonS_form hD).exact

/-- Two canonical networks of the same type over the same code are joined. -/
theorem canon_connN (sg : Bool) {U : Code} {β κ β' κ' : Fin 2 → ℝ} (hD : Dual U β κ)
    (hD' : Dual U β' κ') : ConnN (canon sg U β κ) (canon sg U β' κ') := by
  cases sg
  · exact (canonP_form hD).connN (canonP_form hD')
  · exact (canonS_form hD).connN (canonS_form hD')

/-- Every base-form exact network over `U` is joined to a canonical network over `U`. -/
theorem BaseForm.connN_canon {U : Code} {n : Network 4 6 3} (h : BaseForm U n)
    (hex : ∀ x, n.eval x = Maximum 4 x) {β κ : Fin 2 → ℝ} (hD : Dual U β κ) :
    ConnN n (canon true U β κ) ∨ ConnN n (canon false U β κ) := by
  rcases h.classify hex with hS | hP1 | hP2
  · exact Or.inl (hS.connN (canonS_form hD))
  · exact Or.inr (hP1.connN (canonP_form hD))
  · exact Or.inr ((hP2.connN_hyb β hD.1.1 hD.1.2).trans
      ((hP2.hyb_P1 β hD.1.1 hD.1.2).connN (canonP_form hD)))

#print axioms BaseForm.connN_canon

end MaxCaterpillar.Fiber.C63
