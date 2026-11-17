import research.sN.wip_counts.twogate73.C2Rows2

/-! # twogate73 / C2Forms: far-field intercepts vanishing on the free cross walls

For a neuron `k` with `Tp k = 0` whose intercept `Gp k` vanishes on the free cross walls:

* `frameForm_main` : under `MainRows ∨ R0E3`, `Gp k` is in frame form;
* `form_E1`, `form_E2a`, `form_E2b`, `form_E3` : in the exceptional row configurations,
  `Gp k = κ (A - B) + ω₁ hook i j j' + ω₂ hook i' j' j` (E1) resp.
  `Gp k = κ (A - B) + ω ψ` with `ψ = psiA, psiB, psiC` (E2a, E2b, E3).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (pick_pos pick_zero pick_neg wpt)

variable {h₁ h₂ : ℕ}

/-- `Gp k` vanishes on the open rays of the free cross walls. -/
def HVo (nt : ZNet 4 h₁ h₂) (p q r s : Fin 4) (k : Fin h₂) : Prop :=
  ∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' → FreePair nt a' b' c' d' →
    ∀ t : ℝ, 0 < t → nt.Gp k (wpt c' d' t) = 0

/-- `Gp k` vanishes on the closed free cross walls `x_a' = x_b' ≥ x_c', x_d'`. -/
def HVcl (nt : ZNet 4 h₁ h₂) (p q r s : Fin 4) (k : Fin h₂) : Prop :=
  ∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' → FreePair nt a' b' c' d' →
    ∀ x : Point 4, x a' = x b' → x c' ≤ x a' → x d' ≤ x a' → nt.Gp k x = 0

lemma hvo_of_hvcl {nt : ZNet 4 h₁ h₂} {p q r s : Fin 4} {k : Fin h₂} (hpq : p ≠ q)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s) (h : HVcl nt p q r s k) :
    HVo nt p q r s k := by
  intro c' d' a' b' hct hf t ht
  obtain ⟨hab, hac, had, hbc, hbd, hcd, -⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
  exact h c' d' a' b' hct hf _ (by rw [wpt_at_other hac had, wpt_at_other hbc hbd])
    (by rw [wpt_at_c hcd, wpt_at_other hac had]; linarith)
    (by rw [wpt_at_d hcd, wpt_at_other hac had]; norm_num)

lemma negE_self (y : Fin 4) : (-unitVec y : Point 4) y = -1 := by
  simp [unitVec]

lemma negE_ne {u y : Fin 4} (h : u ≠ y) : (-unitVec y : Point 4) u = 0 := by
  simp [unitVec, h]

/-- The two low vertices of a closed free wall. -/
lemma vertex_zero {nt : ZNet 4 h₁ h₂} {p q r s : Fin 4} {k : Fin h₂} (hpq : p ≠ q)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s) (h : HVcl nt p q r s k)
    {c' d' a' b' : Fin 4} (hct : CrossTuple p q r s c' d' a' b') (hf : FreePair nt a' b' c' d') :
    nt.Gp k (-unitVec c') = 0 ∧ nt.Gp k (-unitVec d') = 0 := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd, -⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
  constructor
  · refine h c' d' a' b' hct hf _ ?_ ?_ ?_
    · rw [negE_ne hac, negE_ne hbc]
    · rw [negE_self, negE_ne hac]
      norm_num
    · rw [negE_ne hcd.symm, negE_ne hac]
  · refine h c' d' a' b' hct hf _ ?_ ?_ ?_
    · rw [negE_ne had, negE_ne hbd]
    · rw [negE_ne hcd, negE_ne had]
    · rw [negE_self, negE_ne had]
      norm_num

/-! ## Linear functions and frame relus -/

/-- `f` is a linear form. -/
def IsLin (f : Point 4 → ℝ) : Prop := ∃ v : Point 4, ∀ x, f x = lin v x

lemma lin_uv (u : Fin 4) (x : Point 4) : lin (unitVec u) x = x u := by
  simp [lin, unitVec]

lemma isLin_coord (u : Fin 4) : IsLin (fun x => x u) := ⟨unitVec u, fun x => (lin_uv u x).symm⟩

lemma IsLin.add {f g : Point 4 → ℝ} (hf : IsLin f) (hg : IsLin g) :
    IsLin (fun x => f x + g x) := by
  obtain ⟨v, hv⟩ := hf
  obtain ⟨w, hw⟩ := hg
  exact ⟨v + w, fun x => by show f x + g x = _; rw [hv, hw, lin_add_left]⟩

lemma IsLin.sub {f g : Point 4 → ℝ} (hf : IsLin f) (hg : IsLin g) :
    IsLin (fun x => f x - g x) := by
  obtain ⟨v, hv⟩ := hf
  obtain ⟨w, hw⟩ := hg
  exact ⟨v + (-1 : ℝ) • w, fun x => by
    show f x - g x = _
    rw [hv, hw, lin_add_left, lin_smul_left]
    ring⟩

lemma IsLin.smul {f : Point 4 → ℝ} (c : ℝ) (hf : IsLin f) : IsLin (fun x => c * f x) := by
  obtain ⟨v, hv⟩ := hf
  exact ⟨c • v, fun x => by show c * f x = _; rw [hv, lin_smul_left]⟩

lemma isLin_diff (c : ℝ) (u v : Fin 4) : IsLin (fun x => c * (x u - x v)) :=
  ((isLin_coord u).sub (isLin_coord v)).smul c

lemma FrameForm.add_lin {p q r s : Fin 4} {Φ L : Point 4 → ℝ} (hΦ : FrameForm p q r s Φ)
    (hL : IsLin L) : FrameForm p q r s (fun x => Φ x + L x) :=
  hΦ.add (by obtain ⟨v, hv⟩ := hL; exact (FrameForm.of_lin v).congr hv)

lemma relu_swap (a b : ℝ) : relu (b - a) = relu (a - b) - (a - b) := by
  have := relu_sub_relu_neg (a - b)
  rw [neg_sub] at this
  linarith

/-- `{u, v}` is a frame pair (in some order). -/
def FPair (p q r s u v : Fin 4) : Prop :=
  (u = p ∧ v = q) ∨ (u = q ∧ v = p) ∨ (u = r ∧ v = s) ∨ (u = s ∧ v = r)

lemma frameForm_relu {p q r s u v : Fin 4} (h : FPair p q r s u v) (w : ℝ) :
    FrameForm p q r s (fun x => w * relu (x u - x v)) := by
  have hpq : FrameForm p q r s (fun x => w * relu (x p - x q)) :=
    ⟨0, w, 0, fun x => by rw [lin_zero_left]; ring⟩
  have hrs : FrameForm p q r s (fun x => w * relu (x r - x s)) :=
    ⟨0, 0, w, fun x => by rw [lin_zero_left]; ring⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hpq
  · exact (hpq.add_lin (isLin_diff w u v)).congr fun x => by
      show w * relu (x u - x v) = w * relu (x v - x u) + w * (x u - x v)
      rw [relu_swap (x v) (x u)]
      ring
  · exact hrs
  · exact (hrs.add_lin (isLin_diff w u v)).congr fun x => by
      show w * relu (x u - x v) = w * relu (x v - x u) + w * (x u - x v)
      rw [relu_swap (x v) (x u)]
      ring

lemma fpair_of_ct {p q r s i j i' j' : Fin 4} (hct : CrossTuple p q r s i j i' j') :
    FPair p q r s i i' ∧ FPair p q r s i' i ∧ FPair p q r s j j' ∧ FPair p q r s j' j := by
  obtain ⟨h1, h2⟩ := hct
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases h1 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inr (Or.inl ⟨e2, e1⟩)
    · exact Or.inl ⟨e2, e1⟩
  · rcases h2 with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inr (Or.inr (Or.inr ⟨e2, e1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨e2, e1⟩))

/-! ## Decomposition of the intercept -/

lemma gp_minus_T (nt : ZNet 4 h₁ h₂) (k : Fin h₂) {p q r s : Fin 4} {ja jb : Fin h₁}
    (hE : ExcBase nt p q r s ja jb) :
    FrameForm p q r s (fun x => nt.Gp k x - nt.W k ja * relu (lin (nt.A ja) x) -
      nt.W k jb * relu (lin (nt.A jb) x)) := by
  obtain ⟨hab, hT, hsa, hsb, -, -⟩ := hE
  have hterm : ∀ j, FrameForm p q r s (fun x => if (j = ja ∨ j = jb) then 0 else
      nt.W k j * pick (nt.s j) (lin (nt.A j) x) (relu (lin (nt.A j) x))) := by
    intro j
    by_cases hC : j = ja ∨ j = jb
    · exact FrameForm.zero.congr fun x => by simp only [if_pos hC]
    · rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
      · exact FrameForm.zero.congr fun x => by simp only [if_neg hC, pick_neg hs, mul_zero]
      · have hF : FM p q r s (nt.A j) := by
          by_contra hF
          rcases hT j hs hF with h | h
          · exact hC (Or.inl h)
          · exact hC (Or.inr h)
        exact (frameForm_FM_term hF (nt.W k j)).congr fun x => by
          simp only [if_neg hC, pick_zero hs]
      · exact (FrameForm.of_lin (nt.W k j • nt.A j)).congr fun x => by
          simp only [if_neg hC, pick_pos hs, lin_smul_left]
  refine (FrameForm.sum Finset.univ _ fun j _ => hterm j).congr fun x => ?_
  dsimp only
  have h2 : (∑ j, if (j = ja ∨ j = jb) then
      nt.W k j * pick (nt.s j) (lin (nt.A j) x) (relu (lin (nt.A j) x)) else 0) =
      nt.W k ja * relu (lin (nt.A ja) x) + nt.W k jb * relu (lin (nt.A jb) x) := by
    rw [Fintype.sum_eq_add ja jb hab (fun i hi => if_neg (by
        push_neg
        exact hi)), if_pos (Or.inl rfl), if_pos (Or.inr rfl), pick_zero hsa, pick_zero hsb]
  have h3 : nt.Gp k x = (∑ j, if (j = ja ∨ j = jb) then 0 else
      nt.W k j * pick (nt.s j) (lin (nt.A j) x) (relu (lin (nt.A j) x))) +
      (∑ j, if (j = ja ∨ j = jb) then
      nt.W k j * pick (nt.s j) (lin (nt.A j) x) (relu (lin (nt.A j) x)) else 0) := by
    unfold ZNet.Gp
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [h3, h2]
  ring

lemma hoth_of {nt : ZNet 4 h₁ h₂} {p q r s : Fin 4} {ja jb : Fin h₁}
    (hE : ExcBase nt p q r s ja jb) :
    ∀ i, i ≠ ja → i ≠ jb → nt.s i = 0 → FM p q r s (nt.A i) := by
  intro i h1 h2 hs
  by_contra hF
  rcases hE.2.1 i hs hF with h | h
  · exact h1 h
  · exact h2 h

/-! ## Crease identities at a free crossing -/

lemma weight_zero_sep (nt : ZNet 4 h₁ h₂) (k : Fin h₂) {p q r s : Fin 4} (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hvan : HVo nt p q r s k) {ja jb : Fin h₁}
    (hab : ja ≠ jb) (hoth : ∀ i, i ≠ ja → i ≠ jb → nt.s i = 0 → FM p q r s (nt.A i))
    (hsa : nt.s ja = 0) {c' d' a' b' : Fin 4} (hct : CrossTuple p q r s c' d' a' b')
    (hfc : FreeCross nt (nt.A ja) c' d' a' b')
    (hne : nt.A ja c' * nt.A jb d' ≠ nt.A ja d' * nt.A jb c') : nt.W k ja = 0 := by
  have hsum := crease_free nt k hvan hct hfc
  rw [Fintype.sum_eq_add ja jb hab fun i hi =>
    creaseTerm_FM hpr hps hqr hqs nt k hct (cross_t0_pos hfc.2) i (hoth i hi.1 hi.2),
    creaseTerm_self nt k ja hsa hfc.2, creaseTerm_sep nt k jb hfc.2 hne, add_zero] at hsum
  exact (mul_eq_zero.1 hsum).resolve_right (abs_pos.2 (cross_ne_zero hfc.2)).ne'

lemma weight_rel_common (nt : ZNet 4 h₁ h₂) (k : Fin h₂) {p q r s : Fin 4} (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hvan : HVo nt p q r s k) {ja jb : Fin h₁}
    (hab : ja ≠ jb) (hoth : ∀ i, i ≠ ja → i ≠ jb → nt.s i = 0 → FM p q r s (nt.A i))
    (hsa : nt.s ja = 0) (hsb : nt.s jb = 0) {c' d' a' b' : Fin 4}
    (hct : CrossTuple p q r s c' d' a' b') (hfc : FreeCross nt (nt.A ja) c' d' a' b')
    (heq : nt.A ja c' * nt.A jb d' = nt.A ja d' * nt.A jb c') :
    nt.W k ja * |nt.A ja c'| + nt.W k jb * |nt.A jb c'| = 0 := by
  have hsum := crease_free nt k hvan hct hfc
  have hc := cross_ne_zero hfc.2
  have h1 : nt.A ja d' / nt.A ja c' * nt.A jb c' = nt.A jb d' := by
    rw [div_mul_eq_mul_div, div_eq_iff hc]
    linarith
  have hterm : creaseTerm nt k c' d' (-(nt.A ja d' / nt.A ja c')) jb =
      nt.W k jb * |nt.A jb c'| := by
    unfold creaseTerm
    rw [if_pos ⟨hsb, by rw [neg_mul, neg_neg, h1, sub_self]⟩]
  rw [Fintype.sum_eq_add ja jb hab fun i hi =>
    creaseTerm_FM hpr hps hqr hqs nt k hct (cross_t0_pos hfc.2) i (hoth i hi.1 hi.2),
    creaseTerm_self nt k ja hsa hfc.2, hterm] at hsum
  exact hsum

/-! ## The main case -/

/-- **Frame form in the main case** (`MainRows` or `R0E3`). -/
theorem frameForm_main (nt : ZNet 4 h₁ h₂) {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {j0 k0 : Fin h₁} {ca cb : ℝ}
    (hjk : j0 ≠ k0)
    (hj0 : ∀ i, nt.A j0 i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0))
    (hk0 : ∀ i, nt.A k0 i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0))
    (hz : (Finset.univ.filter fun j => nt.s j = 0).card ≤ 4)
    (hcase : MainRows nt p q r s ∨ R0E3 nt p q r s) (k : Fin h₂) (hvan : HVo nt p q r s k) :
    FrameForm p q r s (nt.Gp k) := by
  rcases hcase with hM | hR
  · exact frameForm_of_main hpr hps hqr hqs nt k hvan hM hjk (pairRow_sum hj0) (pairRow_sum hk0)
      ⟨ca, Or.inl hj0⟩ ⟨cb, Or.inr hk0⟩ hz
  · obtain ⟨ja, jb, hE, c1, d1, a1, b1, c2, d2, a2, b2, hct1, hf1, hct2, hf2, hx1, hx2, hp1, hp2,
      hne⟩ := hR
    have hoth := hoth_of hE
    have e1 := weight_rel_common nt k hpr hps hqr hqs hvan hE.1 hoth hE.2.2.1 hE.2.2.2.1 hct1
      ⟨hf1, hx1⟩ hp1
    have e2 := weight_rel_common nt k hpr hps hqr hqs hvan hE.1 hoth hE.2.2.1 hE.2.2.2.1 hct2
      ⟨hf2, hx2⟩ hp2
    have hWb : nt.W k jb = 0 := by
      have h : nt.W k jb * (|nt.A ja c1| * |nt.A jb c2| - |nt.A ja c2| * |nt.A jb c1|) = 0 := by
        linear_combination |nt.A ja c1| * e2 - |nt.A ja c2| * e1
      exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hne)
    have hWa : nt.W k ja = 0 := by
      rw [hWb, zero_mul, add_zero] at e1
      exact (mul_eq_zero.1 e1).resolve_right (abs_pos.2 (cross_ne_zero hx1)).ne'
    refine (gp_minus_T nt k hE).congr fun x => ?_
    rw [hWa, hWb]
    ring

/-! ## Closing a frame form -/

theorem frame_expansion0 {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s) {Φ : Point 4 → ℝ}
    (hF : FrameForm p q r s Φ) (hd : Φ (diag 1) = 0) (hv : ∀ y, Φ (-unitVec y) = 0) :
    ∃ κ : ℝ, ∀ x, Φ x = κ * (max (x p) (x q) - max (x r) (x s)) := by
  obtain ⟨v, b1, b2, hv'⟩ := hF
  have hsv : ∑ i, v i = 0 := by
    have e1 := hd
    rw [hv', lin_diag] at e1
    simp only [diag, sub_self, relu_zero', mul_zero, add_zero, one_mul] at e1
    exact e1
  have gq : Φ (-unitVec q) = b1 - v q := by
    rw [hv', lin_neg_right, lin_unitVec]
    simp only [Pi.neg_apply, unitVec_self, unitVec_ne hpq, unitVec_ne hrs.symm,
      unitVec_ne hqr.symm, unitVec_ne hqs.symm]
    rw [show (-0 : ℝ) - -1 = 1 by norm_num, show (-0 : ℝ) - -0 = 0 by norm_num, relu_one',
      relu_zero']
    ring
  have gp : Φ (-unitVec p) = -v p := by
    rw [hv', lin_neg_right, lin_unitVec]
    simp only [Pi.neg_apply, unitVec_self, unitVec_ne hpq.symm, unitVec_ne hpr.symm,
      unitVec_ne hps.symm]
    rw [show (-1 : ℝ) - -0 = -1 by norm_num, show (-0 : ℝ) - -0 = 0 by norm_num, relu_neg_one',
      relu_zero']
    ring
  have gs : Φ (-unitVec s) = b2 - v s := by
    rw [hv', lin_neg_right, lin_unitVec]
    simp only [Pi.neg_apply, unitVec_self, unitVec_ne hps, unitVec_ne hqs, unitVec_ne hrs]
    rw [show (-0 : ℝ) - -1 = 1 by norm_num, show (-0 : ℝ) - -0 = 0 by norm_num, relu_one',
      relu_zero']
    ring
  have gr : Φ (-unitVec r) = -v r := by
    rw [hv', lin_neg_right, lin_unitVec]
    simp only [Pi.neg_apply, unitVec_self, unitVec_ne hpr, unitVec_ne hqr, unitVec_ne hrs.symm]
    rw [show (-1 : ℝ) - -0 = -1 by norm_num, show (-0 : ℝ) - -0 = 0 by norm_num, relu_neg_one',
      relu_zero']
    ring
  have z1 := hv q
  have z2 := hv p
  have z3 := hv s
  have z4 := hv r
  rw [gq] at z1
  rw [gp] at z2
  rw [gs] at z3
  rw [gr] at z4
  refine ⟨v p + v q, fun x => ?_⟩
  rw [hv', frame_basis hpq hpr hps hqr hqs hrs hcov v hsv b1 b2 x,
    show b1 - v q = 0 by linarith, show -v p = 0 by linarith, show b2 - v s = 0 by linarith,
    show -v r = 0 by linarith]
  ring

lemma Gp_diag1 (nt : ZNet 4 h₁ 3) (k : Fin 3) (hTk : nt.Tp k = 0) : nt.Gp k (diag 1) = 0 := by
  have e := Gp_add_diag nt k 0 1
  rw [zero_add, Gp_zero, hTk, mul_zero, add_zero] at e
  exact e

/-- `Gp k - Θ` in frame form, `Θ` vanishing at the diagonal and at `-e_y`, `Gp k` vanishing at
every `-e_y`: then `Gp k = κ (A - B) + Θ`. -/
theorem form_close (nt : ZNet 4 h₁ 3) (k : Fin 3) (hTk : nt.Tp k = 0) {p q r s : Fin 4}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s) {Θ : Point 4 → ℝ}
    (hF : FrameForm p q r s (fun x => nt.Gp k x - Θ x)) (hΘd : Θ (diag 1) = 0)
    (hz : ∀ y, nt.Gp k (-unitVec y) = 0) (hΘz : ∀ y, Θ (-unitVec y) = 0) :
    ∃ κ : ℝ, ∀ x, nt.Gp k x = κ * (max (x p) (x q) - max (x r) (x s)) + Θ x := by
  obtain ⟨κ, hκ⟩ := frame_expansion0 hpq hpr hps hqr hqs hrs hcov hF
    (by rw [Gp_diag1 nt k hTk, hΘd]; ring) (fun y => by rw [hz, hΘz]; ring)
  refine ⟨κ, fun x => ?_⟩
  have := hκ x
  linarith

/-- Entries of a root row. -/
lemma root_entries {a : Point 4} {lam : ℝ} {i j : Fin 4} (hij : i ≠ j)
    (h : ∀ x, lin a x = lam * (x i - x j)) :
    a i = lam ∧ a j = -lam ∧ ∀ u, u ≠ i → u ≠ j → a u = 0 := by
  refine ⟨?_, ?_, fun u hu1 hu2 => ?_⟩
  · have e := h (unitVec i)
    rw [lin_unitVec, unitVec_self, unitVec_ne hij.symm] at e
    linarith
  · have e := h (unitVec j)
    rw [lin_unitVec, unitVec_self, unitVec_ne hij] at e
    linarith
  · have e := h (unitVec u)
    rw [lin_unitVec, unitVec_ne (Ne.symm hu1), unitVec_ne (Ne.symm hu2)] at e
    linarith

lemma entry_of_lin {a : Point 4} {f : Point 4 → ℝ} (h : ∀ x, lin a x = f x) (u : Fin 4) :
    a u = f (unitVec u) :=
  (lin_unitVec a u).symm.trans (h _)

end MaxCaterpillar.Fiber.WipTwoGate73
