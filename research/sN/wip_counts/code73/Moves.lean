import research.sN.wip_counts.code73.Maps
import research.sN.wip_counts.code73.Perm

/-! # Code moves to the identity code

`RData U r g h` : every exact `p7` network with these data lies in the quotient component of
an identity-code network (`P7FormId`).

* `rdata_U10`, `rdata_U00` : codes containing the `x3` line (base-only maps and symmetries).
* `rdata_lin1` : codes with `U 0 0 ≠ 0` whose second code pair is used linearly (a shear,
  a move of the linear code line to the `x3` line with unchanged base functions, then
  `rdata_U10`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipCode73

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber BigOperators

def dg (a b : ℝ) : Code := ![![a, 0], ![0, b]]

lemma cdet_dg (a b : ℝ) : cdet (dg a b) = a * b := by
  show a * b - 0 * 0 = a * b
  ring

lemma dualId : Dual (dg 1 1) 1 (-1) := by
  constructor
  · show (1 : ℝ) * 1 + -1 * 0 = 1
    ring
  · show (1 : ℝ) * 0 + -1 * 1 = -1
    ring

lemma p7Id (r : Point 4) (g h : Fin 7 → ℝ) : P7FormId (p7 (dg 1 1) 1 (-1) r g h) := by
  refine ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, ?_, rfl, ?_, ?_⟩
  · show (![0, -1, 0, -0] : Point 4) = ![0, -1, 0, 0]
    rw [neg_zero]
  · show (![0, -0, 0, -1] : Point 4) = ![0, 0, 0, -1]
    rw [neg_zero]
  · show (![1, -1, 1, -1, -1, -(-1), 0] : Fin 7 → ℝ) = ![1, -1, 1, -1, -1, 1, 0]
    rw [neg_neg]

def ReachId (x : ExactFiber 4 7 3) : Prop :=
  ∃ net' : ExactFiber 4 7 3, P7FormId net'.val ∧ qc x = qc net'

lemma ReachId.of_eq {x y : ExactFiber 4 7 3} (h : qc x = qc y) (hy : ReachId y) : ReachId x := by
  obtain ⟨n, hn, e⟩ := hy
  exact ⟨n, hn, h.trans e⟩

/-- Every exact `p7` network with these data reaches an identity-code network. -/
def RData (U : Code) (r : Point 4) (g h : Fin 7 → ℝ) : Prop :=
  ∀ (α β : ℝ) (hd : Dual U α β) (hb : BaseId U r g h), ReachId (P U α β r g h hd hb)

lemma rdata_id (r : Point 4) (g h : Fin 7 → ℝ) : RData (dg 1 1) r g h := by
  intro α β hd hb
  have hdet : cdet (dg 1 1) ≠ 0 := by rw [cdet_dg]; norm_num
  obtain ⟨ea, eb⟩ := dual_unique hd hdet
  have ha : α = 1 := by
    rw [ea]
    show ((1 : ℝ) + 0) / (1 * 1 - 0 * 0) = 1
    norm_num
  have hb' : β = -1 := by
    rw [eb]
    show -((0 : ℝ) + 1) / (1 * 1 - 0 * 0) = -1
    norm_num
  refine ⟨P (dg 1 1) 1 (-1) r g h dualId hb, p7Id r g h, ?_⟩
  rw [P_congr hd hb dualId hb rfl ha hb' rfl rfl rfl]

/-! ## Transfer lemmas -/

lemma rdata_p23 {U : Code} {r : Point 4} {g h : Fin 7 → ℝ} (hdet : cdet U ≠ 0)
    (H : RData (neg0 U) r (fun j => g (p23 j)) (fun j => h (p23 j))) : RData U r g h := by
  intro α β hd hb
  have hb' := baseId_p23 hdet hb
  exact ReachId.of_eq (qc_p23 hd hb hb') (H _ _ (dual_neg0 hd) hb')

lemma rdata_p45 {U : Code} {r : Point 4} {g h : Fin 7 → ℝ} (hdet : cdet U ≠ 0)
    (H : RData (neg1 U) r (fun j => g (p45 j)) (fun j => h (p45 j))) : RData U r g h := by
  intro α β hd hb
  have hb' := baseId_p45 hdet hb
  exact ReachId.of_eq (qc_p45 hd hb hb') (H _ _ (dual_neg1 hd) hb')

lemma rdata_pSw {U : Code} {r : Point 4} {g h : Fin 7 → ℝ} (hdet : cdet U ≠ 0)
    (H : RData (swp U) r (fun j => g (pSw j)) (fun j => h (pSw j))) : RData U r g h := by
  intro α β hd hb
  have hb' := baseId_pSw hdet hb
  exact ReachId.of_eq (qc_pSw hd hb hb') (H _ _ (dual_swp hd) hb')

lemma rdata_map {U : Code} {r : Point 4} {g h : Fin 7 → ℝ} (hdet : cdet U ≠ 0) {l l' μ ν : ℝ}
    (hl : 0 ≤ l) (hl' : 0 < l') (hν : 0 < ν)
    (H : RData (mU U l' μ ν) (mR r l l' μ ν) (mG g l ν) (mG h l ν)) : RData U r g h := by
  intro α β hd hb
  have hb' := baseId_map hb hl hν l' μ
  have hdet' : cdet (mU U l' μ ν) ≠ 0 := by
    rw [cdet_mU]
    exact mul_ne_zero (mul_ne_zero hl'.ne' hν.ne') hdet
  have hd' := dual_kap hdet'
  exact ReachId.of_eq (qc_map hd hb hdet hl hl' hν hd' hb') (H _ _ hd' hb')

lemma rdata_path (Uf : ℝ → Code) (rf : ℝ → Point 4) (gf hf : ℝ → Fin 7 → ℝ)
    (hU : Continuous Uf) (hr : Continuous rf) (hg : Continuous gf) (hh : Continuous hf)
    (hdet : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → cdet (Uf t) ≠ 0)
    {U0 U1 : Code} {r0 r1 : Point 4} {g0 g1 h0 h1 : Fin 7 → ℝ}
    (eU0 : Uf 0 = U0) (er0 : rf 0 = r0) (eg0 : gf 0 = g0) (eh0 : hf 0 = h0)
    (eU1 : Uf 1 = U1) (er1 : rf 1 = r1) (eg1 : gf 1 = g1) (eh1 : hf 1 = h1)
    (hbt : BaseId U0 r0 g0 h0 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → BaseId (Uf t) (rf t) (gf t) (hf t))
    (H : RData U1 r1 g1 h1) : RData U0 r0 g0 h0 := by
  intro α β hd hb
  have hall := hbt hb
  subst eU0 er0 eg0 eh0 eU1 er1 eg1 eh1
  have hd1 := dual_kap (hdet 1 zero_le_one le_rfl)
  have hb1 := hall 1 zero_le_one le_rfl
  exact ReachId.of_eq (qc_path Uf rf gf hf hU hr hg hh hdet hall hd hd1 hb hb1) (H _ _ hd1 hb1)

/-! ## Diagonal sign codes -/

lemma neg0_dg (a b : ℝ) : neg0 (dg a b) = dg (-a) b := by
  show (![![-a, -0], ![0, b]] : Code) = ![![-a, 0], ![0, b]]
  rw [neg_zero]

lemma neg1_dg (a b : ℝ) : neg1 (dg a b) = dg a (-b) := by
  show (![![a, 0], ![-0, -b]] : Code) = ![![a, 0], ![0, -b]]
  rw [neg_zero]

lemma rdata_dg {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (r : Point 4)
    (g h : Fin 7 → ℝ) : RData (dg a b) r g h := by
  have k1 : ∀ b : ℝ, (b = 1 ∨ b = -1) → ∀ g h : Fin 7 → ℝ, RData (dg 1 b) r g h := by
    intro b hb g h
    rcases hb with e | e
    · subst e
      exact rdata_id r g h
    · subst e
      apply rdata_p45 (by rw [cdet_dg]; norm_num)
      rw [neg1_dg, neg_neg]
      exact rdata_id r _ _
  rcases ha with e | e
  · subst e
    exact k1 b hb g h
  · subst e
    have hb0 : b ≠ 0 := by rcases hb with e | e <;> rw [e] <;> norm_num
    apply rdata_p23 (by rw [cdet_dg]; exact mul_ne_zero (by norm_num) hb0)
    rw [neg0_dg, neg_neg]
    exact k1 b hb _ _

lemma sgn_cases {x : ℝ} (hx : x ≠ 0) : x / |x| = 1 ∨ x / |x| = -1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · right
    rw [abs_of_neg h, div_neg, div_self hx]
  · left
    rw [abs_of_pos h]
    exact div_self hx

/-! ## Codes containing the `x3` line -/

theorem rdata_U10 {U : Code} (hdet : cdet U ≠ 0) (h10 : U 1 0 = 0) (r : Point 4)
    (g h : Fin 7 → ℝ) : RData U r g h := by
  have h00 : U 0 0 ≠ 0 := by
    intro e
    apply hdet
    unfold cdet
    rw [e, h10]
    ring
  have h11 : U 1 1 ≠ 0 := by
    intro e
    apply hdet
    unfold cdet
    rw [e, h10]
    ring
  have ha : 0 < |U 0 0| := abs_pos.mpr h00
  have hc : 0 < |U 1 1| := abs_pos.mpr h11
  have ha' : |U 0 0| ≠ 0 := ha.ne'
  have hc' : |U 1 1| ≠ 0 := hc.ne'
  apply rdata_map hdet (l := 1) (l' := 1 / |U 0 0|) (μ := -(1 / |U 1 1|) * U 0 1 / U 0 0)
    (ν := 1 / |U 1 1|) zero_le_one (by positivity) (by positivity)
  have e : mU U (1 / |U 0 0|) (-(1 / |U 1 1|) * U 0 1 / U 0 0) (1 / |U 1 1|) =
      dg (U 0 0 / |U 0 0|) (U 1 1 / |U 1 1|) := by
    funext i j
    fin_cases i <;> fin_cases j
    · show 1 / |U 0 0| * U 0 0 = U 0 0 / |U 0 0|
      ring
    · show -(1 / |U 1 1|) * U 0 1 / U 0 0 * U 0 0 + 1 / |U 1 1| * U 0 1 = 0
      field_simp
      ring
    · show 1 / |U 0 0| * U 1 0 = 0
      rw [h10]
      ring
    · show -(1 / |U 1 1|) * U 0 1 / U 0 0 * U 1 0 + 1 / |U 1 1| * U 1 1 = U 1 1 / |U 1 1|
      rw [h10]
      ring
  rw [e]
  exact rdata_dg (sgn_cases h00) (sgn_cases h11) _ _ _

theorem rdata_U00 {U : Code} (hdet : cdet U ≠ 0) (h00 : U 0 0 = 0) (r : Point 4)
    (g h : Fin 7 → ℝ) : RData U r g h := by
  apply rdata_pSw hdet
  have hdet' : cdet (swp U) ≠ 0 := by rw [cdet_swp]; exact neg_ne_zero.mpr hdet
  exact rdata_U10 hdet' h00 r _ _

/-! ## A linear second code pair -/

/-- Move the linear code line `(b, c)` to the `x3` line `(0, c)`, keeping the base functions. -/
theorem rdata_plin {a b c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (r : Point 4) (g h : Fin 7 → ℝ)
    (hl : g 4 + g 5 = 0) (hl' : h 4 + h 5 = 0) : RData ![![a, 0], ![b, c]] r g h := by
  let Uf : ℝ → Code := fun t => ![![a, 0], ![b * (1 - t), c]]
  let mv : (Fin 7 → ℝ) → ℝ → Fin 7 → ℝ := fun v t =>
    ![v 0, v 1, v 2 + t * (b * v 4 / a), v 3 - t * (b * v 4 / a), v 4, v 5, v 6]
  have hUc : Continuous Uf :=
    cont_v2 (cont_v2 continuous_const continuous_const)
      (cont_v2 (continuous_const.mul (continuous_const.sub continuous_id)) continuous_const)
  have hmv : ∀ v : Fin 7 → ℝ, Continuous (mv v) := fun v =>
    cont_v7 continuous_const continuous_const
      (continuous_const.add (continuous_id.mul continuous_const))
      (continuous_const.sub (continuous_id.mul continuous_const))
      continuous_const continuous_const continuous_const
  have hdetf : ∀ t : ℝ, cdet (Uf t) = a * c := by
    intro t
    show a * c - 0 * (b * (1 - t)) = a * c
    ring
  -- the base functions do not change along the move
  have hbf : ∀ (v : Fin 7 → ℝ), v 4 + v 5 = 0 → ∀ t x,
      bf (Uf t) r (mv v t) x = bf ![![a, 0], ![b, c]] r v x := by
    intro v hv t x
    rw [bf_expand, bf_expand]
    have hk : b * v 4 / a * a = b * v 4 := div_mul_cancel _ ha
    have hv5 : v 5 = -v 4 := by linarith
    have e0 := relu_sub_relu_neg (a * x 1 + 0 * x 3)
    have e1 := relu_sub_relu_neg (b * (1 - t) * x 1 + c * x 3)
    have e3 := relu_sub_relu_neg (b * x 1 + c * x 3)
    show v 0 * relu (x 0 - x 1) + v 1 * relu (x 2 - x 3) +
        (v 2 + t * (b * v 4 / a)) * relu (a * x 1 + 0 * x 3) +
        (v 3 - t * (b * v 4 / a)) * relu (-(a * x 1 + 0 * x 3)) +
        v 4 * relu (b * (1 - t) * x 1 + c * x 3) + v 5 * relu (-(b * (1 - t) * x 1 + c * x 3)) +
        v 6 * relu (lin r x) =
      v 0 * relu (x 0 - x 1) + v 1 * relu (x 2 - x 3) + v 2 * relu (a * x 1 + 0 * x 3) +
        v 3 * relu (-(a * x 1 + 0 * x 3)) + v 4 * relu (b * x 1 + c * x 3) +
        v 5 * relu (-(b * x 1 + c * x 3)) + v 6 * relu (lin r x)
    linear_combination (t * (b * v 4 / a)) * e0 + v 4 * e1 - v 4 * e3 +
      (relu (-(b * (1 - t) * x 1 + c * x 3)) - relu (-(b * x 1 + c * x 3))) * hv5 +
      (t * x 1) * hk
  have e0U : Uf 0 = ![![a, 0], ![b, c]] := by
    show (![![a, 0], ![b * (1 - 0), c]] : Code) = ![![a, 0], ![b, c]]
    rw [sub_zero, mul_one]
  have e1U : Uf 1 = dg a c := by
    show (![![a, 0], ![b * (1 - 1), c]] : Code) = ![![a, 0], ![0, c]]
    rw [sub_self, mul_zero]
  have em0 : ∀ v : Fin 7 → ℝ, mv v 0 = v := by
    intro v
    funext i
    fin_cases i <;> simp [mv] <;> rfl
  refine rdata_path Uf (fun _ => r) (mv g) (mv h) hUc continuous_const (hmv g) (hmv h)
    (fun t _ _ => by rw [hdetf]; exact mul_ne_zero ha hc) e0U rfl (em0 g) (em0 h) e1U rfl rfl rfl
    ?_ (rdata_U10 (by rw [cdet_dg]; exact mul_ne_zero ha hc) rfl r _ _)
  intro hb t _ _ x
  rw [hbf g hl t x, hbf h hl' t x]
  exact hb x

/-- **A linear second code pair.** -/
theorem rdata_lin1 {U : Code} (hdet : cdet U ≠ 0) (hU0 : U 0 0 ≠ 0) (r : Point 4)
    (g h : Fin 7 → ℝ) (hl : g 4 + g 5 = 0) (hl' : h 4 + h 5 = 0) : RData U r g h := by
  apply rdata_map hdet (l := 1) (l' := 1) (μ := -(U 0 1 / U 0 0)) (ν := 1) zero_le_one one_pos
    one_pos
  have e : mU U 1 (-(U 0 1 / U 0 0)) 1 =
      ![![U 0 0, 0], ![U 1 0, -(U 0 1 / U 0 0) * U 1 0 + 1 * U 1 1]] := by
    funext i j
    fin_cases i <;> fin_cases j
    · show 1 * U 0 0 = U 0 0
      ring
    · show -(U 0 1 / U 0 0) * U 0 0 + 1 * U 0 1 = 0
      field_simp
    · show 1 * U 1 0 = U 1 0
      ring
    · rfl
  rw [e, mG_one, mG_one]
  have hc : -(U 0 1 / U 0 0) * U 1 0 + 1 * U 1 1 ≠ 0 := by
    intro h0
    apply hdet
    have : cdet U = U 0 0 * (-(U 0 1 / U 0 0) * U 1 0 + 1 * U 1 1) := by
      unfold cdet
      field_simp
      ring
    rw [this, h0, mul_zero]
  exact rdata_plin hU0 hc _ g h hl hl'

end MaxCaterpillar.Fiber.WipCode73
