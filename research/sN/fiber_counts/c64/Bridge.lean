import research.sN.fiber_counts.c64.KMain
import research.sN.fiber_padding.Max4General
import MaxCaterpillar.Fiber.Count65.Paired.CodeEndpointPositive
import MaxCaterpillar.Fiber.Count65.Paired.CodeEndpointReflection
import MaxCaterpillar.Fiber.BiasQuotient

/-! # From configurations to the genuine symmetry quotient of the (6,4) fiber -/
set_option autoImplicit false
noncomputable section
namespace MaxCaterpillar.Fiber.C64
open BigOperators Frontier Function
open MaxCaterpillar.Fiber.Count65.Paired

/-- The exact zero-bias network of a configuration. -/
def cfgPt (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) (W : Fin 4 → Feat) (w : Fin 4 → ℝ)
    (hex : ExactK U W w) : ZeroBiasFiber 4 6 4 :=
  ⟨⟨cfgNet U W w, (exact_iff U hU W w).mpr hex⟩, ⟨rfl, rfl, rfl⟩⟩

def cfgQ (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) (W : Fin 4 → Feat) (w : Fin 4 → ℝ)
    (hex : ExactK U W w) : ZeroBiasSymmetryQuotient 4 6 4 :=
  Quotient.mk (zeroBiasSymmetrySetoid 4 6 4) (cfgPt U hU W w hex)

lemma cfgQ_congr (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) {W W' : Fin 4 → Feat}
    {w w' : Fin 4 → ℝ} (hW : W = W') (hw : w = w') (h : ExactK U W w)
    (h' : ExactK U W' w') : cfgQ U hU W w h = cfgQ U hU W' w' h' := by
  subst hW
  subst hw
  rfl

lemma continuous_segNet (U : Fin 2 → Fin 2 → ℝ) (W W' : Fin 4 → Feat) (w w' : Fin 4 → ℝ) :
    Continuous (fun t : unitInterval => cfgNet U (segW W W' (t:ℝ)) (segw w w' (t:ℝ))) := by
  apply (continuous_network_iff _).mpr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Continuous (fun _ : unitInterval => pairedRows U)
    exact continuous_const
  · show Continuous (fun _ : unitInterval => (0 : Fin 6 → ℝ))
    exact continuous_const
  · show Continuous (fun t : unitInterval => segW W W' (t:ℝ))
    apply continuous_pi
    intro k
    apply continuous_pi
    intro j
    show Continuous (fun t : unitInterval => W k j + (t:ℝ) * (W' k j - W k j))
    exact continuous_const.add (continuous_subtype_val.mul continuous_const)
  · show Continuous (fun _ : unitInterval => (0 : Fin 4 → ℝ))
    exact continuous_const
  · show Continuous (fun t : unitInterval => segw w w' (t:ℝ))
    apply continuous_pi
    intro k
    show Continuous (fun t : unitInterval => w k + (t:ℝ) * (w' k - w k))
    exact continuous_const.add (continuous_subtype_val.mul continuous_const)
  · show Continuous (fun _ : unitInterval => (0 : ℝ))
    exact continuous_const

lemma step_joined (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) {c c' : Cfg 4}
    (h : Step U c c') (hex : ExactK U c.1 c.2) (hex' : ExactK U c'.1 c'.2) :
    Joined (cfgQ U hU c.1 c.2 hex) (cfgQ U hU c'.1 c'.2 hex') := by
  cases h with
  | seg W W' w w' hseg =>
    have hpt : Continuous (fun t : unitInterval =>
        cfgPt U hU (segW W W' (t:ℝ)) (segw w w' (t:ℝ)) (hseg t t.2.1 t.2.2)) :=
      ((continuous_segNet U W W' w w').subtype_mk _).subtype_mk _
    refine ⟨{ toFun := fun t => cfgQ U hU (segW W W' (t:ℝ)) (segw w w' (t:ℝ))
                (hseg t t.2.1 t.2.2),
              continuous_toFun := ?_, source' := ?_, target' := ?_ }⟩
    · exact continuous_quotient_mk'.comp hpt
    · exact cfgQ_congr U hU (segW_zero W W') (segw_zero w w') _ _
    · exact cfgQ_congr U hU (segW_one W W') (segw_one w w') _ _
  | perm W w σ =>
    have e : cfgQ U hU W w hex = cfgQ U hU _ _ hex' := by
      apply Quotient.sound
      change EqvGen SymmetryStep (cfgPt U hU W w hex).val (cfgPt U hU _ _ hex').val
      have hs := SymmetryStep.hidden (cfgPt U hU W w hex).val (Equiv.refl _) σ
      have he : permuteHiddenFiber (Equiv.refl _) σ (cfgPt U hU W w hex).val =
          (cfgPt U hU _ _ hex').val := Subtype.ext rfl
      rw [he] at hs
      exact EqvGen.rel _ _ hs
    rw [e]
  | scale W w s hs =>
    have e : cfgQ U hU W w hex = cfgQ U hU _ _ hex' := by
      apply Quotient.sound
      change EqvGen SymmetryStep (cfgPt U hU W w hex).val (cfgPt U hU _ _ hex').val
      have hst := SymmetryStep.second (cfgPt U hU W w hex).val s hs
      have he : scaleSecondFiber s hs (cfgPt U hU W w hex).val =
          (cfgPt U hU _ _ hex').val :=
        Subtype.ext (cfgNet_of_zeroBias (scaleSecond (cfgNet U W w) s) U rfl
          ⟨rfl, by funext k; show s k * (0:ℝ) = 0; exact mul_zero _, rfl⟩)
      rw [he] at hst
      exact EqvGen.rel _ _ hst
    rw [e]

lemma conn_joined (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) {c c' : Cfg 4}
    (h : Conn U c c') : ∀ (hex : ExactK U c.1 c.2) (hex' : ExactK U c'.1 c'.2),
    Joined (cfgQ U hU c.1 c.2 hex) (cfgQ U hU c'.1 c'.2 hex') := by
  induction h with
  | rel a b hab => exact fun hex hex' => step_joined U hU hab hex hex'
  | refl a => exact fun _ _ => Joined.refl _
  | symm a b _ ih => exact fun hex hex' => (ih hex' hex).symm
  | trans a b c hab _ ih1 ih2 =>
    intro hex hex'
    have hb : ExactK U b.1 b.2 := (Conn.exact_iff' (U := U) hab).mp hex
    exact (ih1 hex hb).trans (ih2 hb hex')

/-- Every zero-bias exact (6,4) network has, in the symmetry quotient, a representative
whose first layer is the paired matrix of an invertible code. -/
theorem normalized_rep4 (x : ZeroBiasFiber 4 6 4) :
    ∃ U : Fin 2 → Fin 2 → ℝ, codeDet U ≠ 0 ∧
      ∃ y : ZeroBiasFiber 4 6 4, y.val.val.W₁ = pairedRows U ∧
        Quotient.mk (zeroBiasSymmetrySetoid 4 6 4) x =
          Quotient.mk (zeroBiasSymmetrySetoid 4 6 4) y := by
  classical
  obtain ⟨a, b, c, d, had, s, hs, p, q, hrows⟩ :=
    MaxCaterpillar.Fiber.Padding.max4_6_4_paired x.val.val x.val.property
  let U : Fin 2 → Fin 2 → ℝ := ![![a, b], ![c, d]]
  have hdet : codeDet U ≠ 0 := by simpa [U, codeDet] using had
  let invs : Fin 6 → ℝ := fun j => (s j)⁻¹
  have hpos : ∀ j, 0 < invs j := fun j => inv_pos.mpr (hs j)
  let scaled := scaleFirstFiber invs hpos x.val
  let hidden := permuteHiddenFiber p.symm (Equiv.refl _) scaled
  let normal := permuteInputsFiber q.symm hidden
  have hfirst : normal.val.W₁ = pairedRows U := by
    funext j i
    change (s (p.symm j))⁻¹ * x.val.val.W₁ (p.symm j) (q.symm i) = pairedRows U j i
    rw [hrows]
    simp only [p.apply_symm_apply, q.apply_symm_apply]
    rw [← mul_assoc, inv_mul_cancel (ne_of_gt (hs (p.symm j))), one_mul]
    rfl
  have hzero : normal.val.HasZeroBiases := by
    rcases x.property with ⟨hb1, hb2, hb3⟩
    refine ⟨?_, ?_, ?_⟩
    · funext j
      change (s (p.symm j))⁻¹ * x.val.val.b₁ (p.symm j) = 0
      rw [hb1]
      simp
    · funext k
      change x.val.val.b₂ k = 0
      rw [hb2]
      rfl
    · change x.val.val.b₃ = 0
      exact hb3
  let y : ZeroBiasFiber 4 6 4 := ⟨normal, hzero⟩
  refine ⟨U, hdet, y, hfirst, ?_⟩
  apply Quotient.sound
  change EqvGen SymmetryStep x.val normal
  exact EqvGen.trans _ _ _
    (EqvGen.rel _ _ (SymmetryStep.first x.val invs hpos))
    (EqvGen.trans _ _ _
      (EqvGen.rel _ _ (SymmetryStep.hidden scaled p.symm (Equiv.refl _)))
      (EqvGen.rel _ _ (SymmetryStep.input hidden q.symm)))

lemma epos_exact (U : Fin 2 → Fin 2 → ℝ) : ExactK U (Epos U).1 (Epos U).2 := by
  intro φ _
  unfold KSum
  rw [Fin.sum_univ_four, target_eq_pos]
  show 1 * relu (dot (comparisonRow U) φ) + 1 * relu (dot (baselineRow U) φ) +
    -1 * relu (dot (-baselineRow U) φ) + 0 * relu (dot (0 : Feat) φ) = _
  rw [dot_neg]
  have h2 := relu_sub_relu_neg (dot (baselineRow U) φ)
  linear_combination h2

/-- The class of the signed endpoint over the code `U`. -/
def EposQ (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) : ZeroBiasSymmetryQuotient 4 6 4 :=
  cfgQ U hU (Epos U).1 (Epos U).2 (epos_exact U)

lemma continuous_EposQ :
    Continuous (fun U : PositiveCode => EposQ U.val U.property.ne') := by
  have hne : ∀ U : PositiveCode, codeDet U.val ≠ 0 := fun U => U.property.ne'
  have hnet : Continuous (fun U : PositiveCode =>
      cfgNet U.val (Epos U.val).1 (Epos U.val).2) := by
    apply (continuous_network_iff _).mpr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((continuous_network_iff _).mp (continuous_pairedMinimalNet_of
        (fun U : PositiveCode => U.val) continuous_subtype_val hne)).1
    · show Continuous (fun _ : PositiveCode => (0 : Fin 6 → ℝ))
      exact continuous_const
    · show Continuous (fun U : PositiveCode =>
        (![comparisonRow U.val, baselineRow U.val, -baselineRow U.val, 0] : Fin 4 → Feat))
      apply continuous_pi
      intro k
      fin_cases k
      · exact continuous_comparisonRow_of (fun U : PositiveCode => U.val)
          continuous_subtype_val hne
      · exact continuous_baselineRow_of (fun U : PositiveCode => U.val)
          continuous_subtype_val hne
      · exact (continuous_baselineRow_of (fun U : PositiveCode => U.val)
          continuous_subtype_val hne).neg
      · exact continuous_const
    · show Continuous (fun _ : PositiveCode => (0 : Fin 4 → ℝ))
      exact continuous_const
    · show Continuous (fun _ : PositiveCode => (![1, 1, -1, 0] : Fin 4 → ℝ))
      exact continuous_const
    · show Continuous (fun _ : PositiveCode => (0 : ℝ))
      exact continuous_const
  have hpt : Continuous (fun U : PositiveCode =>
      cfgPt U.val U.property.ne' (Epos U.val).1 (Epos U.val).2 (epos_exact U.val)) :=
    (hnet.subtype_mk _).subtype_mk _
  exact continuous_quotient_mk'.comp hpt

lemma EposQ_reverse (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0)
    (hU' : codeDet (reverseCode U) ≠ 0) : EposQ (reverseCode U) hU' = EposQ U hU := by
  apply Quotient.sound
  change EqvGen SymmetryStep
    (cfgPt (reverseCode U) hU' _ _ (epos_exact (reverseCode U))).val
    (cfgPt U hU _ _ (epos_exact U)).val
  have hs := SymmetryStep.hidden (cfgPt U hU _ _ (epos_exact U)).val
    (Equiv.swap (4 : Fin 6) 5) (Equiv.refl _)
  have h1 := cfgNet_of_zeroBias (permuteHidden (cfgNet U (Epos U).1 (Epos U).2)
    (Equiv.swap (4 : Fin 6) 5) (Equiv.refl _)) (reverseCode U)
    (by rw [pairedRows_reverseCode]; rfl) ⟨rfl, rfl, rfl⟩
  have hW2 : (permuteHidden (cfgNet U (Epos U).1 (Epos U).2)
      (Equiv.swap (4 : Fin 6) 5) (Equiv.refl _)).W₂ = (Epos (reverseCode U)).1 := by
    funext k
    fin_cases k
    · exact (comparisonRow_reverseCode U).symm
    · exact (baselineRow_reverseCode U).symm
    · show (fun j => (-baselineRow U) (Equiv.swap (4 : Fin 6) 5 j)) =
        -baselineRow (reverseCode U)
      rw [baselineRow_reverseCode]
      rfl
    · rfl
  have hw3 : (permuteHidden (cfgNet U (Epos U).1 (Epos U).2)
      (Equiv.swap (4 : Fin 6) 5) (Equiv.refl _)).w₃ = (Epos (reverseCode U)).2 := rfl
  rw [hW2, hw3] at h1
  have he : permuteHiddenFiber (Equiv.swap (4 : Fin 6) 5) (Equiv.refl _)
      (cfgPt U hU _ _ (epos_exact U)).val =
      (cfgPt (reverseCode U) hU' _ _ (epos_exact (reverseCode U))).val := Subtype.ext h1
  rw [he] at hs
  exact EqvGen.symm _ _ (EqvGen.rel _ _ hs)

lemma identityCode_ne : codeDet identityCode ≠ 0 := by
  rw [identityCode_det]
  norm_num

lemma epos_joined_pos (U V : Fin 2 → Fin 2 → ℝ) (hU : 0 < codeDet U) (hV : 0 < codeDet V) :
    Joined (EposQ U hU.ne') (EposQ V hV.ne') := by
  letI := positiveCode_pathConnected
  exact ⟨(PathConnectedSpace.somePath (⟨U, hU⟩ : PositiveCode) ⟨V, hV⟩).map
    continuous_EposQ⟩

lemma epos_joined_id (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) :
    Joined (EposQ U hU) (EposQ identityCode identityCode_ne) := by
  have hid : 0 < codeDet identityCode := by
    rw [identityCode_det]
    norm_num
  rcases lt_or_gt_of_ne hU with h | h
  · have h' : 0 < codeDet (reverseCode U) := by
      rw [codeDet_reverseCode]
      linarith
    rw [← EposQ_reverse U hU h'.ne']
    exact epos_joined_pos _ _ h' hid
  · exact epos_joined_pos _ _ h hid

/-- Every point of the zero-bias symmetry quotient is joined to the canonical endpoint. -/
theorem quotient_joined_base (z : ZeroBiasSymmetryQuotient 4 6 4) :
    Joined z (EposQ identityCode identityCode_ne) := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  obtain ⟨U, hU, y, hW, hxy⟩ := normalized_rep4 x
  rw [hxy]
  have hnet := cfgNet_of_zeroBias y.val.val U hW y.property
  have hex : ExactK U y.val.val.W₂ y.val.val.w₃ :=
    (exact_iff U hU _ _).mp (by rw [← hnet]; exact y.val.property)
  have ey : y = cfgPt U hU _ _ hex := Subtype.ext (Subtype.ext hnet)
  have h1 : Joined (Quotient.mk (zeroBiasSymmetrySetoid 4 6 4) (cfgPt U hU _ _ hex))
      (EposQ U hU) :=
    conn_joined U hU (conn_Epos U hU _ _ hex) hex (epos_exact U)
  rw [← ey] at h1
  exact h1.trans (epos_joined_id U hU)

#print axioms quotient_joined_base
end MaxCaterpillar.Fiber.C64
