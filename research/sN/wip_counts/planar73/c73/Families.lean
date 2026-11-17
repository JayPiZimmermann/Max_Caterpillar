import research.sN.wip_counts.planar73.c73.Bridge

/-! # The explicit (6,3) families and their paddings at (7,3) and (8,3)

`Fiber.signedSlackNet c` (`c ≤ 1`), `Fiber.splitNet z` (`z ≥ 0`) and `Fiber.hybridNet ℓ μ`
(`1 ≤ ℓ`, `μ ≤ 0`) are the exact families of `MaxCaterpillar/Fiber/Minimal63.lean`. Inside
the (6,3) exact fiber each signed network is joined to `maxFourNet` and each split or
hybrid network is joined to `splitNet 0`. After padding with one first-hidden-layer neuron
all of them are joined to each other (`Bridge.lean`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73.C73

open BigOperators Frontier MaxCaterpillar.Fiber.Padding

/-- A continuous curve of networks which is exact on `[0,1]` joins its endpoints inside the
exact fiber. -/
theorem joined_curve {N h₁ h₂ : ℕ} [NeZero N] (γ : ℝ → Network N h₁ h₂) (hγ : Continuous γ)
    (hex : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x, (γ t).eval x = Maximum N x)
    (a b : ExactFiber N h₁ h₂) (ha : γ 0 = a.val) (hb : γ 1 = b.val) : Joined a b := by
  refine ⟨{ toFun := fun t => (⟨γ t, hex t t.2.1 t.2.2⟩ : ExactFiber N h₁ h₂)
            continuous_toFun := ?_
            source' := Subtype.ext ha
            target' := Subtype.ext hb }⟩
  exact (hγ.comp continuous_subtype_val).subtype_mk _

theorem continuous_pairedNet {X : Type*} [TopologicalSpace X] {g h : X → Fin 6 → ℝ}
    (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun t => pairedNet (g t) (h t)) := by
  apply (continuous_network_iff _).2
  refine ⟨continuous_const, continuous_const, ?_, continuous_const, continuous_const,
    continuous_const⟩
  apply continuous_pi
  intro k
  simp only [pairedNet]
  fin_cases k
  · exact hg
  · exact hh
  · exact continuous_const

/-- The signed base point `Frontier.maxFourNet = signedSlackNet 0`. -/
noncomputable def sgn63 : ExactFiber 4 6 3 := ⟨maxFourNet, maxFourNet_eval⟩

/-- The split base point `splitNet 0`. -/
noncomputable def spl63 : ExactFiber 4 6 3 := ⟨splitNet 0, splitNet_eval 0 (fun _ => le_rfl)⟩

theorem joined_signedSlack (c : ℝ) (hc : c ≤ 1) :
    Joined (⟨signedSlackNet c, signedSlackNet_eval c hc⟩ : ExactFiber 4 6 3) sgn63 := by
  refine (joined_curve (fun t => signedSlackNet (t * c)) ?_ ?_ sgn63 _ ?_ ?_).symm
  · unfold signedSlackNet
    exact continuous_pairedNet continuous_const
      (continuous_vec6 continuous_const continuous_const continuous_const continuous_const
        ((continuous_id.mul continuous_const).sub continuous_const) continuous_const)
  · intro t h0 h1
    refine signedSlackNet_eval (t * c) ?_
    rcases le_total 0 c with h | h
    · have := mul_le_mul h1 hc h zero_le_one
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos h0 h
      linarith
  · show signedSlackNet (0 * c) = maxFourNet
    rw [zero_mul, signedSlackNet_zero]
    rfl
  · show signedSlackNet (1 * c) = signedSlackNet c
    rw [one_mul]

theorem joined_split (z : Fin 6 → ℝ) (hz : ∀ j, 0 ≤ z j) :
    Joined (⟨splitNet z, splitNet_eval z hz⟩ : ExactFiber 4 6 3) spl63 := by
  refine (joined_curve (fun t => splitNet (t • z)) ?_ ?_ spl63 _ ?_ ?_).symm
  · have hs : Continuous fun t : ℝ => t • z := continuous_id.smul continuous_const
    unfold splitNet
    exact continuous_pairedNet
      (continuous_pi fun j => continuous_const.add ((continuous_apply j).comp hs))
      (continuous_pi fun j => continuous_const.add ((continuous_apply j).comp hs))
  · intro t h0 _
    exact splitNet_eval (t • z) (fun j => mul_nonneg h0 (hz j))
  · show splitNet ((0 : ℝ) • z) = splitNet 0
    rw [zero_smul]
  · show splitNet ((1 : ℝ) • z) = splitNet z
    rw [one_smul]

theorem joined_hybrid (ell μ : ℝ) (hell : 1 ≤ ell) (hμ : μ ≤ 0) :
    Joined (⟨hybridNet ell μ, hybridNet_eval ell μ hell hμ⟩ : ExactFiber 4 6 3) spl63 := by
  refine (joined_curve (fun t => hybridNet (1 + t * (ell - 1)) (t * μ)) ?_ ?_ spl63 _ ?_ ?_).symm
  · unfold hybridNet
    have hl : Continuous fun t : ℝ => 1 + t * (ell - 1) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact continuous_pairedNet
      (continuous_vec6 continuous_const continuous_const continuous_const continuous_const
        continuous_const (hl.sub continuous_const))
      (continuous_vec6 continuous_const continuous_const continuous_const continuous_const
        (continuous_id.mul continuous_const) hl)
  · intro t h0 _
    refine hybridNet_eval _ _ ?_ (mul_nonpos_of_nonneg_of_nonpos h0 hμ)
    have := mul_nonneg h0 (sub_nonneg.mpr hell)
    linarith
  · show hybridNet (1 + 0 * (ell - 1)) (0 * μ) = splitNet 0
    rw [zero_mul, zero_mul, add_zero, hybridNet_one, splitNet_zero]
    rfl
  · show hybridNet (1 + 1 * (ell - 1)) (1 * μ) = hybridNet ell μ
    rw [one_mul, one_mul, add_sub_cancel'_right]

/-! ## After padding -/

/-- **Bridge at (7,3).** The paddings of `maxFourNet` (signed) and of `splitNet 0` (split)
are joined by a path inside the exact fiber of widths (7,3). -/
theorem joined_pad_sgn_spl : Joined (padFiber 1 sgn63) (padFiber 1 spl63) := by
  have h := joined_signed_split_7_3
  have e1 : paired7Fiber 0 gS hS 0 0 (base_seg1 0) = padFiber 1 sgn63 :=
    Subtype.ext (paired7_zero gS hS)
  have e2 : paired7Fiber 0 gP hP 0 0 (baseExact_of_pairedNet 0 (by
      rw [← splitNet_zero]; exact splitNet_eval 0 (fun _ => le_rfl))) = padFiber 1 spl63 :=
    Subtype.ext ((paired7_zero gP hP).trans (by rw [← splitNet_zero]; rfl))
  rw [e1, e2] at h
  exact h

/-- Membership in one of the three explicit exact (6,3) families. -/
inductive InFamily : Network 4 6 3 → Prop
  | signed (c : ℝ) (hc : c ≤ 1) : InFamily (signedSlackNet c)
  | split (z : Fin 6 → ℝ) (hz : ∀ j, 0 ≤ z j) : InFamily (splitNet z)
  | hybrid (ell μ : ℝ) (hell : 1 ≤ ell) (hμ : μ ≤ 0) : InFamily (hybridNet ell μ)

theorem InFamily.exact {net : Network 4 6 3} (h : InFamily net) :
    ∀ x, net.eval x = Maximum 4 x := by
  cases h with
  | signed c hc => exact signedSlackNet_eval c hc
  | split z hz => exact splitNet_eval z hz
  | hybrid ell μ hell hμ => exact hybridNet_eval ell μ hell hμ

/-- Every member of the three families is joined, after padding, to the padded
`maxFourNet` inside the exact fiber of widths (7,3). -/
theorem joined_pad_family (a : ExactFiber 4 6 3) (ha : InFamily a.val) :
    Joined (padFiber 1 a) (padFiber 1 sgn63) := by
  obtain ⟨net, hnet⟩ := a
  cases ha with
  | signed c hc => exact joined_padFiber 1 (joined_signedSlack c hc)
  | split z hz => exact (joined_padFiber 1 (joined_split z hz)).trans joined_pad_sgn_spl.symm
  | hybrid ell μ hell hμ =>
      exact (joined_padFiber 1 (joined_hybrid ell μ hell hμ)).trans joined_pad_sgn_spl.symm

/-- The same at widths (8,3). -/
theorem joined_pad_pad_family (a : ExactFiber 4 6 3) (ha : InFamily a.val) :
    Joined (padFiber 1 (padFiber 1 a)) (padFiber 1 (padFiber 1 sgn63)) :=
  joined_padFiber 1 (joined_pad_family a ha)

end MaxCaterpillar.Fiber.WipPlanar73.C73
