import research.sN.fiber_counts.c64.Collapse

/-! # The collapse theorem -/
set_option autoImplicit false
noncomputable section
namespace MaxCaterpillar.Fiber.C64
open BigOperators Frontier Function
open MaxCaterpillar.Fiber.Count65.Paired

variable {m : ℕ}

/-- Stage 1: move coordinate `p` into coordinate `ip`. -/
def M1 (L : Feat) (ip p : Fin 6) (t : ℝ) (φ : Feat) : Feat :=
  update (update φ p ((1 - t) * φ p)) ip (φ ip + t * (L p / L ip) * φ p)

lemma dot_M1 (L : Feat) (ip p : Fin 6) (hpip : p ≠ ip) (t : ℝ) (φ l : Feat) :
    dot l (M1 L ip p t φ) =
      dot l φ + l p * ((1 - t) * φ p - φ p) + l ip * (t * (L p / L ip) * φ p) := by
  unfold M1
  rw [dot_update_right, dot_update_right, update_noteq hpip.symm]
  ring

lemma inK_M1 (L : Feat) (ip p : Fin 6) (hip : ip = 0 ∨ ip = 1) (hLip : 0 < L ip)
    (hLp : 0 ≤ L p) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (φ : Feat) (hφ : InK φ) :
    InK (M1 L ip p t φ) := by
  unfold M1
  apply inK_update01 _ (inK_scale_coord φ hφ p (1 - t) (by linarith)) ip hip
  exact add_nonneg (hφ.1 ip)
    (mul_nonneg (mul_nonneg h0 (div_nonneg hLp hLip.le)) (hφ.1 p))

lemma M1_one_p (L : Feat) (ip p : Fin 6) (hpip : p ≠ ip) (φ : Feat) :
    M1 L ip p 1 φ p = 0 := by
  unfold M1
  rw [update_noteq hpip, update_same]
  ring

/-- Stage 2: straight contraction onto the two rays `ip`, `im`. -/
def M2 (L : Feat) (ip im : Fin 6) (t : ℝ) (φ' φ : Feat) : Feat :=
  update (update (fun c => (1 - t) * φ' c) ip
    ((1 - t) * φ' ip + t * (dot (posPart L) φ / L ip))) im
    ((1 - t) * φ' im + t * (dot (negPart L) φ / (-L im)))

lemma dot_M2 (L : Feat) (ip im : Fin 6) (hipim : ip ≠ im) (t : ℝ) (φ' φ l : Feat) :
    dot l (M2 L ip im t φ' φ) = (1 - t) * dot l φ' +
      l ip * (t * (dot (posPart L) φ / L ip)) + l im * (t * (dot (negPart L) φ / (-L im))) := by
  unfold M2
  rw [dot_update_right, dot_update_right, update_noteq hipim.symm, dot_smul_right]
  ring

lemma inK_M2 (L : Feat) (ip im p : Fin 6) (hip : ip = 0 ∨ ip = 1) (hLip : 0 < L ip)
    (hLim : L im < 0) (hpip : p ≠ ip) (hfree : KFree im p) (t : ℝ) (h0 : 0 ≤ t)
    (h1 : t ≤ 1) (φ' φ : Feat) (hφ' : InK φ') (hp : φ' p = 0) (hφ : InK φ) :
    InK (M2 L ip im t φ' φ) := by
  unfold M2
  have ht : 0 ≤ 1 - t := by linarith
  have hρ : 0 ≤ dot (posPart L) φ := dot_nonneg _ _ (posPart_nonneg L) hφ.1
  have hν : 0 ≤ dot (negPart L) φ := dot_nonneg _ _ (negPart_nonneg L) hφ.1
  have hf := inK_smul φ' hφ' (1 - t) ht
  have hv1 : 0 ≤ (1 - t) * φ' ip + t * (dot (posPart L) φ / L ip) :=
    add_nonneg (mul_nonneg ht (hφ'.1 ip)) (mul_nonneg h0 (div_nonneg hρ hLip.le))
  have hv2 : 0 ≤ (1 - t) * φ' im + t * (dot (negPart L) φ / (-L im)) :=
    add_nonneg (mul_nonneg ht (hφ'.1 im))
      (mul_nonneg h0 (div_nonneg hν (by linarith)))
  have hg := inK_update01 _ hf ip hip _ hv1
  apply hfree _ hg _ _ hv2
  rw [update_noteq hpip]
  show (1 - t) * φ' p = 0
  rw [hp, mul_zero]

/-- **Collapse.** If the neurons in `S` sum to the linear form `L` on the cone, the
configuration is connected, through exact segments, to the one in which every row of `S`
is replaced by its collapsed row in the span of `posPart L` and `negPart L`. -/
theorem collapse (U : Fin 2 → Fin 2 → ℝ) (W : Fin m → Feat) (w : Fin m → ℝ)
    (hex : ExactK U W w) (S : Finset (Fin m)) (L : Feat) (ip im p : Fin 6)
    (hip : ip = 0 ∨ ip = 1) (hLip : 0 < L ip) (hLim : L im < 0) (hLp : 0 ≤ L p)
    (hpip : p ≠ ip) (hfree : KFree im p)
    (hS : ∀ φ, InK φ → ∑ k in S, w k * relu (dot (W k) φ) = dot L φ) :
    Conn U (W, w)
      (fun k => if k ∈ S then colRow L (W k ip / L ip) (W k im / (-L im)) else W k, w) := by
  classical
  have hipim : ip ≠ im := by
    rintro rfl
    linarith
  have hLr : L ip * (L p / L ip) = L p := mul_div_cancel' _ hLip.ne'
  -- stage 1
  have c1 : Conn U (W, w)
      (fun k => if k ∈ S then update (W k) p (L p / L ip * W k ip) else W k, w) := by
    apply conn_transport U W w hex S _ W (fun k hk => if_neg hk) L hS hS (M1 L ip p)
    intro t h0 h1 φ hφ
    refine ⟨inK_M1 L ip p hip hLip hLp t h0 h1 φ hφ, ?_, ?_⟩
    · rw [dot_M1 L ip p hpip]
      linear_combination (t * φ p) * hLr
    · intro k hk
      rw [dot_M1 L ip p hpip, if_pos hk, dot_update_left]
      ring
  have hex1 := c1.exact_iff'.mp hex
  have hM3 : ∀ φ, ∀ k ∈ S,
      dot (update (W k) p (L p / L ip * W k ip)) φ = dot (W k) (M1 L ip p 1 φ) := by
    intro φ k _
    rw [dot_M1 L ip p hpip, dot_update_left]
    ring
  have hML : ∀ φ, dot L (M1 L ip p 1 φ) = dot L φ := by
    intro φ
    rw [dot_M1 L ip p hpip]
    linear_combination (φ p) * hLr
  have hS1 : ∀ φ, InK φ → ∑ k in S, w k * relu (dot ((fun k =>
      if k ∈ S then update (W k) p (L p / L ip * W k ip) else W k) k) φ) = dot L φ := by
    intro φ hφ
    have hK := inK_M1 L ip p hip hLip hLp 1 zero_le_one le_rfl φ hφ
    calc _ = ∑ k in S, w k * relu (dot (W k) (M1 L ip p 1 φ)) := by
          apply Finset.sum_congr rfl
          intro k hk
          show w k * relu (dot (if k ∈ S then update (W k) p (L p / L ip * W k ip)
            else W k) φ) = _
          rw [if_pos hk, hM3 φ k hk]
      _ = dot L (M1 L ip p 1 φ) := hS _ hK
      _ = dot L φ := hML φ
  -- stage 2
  have c2 : Conn U
      (fun k => if k ∈ S then update (W k) p (L p / L ip * W k ip) else W k, w)
      (fun k => if k ∈ S then colRow L (W k ip / L ip) (W k im / (-L im)) else W k, w) := by
    apply conn_transport U _ w hex1 S _ W _ L hS1 hS
      (fun t φ => M2 L ip im t (M1 L ip p 1 φ) φ)
    · intro t h0 h1 φ hφ
      have hK := inK_M1 L ip p hip hLip hLp 1 zero_le_one le_rfl φ hφ
      refine ⟨inK_M2 L ip im p hip hLip hLim hpip hfree t h0 h1 _ φ hK
        (M1_one_p L ip p hpip φ) hφ, ?_, ?_⟩
      · rw [dot_M2 L ip im hipim]
        have a1 : L ip * (dot (posPart L) φ / L ip) = dot (posPart L) φ :=
          mul_div_cancel' _ hLip.ne'
        have a2 : L im * (dot (negPart L) φ / (-L im)) = -dot (negPart L) φ := by
          rw [div_neg, mul_neg, mul_div_cancel' _ hLim.ne]
        have a3 := dot_posPart_sub L φ
        linear_combination (1 - t) * hML φ + t * a1 + t * a2 + t * a3
      · intro k hk
        show dot (if k ∈ S then update (W k) p (L p / L ip * W k ip) else W k) φ +
          t * (dot (if k ∈ S then colRow L (W k ip / L ip) (W k im / (-L im)) else W k) φ -
            dot (if k ∈ S then update (W k) p (L p / L ip * W k ip) else W k) φ) = _
        rw [dot_M2 L ip im hipim, if_pos hk, if_pos hk, hM3 φ k hk, dot_colRow]
        ring
    · intro k hk
      show (if k ∈ S then colRow L (W k ip / L ip) (W k im / (-L im)) else W k) =
        (if k ∈ S then update (W k) p (L p / L ip * W k ip) else W k)
      rw [if_neg hk, if_neg hk]
  exact c1.trans c2

/-- Every point of the quadrant is the pair of values of the positive and negative part
of `L` at a cone point. -/
lemma quadrant_point (L : Feat) (ip im p : Fin 6) (hip : ip = 0 ∨ ip = 1) (hLip : 0 < L ip)
    (hLim : L im < 0) (hpip : p ≠ ip) (hfree : KFree im p) (ρ ν : ℝ) (hρ : 0 ≤ ρ)
    (hν : 0 ≤ ν) :
    ∃ φ, InK φ ∧ dot (posPart L) φ = ρ ∧ dot (negPart L) φ = ν := by
  have hipim : ip ≠ im := by
    rintro rfl
    linarith
  refine ⟨update (update 0 ip (ρ / L ip)) im (ν / (-L im)), ?_, ?_, ?_⟩
  · apply hfree _ (inK_update01 _ inK_zero ip hip _ (div_nonneg hρ hLip.le)) _ _
      (div_nonneg hν (by linarith))
    rw [update_noteq hpip]
    rfl
  · rw [dot_update_right, dot_update_right, update_noteq hipim.symm]
    have e1 : posPart L ip = L ip := max_eq_left hLip.le
    have e2 : posPart L im = 0 := max_eq_right hLim.le
    have e0 : dot (posPart L) 0 = 0 := by simp [dot]
    rw [e1, e2, e0]
    simp only [Pi.zero_apply, sub_zero, zero_mul, add_zero, zero_add]
    exact mul_div_cancel' _ hLip.ne'
  · rw [dot_update_right, dot_update_right, update_noteq hipim.symm]
    have e1 : negPart L ip = 0 := max_eq_right (by linarith)
    have e2 : negPart L im = -L im := max_eq_left (by linarith)
    have e0 : dot (negPart L) 0 = 0 := by simp [dot]
    rw [e1, e2, e0]
    simp only [Pi.zero_apply, sub_zero, zero_mul, add_zero, zero_add]
    exact mul_div_cancel' _ (by linarith : -L im ≠ 0)

#print axioms collapse
end MaxCaterpillar.Fiber.C64
