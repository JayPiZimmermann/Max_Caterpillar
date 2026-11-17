import research.sN.fiber_counts.c64.Conn

/-! # Collapsing a set of neurons whose sum is a linear form

If the neurons in `S` sum to a linear form `L` on the feature cone, their rows can be
moved along exact segments to rows in the span of the positive and negative parts of `L`.
The segments are compositions of the rows with linear self-maps of the cone fixing `L`.
-/
set_option autoImplicit false
noncomputable section
namespace MaxCaterpillar.Fiber.C64
open BigOperators Frontier Function
open MaxCaterpillar.Fiber.Count65.Paired

variable {m : ℕ}

def posPart (L : Feat) : Feat := fun c => max (L c) 0
def negPart (L : Feat) : Feat := fun c => max (-L c) 0

lemma posPart_nonneg (L : Feat) (c : Fin 6) : 0 ≤ posPart L c := le_max_right _ _
lemma negPart_nonneg (L : Feat) (c : Fin 6) : 0 ≤ negPart L c := le_max_right _ _

lemma posPart_sub_negPart (L : Feat) (c : Fin 6) : posPart L c - negPart L c = L c := by
  unfold posPart negPart
  rcases le_total 0 (L c) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring

lemma dot_posPart_sub (L φ : Feat) : dot (posPart L) φ - dot (negPart L) φ = dot L φ := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [← posPart_sub_negPart L c]
  ring

lemma dot_nonneg (l φ : Feat) (hl : ∀ c, 0 ≤ l c) (hφ : ∀ c, 0 ≤ φ c) : 0 ≤ dot l φ :=
  Finset.sum_nonneg (fun c _ => mul_nonneg (hl c) (hφ c))

/-- A row in the span of the positive and the negative part of `L`. -/
def colRow (L : Feat) (x y : ℝ) : Feat := fun c => x * posPart L c + y * negPart L c

lemma dot_colRow (L : Feat) (x y : ℝ) (φ : Feat) :
    dot (colRow L x y) φ = x * dot (posPart L) φ + y * dot (negPart L) φ := by
  unfold dot colRow
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  ring

lemma dot_update_left (l : Feat) (c : Fin 6) (v : ℝ) (φ : Feat) :
    dot (update l c v) φ = dot l φ + (v - l c) * φ c := by
  have h : ∀ j, update l c v j * φ j =
      l j * φ j + (if j = c then (v - l c) * φ c else 0) := by
    intro j
    by_cases hj : j = c
    · subst hj
      rw [update_same, if_pos rfl]
      ring
    · rw [update_noteq hj, if_neg hj, add_zero]
  unfold dot
  simp only [h, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ c (fun _ => (v - l c) * φ c), if_pos (Finset.mem_univ c)]

lemma dot_update_right (l φ : Feat) (c : Fin 6) (v : ℝ) :
    dot l (update φ c v) = dot l φ + l c * (v - φ c) := by
  have h : ∀ j, l j * update φ c v j =
      l j * φ j + (if j = c then l c * (v - φ c) else 0) := by
    intro j
    by_cases hj : j = c
    · subst hj
      rw [update_same, if_pos rfl]
      ring
    · rw [update_noteq hj, if_neg hj, add_zero]
  unfold dot
  simp only [h, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ c (fun _ => l c * (v - φ c)), if_pos (Finset.mem_univ c)]

lemma dot_smul_right (l φ : Feat) (s : ℝ) : dot l (fun c => s * φ c) = s * dot l φ := by
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

lemma inK_zero : InK (0 : Feat) := by
  refine ⟨fun j => le_rfl, ?_, ?_⟩ <;> simp

lemma inK_smul (φ : Feat) (h : InK φ) (s : ℝ) (hs : 0 ≤ s) : InK (fun c => s * φ c) := by
  refine ⟨fun j => mul_nonneg hs (h.1 j), ?_, ?_⟩
  · show s * φ 2 * (s * φ 3) = 0
    have := h.2.1
    linear_combination (s * s) * this
  · show s * φ 4 * (s * φ 5) = 0
    have := h.2.2
    linear_combination (s * s) * this

lemma inK_update01 (φ : Feat) (h : InK φ) (i : Fin 6) (hi : i = 0 ∨ i = 1) (v : ℝ)
    (hv : 0 ≤ v) : InK (update φ i v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst hj
      rw [update_same]
      exact hv
    · rw [update_noteq hj]
      exact h.1 j
  · rcases hi with rfl | rfl
    · rw [update_noteq (by decide : (2 : Fin 6) ≠ 0), update_noteq (by decide : (3 : Fin 6) ≠ 0)]
      exact h.2.1
    · rw [update_noteq (by decide : (2 : Fin 6) ≠ 1), update_noteq (by decide : (3 : Fin 6) ≠ 1)]
      exact h.2.1
  · rcases hi with rfl | rfl
    · rw [update_noteq (by decide : (4 : Fin 6) ≠ 0), update_noteq (by decide : (5 : Fin 6) ≠ 0)]
      exact h.2.2
    · rw [update_noteq (by decide : (4 : Fin 6) ≠ 1), update_noteq (by decide : (5 : Fin 6) ≠ 1)]
      exact h.2.2

lemma update_scale_val (φ : Feat) (p : Fin 6) (s : ℝ) (c : Fin 6) :
    update φ p (s * φ p) c = (if c = p then s else 1) * φ c := by
  by_cases hc : c = p
  · subst hc
    rw [update_same, if_pos rfl]
  · rw [update_noteq hc, if_neg hc, one_mul]

lemma inK_scale_coord (φ : Feat) (h : InK φ) (p : Fin 6) (s : ℝ) (hs : 0 ≤ s) :
    InK (update φ p (s * φ p)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [update_scale_val]
    apply mul_nonneg _ (h.1 j)
    split_ifs
    · exact hs
    · exact zero_le_one
  · rw [update_scale_val, update_scale_val]
    have := h.2.1
    linear_combination ((if (2 : Fin 6) = p then s else 1) * (if (3 : Fin 6) = p then s else 1)) * this
  · rw [update_scale_val, update_scale_val]
    have := h.2.2
    linear_combination ((if (4 : Fin 6) = p then s else 1) * (if (5 : Fin 6) = p then s else 1)) * this

/-- Coordinate `im` may be increased on cone points whose coordinate `p` vanishes. -/
def KFree (im p : Fin 6) : Prop :=
  ∀ φ : Feat, InK φ → φ p = 0 → ∀ v : ℝ, 0 ≤ v → InK (update φ im v)

lemma kFree_01 (im p : Fin 6) (h : im = 0 ∨ im = 1) : KFree im p :=
  fun φ hφ _ v hv => inK_update01 φ hφ im h v hv

lemma kFree_nonneg (φ : Feat) (hφ : InK φ) (i : Fin 6) (v : ℝ) (hv : 0 ≤ v) (j : Fin 6) :
    0 ≤ update φ i v j := by
  by_cases hj : j = i
  · subst hj
    rw [update_same]
    exact hv
  · rw [update_noteq hj]
    exact hφ.1 j

lemma kFree_23 : KFree 2 3 := by
  intro φ hφ h3 v hv
  refine ⟨kFree_nonneg φ hφ 2 v hv, ?_, ?_⟩
  · rw [update_noteq (by decide : (3 : Fin 6) ≠ 2), h3, mul_zero]
  · rw [update_noteq (by decide : (4 : Fin 6) ≠ 2), update_noteq (by decide : (5 : Fin 6) ≠ 2)]
    exact hφ.2.2

lemma kFree_32 : KFree 3 2 := by
  intro φ hφ h2 v hv
  refine ⟨kFree_nonneg φ hφ 3 v hv, ?_, ?_⟩
  · rw [update_noteq (by decide : (2 : Fin 6) ≠ 3), h2, zero_mul]
  · rw [update_noteq (by decide : (4 : Fin 6) ≠ 3), update_noteq (by decide : (5 : Fin 6) ≠ 3)]
    exact hφ.2.2

lemma kFree_45 : KFree 4 5 := by
  intro φ hφ h5 v hv
  refine ⟨kFree_nonneg φ hφ 4 v hv, ?_, ?_⟩
  · rw [update_noteq (by decide : (2 : Fin 6) ≠ 4), update_noteq (by decide : (3 : Fin 6) ≠ 4)]
    exact hφ.2.1
  · rw [update_noteq (by decide : (5 : Fin 6) ≠ 4), h5, mul_zero]

lemma kFree_54 : KFree 5 4 := by
  intro φ hφ h4 v hv
  refine ⟨kFree_nonneg φ hφ 5 v hv, ?_, ?_⟩
  · rw [update_noteq (by decide : (2 : Fin 6) ≠ 5), update_noteq (by decide : (3 : Fin 6) ≠ 5)]
    exact hφ.2.1
  · rw [update_noteq (by decide : (4 : Fin 6) ≠ 5), h4, zero_mul]

/-- Transport principle: a segment of rows of `S` which is, pointwise on the cone, the
composition of auxiliary rows `V` (also summing to `L`) with cone points of the same
`L`-value, is exact. -/
lemma conn_transport (U : Fin 2 → Fin 2 → ℝ) (W : Fin m → Feat) (w : Fin m → ℝ)
    (hex : ExactK U W w) (S : Finset (Fin m)) (W' V : Fin m → Feat)
    (hW' : ∀ k, k ∉ S → W' k = W k) (L : Feat)
    (hS : ∀ φ, InK φ → ∑ k in S, w k * relu (dot (W k) φ) = dot L φ)
    (hSV : ∀ φ, InK φ → ∑ k in S, w k * relu (dot (V k) φ) = dot L φ)
    (ψ : ℝ → Feat → Feat)
    (hψ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ φ, InK φ → InK (ψ t φ) ∧ dot L (ψ t φ) = dot L φ ∧
      ∀ k ∈ S, dot (W k) φ + t * (dot (W' k) φ - dot (W k) φ) = dot (V k) (ψ t φ)) :
    Conn U (W, w) (W', w) := by
  apply conn_seg
  intro t h0 h1 φ hφ
  obtain ⟨hK, hL, hrow⟩ := hψ t h0 h1 φ hφ
  rw [← hex φ hφ]
  unfold KSum
  rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S
    (fun k => w k * relu (dot (W k) φ))]
  congr 1
  · calc (∑ k in S, (w k + t * (w k - w k)) *
          relu (dot (W k) φ + t * (dot (W' k) φ - dot (W k) φ)))
        = ∑ k in S, w k * relu (dot (V k) (ψ t φ)) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hrow k hk]
          ring
      _ = dot L (ψ t φ) := hSV _ hK
      _ = dot L φ := hL
      _ = ∑ k in S, w k * relu (dot (W k) φ) := (hS φ hφ).symm
  · apply Finset.sum_congr rfl
    intro k hk
    rw [hW' k (Finset.mem_compl.mp hk)]
    have e1 : w k + t * (w k - w k) = w k := by ring
    have e2 : dot (W k) φ + t * (dot (W k) φ - dot (W k) φ) = dot (W k) φ := by ring
    rw [e1, e2]

end MaxCaterpillar.Fiber.C64
