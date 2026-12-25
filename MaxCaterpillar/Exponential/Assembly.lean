import MaxCaterpillar.Exponential.Water

/-!
# Inclusion-exclusion over fixed positions

At rate |L| and budget equal to the negative sum on L, the water level
is the largest average over sets containing L. It suffices to show that
moving a maximizing coordinate into L preserves the level. This pairs
off the subsets in the alternating sum, leaving the maximum.
-/

open BigOperators
namespace MaxCaterpillar.Exponential
noncomputable section

variable {N : ℕ} [NeZero N]

private theorem offset_insert {L : Finset (Fin N)} {a : Fin N} (ha : a ∉ L) :
    offset (insert a L) = offset L - X a := by
  funext x
  simp [offset, Finset.sum_insert ha, X]
  ring

private theorem maximum_eq {x : Point N} {a : Fin N}
    (ha : ∀ i, x i ≤ x a) : Maximum N x = x a := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ => ha i
  · exact Finset.le_sup' x (Finset.mem_univ a)

private theorem level_le_max {x : Point N} {a : Fin N}
    (ha : ∀ i, x i ≤ x a) {L : Finset (Fin N)} (hne : L.Nonempty) :
    level (Finset.univ \ L) L.card x (offset L x) ≤ x a := by
  have hr : 0 < L.card := hne.card_pos
  have hz := level_spec (S := Finset.univ \ L) (r := L.card)
    (x := x) (t := offset L x) (Or.inr hr)
  rw [budget, if_neg (Nat.ne_of_gt hr)] at hz
  by_contra hn
  have haz : x a < level (Finset.univ \ L) L.card x (offset L x) :=
    lt_of_not_ge hn
  have hzero : ∑ i in Finset.univ \ L,
      relu (x i - level (Finset.univ \ L) L.card x (offset L x)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _hi
    unfold relu
    rw [max_eq_left]
    exact sub_nonpos.mpr ((ha i).trans haz.le)
  have hsum : ∑ i in L, x i ≤ (L.card : ℝ) * x a := by
    calc
      ∑ i in L, x i ≤ ∑ _i in L, x a :=
        Finset.sum_le_sum fun i _ => ha i
      _ = (L.card : ℝ) * x a := by simp
  unfold cost at hz
  rw [hzero] at hz
  simp only [zero_sub, offset, Pi.neg_apply, Finset.sum_apply, X] at hz
  have hcast : (0 : ℝ) < L.card := by exact_mod_cast hr
  have hprod : (L.card : ℝ) * x a <
      (L.card : ℝ) * level (Finset.univ \ L) L.card x (offset L x) :=
    mul_lt_mul_of_pos_left haz hcast
  have hprod' : (L.card : ℝ) * x a <
      (L.card : ℝ) * level (Finset.univ \ L) L.card x (-∑ i in L, x i) := by
    simpa [offset, Finset.sum_apply, X] using hprod
  linarith [hprod']

private theorem fixed_toggle {x : Point N} {a : Fin N}
    (ha : ∀ i, x i ≤ x a) {L : Finset (Fin N)}
    (haL : a ∉ L) (hne : L.Nonempty) :
    fixed (Finset.univ \ insert a L) (insert a L).card (offset (insert a L)) x =
      fixed (Finset.univ \ L) L.card (offset L) x := by
  have hr : 0 < L.card := hne.card_pos
  have hz := level_spec (S := Finset.univ \ L) (r := L.card)
    (x := x) (t := offset L x) (Or.inr hr)
  rw [budget, if_neg (Nat.ne_of_gt hr)] at hz
  have hza : level (Finset.univ \ L) L.card x (offset L x) ≤ x a :=
    level_le_max ha hne
  have haS : a ∈ Finset.univ \ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haL⟩
  have hcost :
      cost (Finset.univ \ insert a L) (insert a L).card x
          (level (Finset.univ \ L) L.card x (offset L x)) = offset (insert a L) x := by
    rw [show Finset.univ \ insert a L = (Finset.univ \ L).erase a by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase]
      tauto]
    rw [Finset.card_insert_of_not_mem haL, offset_insert haL, Pi.sub_apply]
    unfold cost at hz ⊢
    rw [← Finset.sum_erase_add _ _ haS] at hz
    unfold relu at hz ⊢
    rw [max_eq_right (sub_nonneg.mpr hza)] at hz
    push_cast
    simp only [X]
    linarith [hz]
  have heq := level_eq (S := Finset.univ \ insert a L)
    (r := (insert a L).card) (x := x) (t := offset (insert a L) x)
    (z := level (Finset.univ \ L) L.card x (offset L x))
    (by simp [Finset.card_insert_of_not_mem haL]) hcost
  simp only [fixed]
  rw [heq]

private theorem fixed_singleton {x : Point N} {a : Fin N}
    (ha : ∀ i, x i ≤ x a) :
    fixed (Finset.univ \ {a}) ({a} : Finset (Fin N)).card (offset {a}) x =
      -Maximum N x := by
  have hcost : cost (Finset.univ \ {a}) 1 x (x a) = offset {a} x := by
    unfold cost offset X relu
    simp only [Finset.sum_apply, Pi.neg_apply, Finset.sum_singleton, Nat.cast_one,
      one_mul]
    have hzero : ∑ i in Finset.univ \ {a}, max 0 (x i - x a) = 0 := by
      apply Finset.sum_eq_zero
      intro i _hi
      rw [max_eq_left (sub_nonpos.mpr (ha i))]
    rw [hzero, zero_sub]
  have heq := level_eq (S := Finset.univ \ {a}) (r := 1) (x := x)
    (t := offset {a} x) (z := x a) (by omega) hcost
  simp only [fixed]
  simp only [Finset.card_singleton]
  rw [heq, maximum_eq ha]

/-- Inclusion-exclusion over all nonempty sets of coordinates recovers the
maximum from the corresponding fixed water levels. -/
theorem assemble (W : Submodule ℚ (Fn N))
    (h : ∀ L : Finset (Fin N), L.Nonempty →
      fixed (Finset.univ \ L) L.card (offset L) ∈ W) :
    Maximum N ∈ W := by
  classical
  let g : Finset (Fin N) → Fn N := fun L =>
    if L = ∅ then -Maximum N else
      fixed (Finset.univ \ L) L.card (offset L)
  have htotal :
      (∑ L in (Finset.univ : Finset (Fin N)).powerset,
        (-1 : ℚ) ^ L.card • g L) = 0 := by
    funext x
    obtain ⟨a, haU, ha⟩ := Finset.exists_max_image (s := Finset.univ)
      (f := x) Finset.univ_nonempty
    rw [← Finset.insert_erase haU,
      Finset.sum_powerset_insert (Finset.not_mem_erase a Finset.univ),
      ← Finset.sum_add_distrib]
    simp only [Finset.sum_apply, Pi.add_apply]
    apply Finset.sum_eq_zero
    intro L hL
    have haL : a ∉ L :=
      Finset.not_mem_of_mem_powerset_of_not_mem hL (Finset.not_mem_erase a Finset.univ)
    have htoggle : g (insert a L) x = g L x := by
      by_cases hLe : L = ∅
      · subst L
        change (if ({a} : Finset (Fin N)) = ∅ then -Maximum N else
          fixed (Finset.univ \ {a}) ({a} : Finset (Fin N)).card (offset {a})) x =
            (if (∅ : Finset (Fin N)) = ∅ then -Maximum N else
              fixed (Finset.univ \ ∅) 0 (offset ∅)) x
        rw [if_neg (Finset.singleton_ne_empty a), if_pos rfl]
        exact fixed_singleton (fun i => ha i (Finset.mem_univ i))
      · change (if insert a L = ∅ then -Maximum N else
          fixed (Finset.univ \ insert a L) (insert a L).card (offset (insert a L))) x =
            (if L = ∅ then -Maximum N else
              fixed (Finset.univ \ L) L.card (offset L)) x
        rw [if_neg (Finset.insert_ne_empty a L), if_neg hLe]
        exact fixed_toggle (fun i => ha i (Finset.mem_univ i)) haL
          (Finset.nonempty_iff_ne_empty.mpr hLe)
    rw [Finset.card_insert_of_not_mem haL, pow_succ]
    simp only [Pi.smul_apply, Rat.smul_def]
    have htoggle' := htoggle
    dsimp only [g] at htoggle'
    rw [Finset.card_insert_of_not_mem haL] at htoggle'
    rw [show (if insert a L = ∅ then -Maximum N else
        fixed (Finset.univ \ insert a L) (L.card + 1) (offset (insert a L))) x =
      (if L = ∅ then -Maximum N else
        fixed (Finset.univ \ L) L.card (offset L)) x by exact htoggle']
    push_cast
    ring
  have hempty : (∅ : Finset (Fin N)) ∈ (Finset.univ : Finset (Fin N)).powerset :=
    Finset.empty_mem_powerset _
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (Fin N)).powerset
    (fun L => (-1 : ℚ) ^ L.card • g L) hempty
  have hnonempty :
      (∑ L in (Finset.univ : Finset (Fin N)).powerset.erase ∅,
        (-1 : ℚ) ^ L.card • g L) = Maximum N := by
    rw [htotal] at hsplit
    simp only [Finset.card_empty, pow_zero, one_smul, g, if_pos] at hsplit
    exact eq_neg_of_add_eq_zero_left hsplit |>.trans (neg_neg _)
  rw [← hnonempty]
  apply W.sum_mem
  intro L hL
  apply W.smul_mem
  simp only [Finset.mem_erase, Finset.mem_powerset] at hL
  dsimp only [g]
  rw [if_neg hL.1]
  exact h L (Finset.nonempty_iff_ne_empty.mpr hL.1)

end
end MaxCaterpillar.Exponential
