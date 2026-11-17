import research.sN.wip_counts.branch66.Net
import research.sN.wip_counts.sep66.Count
import MaxCaterpillar.Fiber.Count65.SectorQuotient.FrameRigidity
import MaxCaterpillar.Fiber.SymmetryHomeomorph

/-! # The chart label is a clopen symmetry invariant of the mixed sector at widths (6,6)

`MixedA net` (`MixedB net`): the first-hidden-layer weight matrix is a positively row-scaled,
row- and column-permuted copy of `Mixed65.firstRows t` (frame `(t, s, p, q)`), and the
second-hidden-layer weights read in
that frame satisfies the cleared chart-A (chart-B) condition.

* `mixed_dichotomy`: on exact mixed networks exactly one of `MixedA`, `MixedB` holds
  (`net_dichotomy` on the normalized network, frame rigidity `mixed_frame_rigidity`);
* `isClosed_setA`, `isClosed_setB`: both sets are closed in `ExactFiber 4 6 6`;
* `setA_symmetryInvariant`: invariant under every generating symmetry;
* `component_ne_of_A`: a chart-A network and a network without the chart-A label lie in
  different components of the symmetry quotient.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace MaxCaterpillar.Fiber.WipBranch66

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipSep66
open MaxCaterpillar.Fiber.Mixed65 (firstRows rowScale mixedA mixedB)

/-! ## Scaling and relabeling of the cleared conditions -/

theorem eq_scale {γ a b a' b' : ℝ} (hγ : γ ≠ 0) (ha : a' = γ * a) (hb : b' = γ * b) :
    a' = b' ↔ a = b := by
  rw [ha, hb]
  exact mul_right_inj' hγ

theorem le_scale {γ a b a' b' : ℝ} (hγ : 0 < γ) (ha : a' = γ * a) (hb : b' = γ * b) :
    a' ≤ b' ↔ a ≤ b := by
  rw [ha, hb]
  exact mul_le_mul_left hγ

theorem w_scale {w c m : ℝ} (hc : 0 < c) : w / c * |c * m| = w * |m| := by
  rw [abs_mul, abs_of_pos hc]
  field_simp
  ring

/-- A cleared chart condition: invariant under joint scaling of `(α, β)`, under positive
rescaling and relabeling of the second-hidden-layer neurons. -/
structure ChartCond (P : ℝ → ℝ → (Fin 6 → Fin 6 → ℝ) → (Fin 6 → ℝ) → Prop) : Prop where
  scale : ∀ (γ α β : ℝ) M w, 0 < γ → (P (γ * α) (γ * β) M w ↔ P α β M w)
  second : ∀ (α β : ℝ) M w (c : Fin 6 → ℝ), (∀ k, 0 < c k) →
    (P α β (fun k r => c k * M k r) (fun k => w k / c k) ↔ P α β M w)
  perm : ∀ (α β : ℝ) M w (q : Equiv.Perm (Fin 6)),
    (P α β (fun k r => M (q k) r) (fun k => w (q k)) ↔ P α β M w)

theorem chartA : ChartCond PAg where
  scale γ α β M w hγ := by
    have hγ0 : γ ≠ 0 := ne_of_gt hγ
    simp only [PAg]
    refine exists_congr (fun i₁ => exists_congr (fun i₂ => exists_congr (fun i₃ => ?_)))
    refine and_congr (and_congr ?_ (and_congr ?_ Iff.rfl))
      (and_congr (and_congr ?_ (and_congr Iff.rfl (and_congr ?_ Iff.rfl)))
        (and_congr ?_ (and_congr Iff.rfl (and_congr ?_ Iff.rfl))))
    · exact eq_scale hγ0 (by ring) (by ring)
    · exact eq_scale hγ0 (by ring) (by ring)
    · exact eq_scale hγ0 (by ring) (by ring)
    · exact le_scale hγ (by ring) (by ring)
    · exact eq_scale hγ0 (by ring) (by ring)
    · exact eq_scale hγ0 (by ring) (by ring)
  second α β M w c hc := by
    simp only [PAg]
    refine exists_congr (fun i₁ => exists_congr (fun i₂ => exists_congr (fun i₃ => ?_)))
    have c1 := hc i₁
    have c2 := hc i₂
    have c3 := hc i₃
    rw [w_scale c1, w_scale c2, w_scale c3]
    refine and_congr (and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl)))
      (and_congr (and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl)))
        (and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl))))
    · exact eq_scale (ne_of_gt c1) (by ring) (by ring)
    · exact eq_scale (ne_of_gt c1) (by ring) (by ring)
    · exact eq_scale (ne_of_gt c1) (by ring) (by ring)
    · exact eq_scale (ne_of_gt c2) (by ring) (by ring)
    · exact eq_scale (ne_of_gt c2) (by ring) (by ring)
    · exact le_scale (mul_pos c2 c2) (by ring) (by ring)
    · exact eq_scale (ne_of_gt c3) (by ring) (by ring)
    · exact eq_scale (ne_of_gt c3) (by ring) (by ring)
    · exact eq_scale (ne_of_gt (mul_pos c2 c3)) (by ring) (by ring)
  perm α β M w q := by
    constructor
    · rintro ⟨i₁, i₂, i₃, h⟩
      exact ⟨q i₁, q i₂, q i₃, h⟩
    · rintro ⟨i₁, i₂, i₃, h⟩
      refine ⟨q.symm i₁, q.symm i₂, q.symm i₃, ?_⟩
      simp only [Equiv.apply_symm_apply]
      exact h

theorem chartB : ChartCond PBg where
  scale γ α β M w hγ := by
    have hγ0 : γ ≠ 0 := ne_of_gt hγ
    simp only [PBg]
    refine exists_congr (fun j₁ => exists_congr (fun j₂ => exists_congr (fun j₃ => ?_)))
    refine and_congr (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ Iff.rfl)))
      (and_congr (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ Iff.rfl)))
        (and_congr ?_ (and_congr ?_ Iff.rfl)))
    · exact eq_scale hγ0 (by ring) (by ring)
    · exact le_scale hγ (by ring) (by ring)
    · exact eq_scale hγ0 (by ring) (by ring)
    · exact eq_scale hγ0 (by ring) (by ring)
    · exact eq_scale hγ0 (by ring) (by ring)
    · exact eq_scale hγ0 (by ring) (by ring)
  second α β M w c hc := by
    simp only [PBg]
    refine exists_congr (fun j₁ => exists_congr (fun j₂ => exists_congr (fun j₃ => ?_)))
    have c1 := hc j₁
    have c2 := hc j₂
    have c3 := hc j₃
    rw [w_scale c1, w_scale c2, w_scale c3]
    refine and_congr (and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl)))
      (and_congr (and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl)))
        (and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl))))
    · exact eq_scale (ne_of_gt c1) (by ring) (by ring)
    · exact eq_scale (ne_of_gt c1) (by ring) (by ring)
    · exact le_scale (mul_pos c1 c1) (by ring) (by ring)
    · exact eq_scale (ne_of_gt c2) (by ring) (by ring)
    · exact eq_scale (ne_of_gt c2) (by ring) (by ring)
    · exact eq_scale (ne_of_gt (mul_pos c1 c2)) (by ring) (by ring)
    · exact eq_scale (ne_of_gt c3) (by ring) (by ring)
    · exact eq_scale (ne_of_gt c3) (by ring) (by ring)
    · exact eq_scale (ne_of_gt c3) (by ring) (by ring)
  perm α β M w q := by
    constructor
    · rintro ⟨j₁, j₂, j₃, h⟩
      exact ⟨q j₁, q j₂, q j₃, h⟩
    · rintro ⟨j₁, j₂, j₃, h⟩
      refine ⟨q.symm j₁, q.symm j₂, q.symm j₃, ?_⟩
      simp only [Equiv.apply_symm_apply]
      exact h

/-! ## Closedness of the cleared conditions -/

theorem isClosed_PAg {X : Type*} [TopologicalSpace X] (α β : X → ℝ)
    (M : X → Fin 6 → Fin 6 → ℝ) (w : X → Fin 6 → ℝ) (hα : Continuous α) (hβ : Continuous β)
    (hM : ∀ i j, Continuous fun x => M x i j) (hw : ∀ i, Continuous fun x => w x i) :
    IsClosed {x | PAg (α x) (β x) (M x) (w x)} := by
  simp only [PAg, Set.setOf_exists, Set.setOf_and]
  refine isClosed_iUnion_of_finite (fun i₁ => isClosed_iUnion_of_finite
    (fun i₂ => isClosed_iUnion_of_finite (fun i₃ => ?_)))
  refine IsClosed.inter (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
    (IsClosed.inter (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
      (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))
  · exact isClosed_eq ((hβ.mul (hM i₁ 0)).add (hα.mul (hM i₁ 3))) (hβ.mul (hM i₁ 2)).neg
  · exact isClosed_eq ((hβ.mul (hM i₁ 0)).add (hα.mul (hM i₁ 1))) ((hβ.add hα).mul (hM i₁ 2)).neg
  · exact isClosed_eq (hM i₁ 3) (hM i₁ 2)
  · exact isClosed_le continuous_const ((hw i₁).mul (hM i₁ 2).abs)
  · exact isClosed_eq ((hβ.mul (hM i₂ 0)).add (hα.mul (hM i₂ 1))) ((hβ.add hα).mul (hM i₂ 2)).neg
  · exact isClosed_eq (hM i₂ 1) continuous_const
  · exact isClosed_le continuous_const (((hβ.mul (hM i₂ 0)).add (hα.mul (hM i₂ 3))).mul (hM i₂ 2))
  · exact isClosed_le ((hw i₂).mul (hM i₂ 2).abs) continuous_const
  · exact isClosed_eq ((hβ.mul (hM i₃ 0)).add (hα.mul (hM i₃ 1))) ((hβ.add hα).mul (hM i₃ 2)).neg
  · exact isClosed_eq (hM i₃ 1) (hM i₃ 2).neg
  · exact isClosed_eq (((hβ.mul (hM i₃ 0)).add (hα.mul (hM i₃ 3))).mul (hM i₂ 2))
      (((hβ.mul (hM i₂ 0)).add (hα.mul (hM i₂ 3))).mul (hM i₃ 2))
  · exact isClosed_le continuous_const ((hw i₃).mul (hM i₃ 2).abs)

theorem isClosed_PBg {X : Type*} [TopologicalSpace X] (α β : X → ℝ)
    (M : X → Fin 6 → Fin 6 → ℝ) (w : X → Fin 6 → ℝ) (hα : Continuous α) (hβ : Continuous β)
    (hM : ∀ i j, Continuous fun x => M x i j) (hw : ∀ i, Continuous fun x => w x i) :
    IsClosed {x | PBg (α x) (β x) (M x) (w x)} := by
  simp only [PBg, Set.setOf_exists, Set.setOf_and]
  refine isClosed_iUnion_of_finite (fun j₁ => isClosed_iUnion_of_finite
    (fun j₂ => isClosed_iUnion_of_finite (fun j₃ => ?_)))
  refine IsClosed.inter (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
    (IsClosed.inter (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
      (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))
  · exact isClosed_eq (hM j₁ 3) (hM j₁ 2)
  · exact isClosed_eq ((hβ.mul (hM j₁ 0)).add (hα.mul (hM j₁ 3))) (hβ.mul (hM j₁ 2)).neg
  · exact isClosed_le continuous_const (((hβ.mul (hM j₁ 0)).add (hα.mul (hM j₁ 1))).mul (hM j₁ 2))
  · exact isClosed_le continuous_const ((hw j₁).mul (hM j₁ 2).abs)
  · exact isClosed_eq (hM j₂ 3) continuous_const
  · exact isClosed_eq ((hβ.mul (hM j₂ 0)).add (hα.mul (hM j₂ 3))) (hβ.mul (hM j₂ 2)).neg
  · exact isClosed_eq (((hβ.mul (hM j₂ 0)).add (hα.mul (hM j₂ 1))).mul (hM j₁ 2))
      (((hβ.mul (hM j₁ 0)).add (hα.mul (hM j₁ 1))).mul (hM j₂ 2))
  · exact isClosed_le ((hw j₂).mul (hM j₂ 2).abs) continuous_const
  · exact isClosed_eq ((hβ.mul (hM j₃ 0)).add (hα.mul (hM j₃ 3))) (hβ.mul (hM j₃ 2)).neg
  · exact isClosed_eq ((hβ.mul (hM j₃ 0)).add (hα.mul (hM j₃ 1))) ((hβ.add hα).mul (hM j₃ 2)).neg
  · exact isClosed_eq (hM j₃ 3) continuous_const
  · exact isClosed_le continuous_const ((hw j₃).mul (hM j₃ 2).abs)

/-! ## The labels in an arbitrary frame -/

/-- The second-hidden-layer weights read in the normalized frame `(s, p)`: the coefficient of
the frame feature `r` in second-hidden-layer neuron `k`. -/
noncomputable def normW (net : Network 4 6 6) (s : Fin 6 → ℝ) (p : Equiv.Perm (Fin 6)) :
    Fin 6 → Fin 6 → ℝ :=
  fun k r => net.W₂ k (p.symm r) * s (p.symm r)

/-- First-hidden-layer weights in mixed frame `(t, s, p, q)` and second-hidden-layer weights
satisfying `P` in that frame. -/
def MixedP (P : ℝ → ℝ → (Fin 6 → Fin 6 → ℝ) → (Fin 6 → ℝ) → Prop)
    (net : Network 4 6 6) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∃ s : Fin 6 → ℝ, (∀ j, 0 < s j) ∧ ∃ p : Equiv.Perm (Fin 6),
    ∃ q : Equiv.Perm (Fin 4), (∀ j i, net.W₁ j i = s j * firstRows t (p j) (q i)) ∧
      P t 1 (normW net s p) net.w₃

/-- Mixed chart A. -/
def MixedA (net : Network 4 6 6) : Prop := MixedP PAg net

/-- Mixed chart B. -/
def MixedB (net : Network 4 6 6) : Prop := MixedP PBg net

variable {P : ℝ → ℝ → (Fin 6 → Fin 6 → ℝ) → (Fin 6 → ℝ) → Prop}

theorem MixedP.mixedForm {net : Network 4 6 6} (h : MixedP P net) : MixedForm net := by
  obtain ⟨t, ht, s, hs, p, q, hrows, _⟩ := h
  exact ⟨t, ht, s, hs, p, q, hrows⟩

/-! ## Invariance under the generating symmetries -/

theorem mixedP_scaleFirst (net : Network 4 6 6) (c : Fin 6 → ℝ) (hc : ∀ j, 0 < c j)
    (h : MixedP P net) : MixedP P (scaleFirst net c) := by
  obtain ⟨t, ht, s, hs, p, q, hrows, hPn⟩ := h
  refine ⟨t, ht, fun j => c j * s j, fun j => mul_pos (hc j) (hs j), p, q, ?_, ?_⟩
  · intro j i
    change c j * net.W₁ j i = _
    rw [hrows]
    ring
  · have hW : normW (scaleFirst net c) (fun j => c j * s j) p = normW net s p := by
      funext k r
      simp only [normW, scaleFirst]
      field_simp [ne_of_gt (hc (p.symm r))]
      ring
    rw [hW]
    exact hPn

theorem mixedP_scaleSecond (hP : ChartCond P) (net : Network 4 6 6) (c : Fin 6 → ℝ)
    (hc : ∀ k, 0 < c k) (h : MixedP P net) : MixedP P (scaleSecond net c) := by
  obtain ⟨t, ht, s, hs, p, q, hrows, hPn⟩ := h
  refine ⟨t, ht, s, hs, p, q, hrows, ?_⟩
  have hW : normW (scaleSecond net c) s p = fun k r => c k * normW net s p k r := by
    funext k r
    simp only [normW, scaleSecond]
    ring
  rw [hW]
  exact (hP.second t 1 (normW net s p) net.w₃ c hc).mpr hPn

theorem mixedP_permuteHidden (hP : ChartCond P) (net : Network 4 6 6)
    (p' q' : Equiv.Perm (Fin 6)) (h : MixedP P net) : MixedP P (permuteHidden net p' q') := by
  obtain ⟨t, ht, s, hs, p, q, hrows, hPn⟩ := h
  refine ⟨t, ht, fun j => s (p' j), fun j => hs _, p'.trans p, q, ?_, ?_⟩
  · intro j i
    change net.W₁ (p' j) i = _
    rw [hrows]
    rfl
  · have hW : normW (permuteHidden net p' q') (fun j => s (p' j)) (p'.trans p) =
        fun k r => normW net s p (q' k) r := by
      funext k r
      simp only [normW, permuteHidden, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
    rw [hW]
    exact (hP.perm t 1 (normW net s p) net.w₃ q').mpr hPn

theorem mixedP_permuteInputs (net : Network 4 6 6) (r : Equiv.Perm (Fin 4))
    (h : MixedP P net) : MixedP P (permuteInputs net r) := by
  obtain ⟨t, ht, s, hs, p, q, hrows, hPn⟩ := h
  exact ⟨t, ht, s, hs, p, r.trans q, fun j i => hrows j (r i), hPn⟩

theorem setP_symmetryInvariant (hP : ChartCond P) :
    SymmetryInvariant {n : ExactFiber 4 6 6 | MixedP P n.val} := by
  apply symmetryInvariant_of_step
  intro a b hab
  change MixedP P a.val ↔ MixedP P b.val
  cases hab with
  | first s hs =>
    constructor
    · exact mixedP_scaleFirst a.val s hs
    · intro h
      have h' := mixedP_scaleFirst _ (fun j => (s j)⁻¹) (fun j => inv_pos.mpr (hs j)) h
      change MixedP P (scaleFirst (scaleFirst a.val s) (fun j => (s j)⁻¹)) at h'
      rwa [scaleFirst_inv_scaleFirst a.val s hs] at h'
  | second s hs =>
    constructor
    · exact mixedP_scaleSecond hP a.val s hs
    · intro h
      have h' := mixedP_scaleSecond hP _ (fun k => (s k)⁻¹) (fun k => inv_pos.mpr (hs k)) h
      change MixedP P (scaleSecond (scaleSecond a.val s) (fun k => (s k)⁻¹)) at h'
      rwa [scaleSecond_inv_scaleSecond a.val s hs] at h'
  | hidden p q =>
    constructor
    · exact mixedP_permuteHidden hP a.val p q
    · intro h
      have h' := mixedP_permuteHidden hP _ p.symm q.symm h
      change MixedP P (permuteHidden (permuteHidden a.val p q) p.symm q.symm) at h'
      rwa [permuteHidden_inv_permuteHidden a.val p q] at h'
  | input p =>
    constructor
    · exact mixedP_permuteInputs a.val p
    · intro h
      have h' := mixedP_permuteInputs _ p.symm h
      change MixedP P (permuteInputs (permuteInputs a.val p) p.symm) at h'
      rwa [permuteInputs_inv_permuteInputs a.val p] at h'

/-! ## Uniqueness of the frame -/

theorem frame_unique {W : Fin 6 → Fin 4 → ℝ} {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t')
    {s s' : Fin 6 → ℝ} (hs : ∀ j, 0 < s j) (hs' : ∀ j, 0 < s' j)
    {p p' : Equiv.Perm (Fin 6)} {q q' : Equiv.Perm (Fin 4)}
    (h : ∀ j i, W j i = s j * firstRows t (p j) (q i))
    (h' : ∀ j i, W j i = s' j * firstRows t' (p' j) (q' i)) :
    t = t' ∧ s = s' ∧ p = p' ∧ q = q' := by
  have key : ∀ j i, firstRows t j i = (s' (p.symm j) / s (p.symm j)) *
      firstRows t' ((p.symm.trans p') j) ((q.symm.trans q') i) := by
    intro j i
    have e := h (p.symm j) (q.symm i)
    rw [h' (p.symm j) (q.symm i), p.apply_symm_apply, q.apply_symm_apply] at e
    have hsj := ne_of_gt (hs (p.symm j))
    simp only [Equiv.trans_apply]
    field_simp
    linarith
  obtain ⟨htt, hπ, hρ, hσ⟩ := Count65.SectorQuotient.mixed_frame_rigidity t t' ht ht'
    (fun j => s' (p.symm j) / s (p.symm j)) (fun j => div_pos (hs' _) (hs _))
    (p.symm.trans p') (q.symm.trans q') key
  refine ⟨htt, ?_, ?_, ?_⟩
  · funext x
    have e := hσ (p x)
    simp only [Equiv.symm_apply_apply] at e
    rw [div_eq_one_iff_eq (ne_of_gt (hs x))] at e
    exact e.symm
  · refine Equiv.ext (fun x => ?_)
    have e := congrArg (fun e : Equiv.Perm (Fin 6) => e (p x)) hπ
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.refl_apply] at e
    exact e.symm
  · refine Equiv.ext (fun x => ?_)
    have e := congrArg (fun e : Equiv.Perm (Fin 4) => e (q x)) hρ
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.refl_apply] at e
    exact e.symm

/-! ## The normalized network and the dichotomy -/

theorem pH_W₂ (p : Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 4)) (n : ExactFiber 4 6 6)
    (k j : Fin 6) : (permHomeo p q n).val.W₂ k j = n.val.W₂ k (p j) := rfl

theorem pH_w₃ (p : Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 4)) (n : ExactFiber 4 6 6)
    (k : Fin 6) : (permHomeo p q n).val.w₃ k = n.val.w₃ k := rfl

theorem pHs_W₂ (p : Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 4)) (n : ExactFiber 4 6 6)
    (k j : Fin 6) : ((permHomeo p q).symm n).val.W₂ k j = n.val.W₂ k (p.symm j) := rfl

theorem pHs_w₃ (p : Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 4)) (n : ExactFiber 4 6 6)
    (k : Fin 6) : ((permHomeo p q).symm n).val.w₃ k = n.val.w₃ k := rfl

/-- The network in its normalized mixed frame. -/
noncomputable def normNet (net : ExactFiber 4 6 6) (s : Fin 6 → ℝ) (hs : ∀ j, 0 < s j)
    (p : Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 4)) : ExactFiber 4 6 6 :=
  scaleFirstFiber (fun j => (s (p.symm j))⁻¹) (fun j => inv_pos.mpr (hs _))
    ((permHomeo p q).symm net)

theorem normNet_W₁ (net : ExactFiber 4 6 6) {t : ℝ} {s : Fin 6 → ℝ} (hs : ∀ j, 0 < s j)
    {p : Equiv.Perm (Fin 6)} {q : Equiv.Perm (Fin 4)}
    (hrows : ∀ j i, net.val.W₁ j i = s j * firstRows t (p j) (q i)) :
    (normNet net s hs p q).val.W₁ = firstRows t := by
  funext j i
  change (s (p.symm j))⁻¹ * ((permHomeo p q).symm net).val.W₁ j i = _
  rw [permHomeo_symm_W₁, hrows, p.apply_symm_apply, q.apply_symm_apply]
  field_simp [ne_of_gt (hs (p.symm j))]
  ring

theorem normNet_W₂ (net : ExactFiber 4 6 6) (s : Fin 6 → ℝ) (hs : ∀ j, 0 < s j)
    (p : Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 4)) :
    (normNet net s hs p q).val.W₂ = normW net.val s p := by
  funext k r
  change ((permHomeo p q).symm net).val.W₂ k r / (s (p.symm r))⁻¹ = _
  rw [pHs_W₂, div_inv_eq_mul]
  rfl

theorem normNet_w₃ (net : ExactFiber 4 6 6) (s : Fin 6 → ℝ) (hs : ∀ j, 0 < s j)
    (p : Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 4)) :
    (normNet net s hs p q).val.w₃ = net.val.w₃ := rfl

/-- **Exactly one chart label on every exact mixed network at widths (6,6).** -/
theorem mixed_dichotomy (net : ExactFiber 4 6 6) (hM : MixedForm net.val) :
    (MixedA net.val ∨ MixedB net.val) ∧ ¬ (MixedA net.val ∧ MixedB net.val) := by
  obtain ⟨t, ht, s, hs, p, q, hrows⟩ := hM
  have hd := net_dichotomy (normNet net s hs p q).val t ht (normNet_W₁ net hs hrows)
    (normNet net s hs p q).property
  rw [normNet_W₂, normNet_w₃] at hd
  refine ⟨?_, ?_⟩
  · rcases hd.1 with hA | hB
    · exact Or.inl ⟨t, ht, s, hs, p, q, hrows, hA⟩
    · exact Or.inr ⟨t, ht, s, hs, p, q, hrows, hB⟩
  · rintro ⟨⟨t₁, ht₁, s₁, hs₁, p₁, q₁, hrows₁, hA⟩, ⟨t₂, ht₂, s₂, hs₂, p₂, q₂, hrows₂, hB⟩⟩
    obtain ⟨e1, e2, e3, _⟩ := frame_unique (s := s) (s' := s₁) (p := p) (p' := p₁) (q := q)
      (q' := q₁) ht ht₁ hs hs₁ hrows hrows₁
    obtain ⟨f1, f2, f3, _⟩ := frame_unique (s := s) (s' := s₂) (p := p) (p' := p₂) (q := q)
      (q' := q₂) ht ht₂ hs hs₂ hrows hrows₂
    subst e1 e2 e3 f1 f2 f3
    exact hd.2 ⟨hA, hB⟩

/-! ## Closedness -/

/-- The frame without permutations. -/
def zeroSet (P : ℝ → ℝ → (Fin 6 → Fin 6 → ℝ) → (Fin 6 → ℝ) → Prop) :
    Set (ExactFiber 4 6 6) :=
  {n | ∃ t : ℝ, 0 < t ∧ ∃ s : Fin 6 → ℝ, (∀ j, 0 < s j) ∧
    n.val.W₁ = (fun j i => s j * firstRows t j i) ∧
    P t 1 (fun k j => n.val.W₂ k j * s j) n.val.w₃}

theorem zeroSet_eq (hP : ChartCond P) : zeroSet P = labeledM 6 ∩
    {n | P (mixedA n.val) (mixedB n.val) (fun k j => n.val.W₂ k j * rowScale n.val j)
      n.val.w₃} := by
  ext n
  have aux : ∀ (t : ℝ) (s : Fin 6 → ℝ), (∀ j, 0 < s j) →
      n.val.W₁ = (fun j i => s j * firstRows t j i) →
      (P (mixedA n.val) (mixedB n.val) (fun k j => n.val.W₂ k j * rowScale n.val j) n.val.w₃ ↔
        P t 1 (fun k j => n.val.W₂ k j * s j) n.val.w₃) := by
    intro t s hs hrows
    have hr := Mixed65.rowScale_of_scaled_firstRows n.val t s hrows
    have ha : mixedA n.val = s 3 * t := by
      change n.val.W₁ 3 0 = s 3 * t
      rw [hrows]
      rfl
    have hb : mixedB n.val = s 3 * 1 := by
      change n.val.W₁ 3 2 = s 3 * 1
      rw [hrows]
      rfl
    rw [ha, hb, hr]
    exact hP.scale (s 3) t 1 _ _ (hs 3)
  constructor
  · rintro ⟨t, ht, s, hs, hrows, hPn⟩
    exact ⟨⟨t, ht, s, hs, hrows⟩, (aux t s hs hrows).mpr hPn⟩
  · rintro ⟨⟨t, ht, s, hs, hrows⟩, hPn⟩
    exact ⟨t, ht, s, hs, hrows, (aux t s hs hrows).mp hPn⟩

theorem setP_eq : {n : ExactFiber 4 6 6 | MixedP P n.val} =
    ⋃ p : Equiv.Perm (Fin 6), ⋃ q : Equiv.Perm (Fin 4), permHomeo p q '' zeroSet P := by
  ext net
  constructor
  · rintro ⟨t, ht, s, hs, p, q, hrows, hPn⟩
    apply Set.mem_iUnion.mpr
    refine ⟨p, Set.mem_iUnion.mpr ⟨q, ?_⟩⟩
    refine ⟨(permHomeo p q).symm net, ?_, (permHomeo p q).apply_symm_apply net⟩
    refine ⟨t, ht, fun j => s (p.symm j), fun j => hs _, ?_, ?_⟩
    · funext j i
      rw [permHomeo_symm_W₁, hrows, p.apply_symm_apply, q.apply_symm_apply]
    · exact hPn
  · intro hn
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hn
    obtain ⟨q, b, ⟨t, ht, s, hs, hrows, hPn⟩, hb⟩ := Set.mem_iUnion.mp hp
    subst hb
    refine ⟨t, ht, fun j => s (p j), fun j => hs _, p, q, ?_, ?_⟩
    · intro j i
      rw [permHomeo_W₁, hrows]
    · have hW : normW (permHomeo p q b).val (fun j => s (p j)) p =
          fun k j => b.val.W₂ k j * s j := by
        funext k r
        simp only [normW, pH_W₂, Equiv.apply_symm_apply]
      rw [hW]
      exact hPn

theorem isClosed_setP (hP : ChartCond P) (hC : IsClosed {n : ExactFiber 4 6 6 |
      P (mixedA n.val) (mixedB n.val) (fun k j => n.val.W₂ k j * rowScale n.val j) n.val.w₃}) :
    IsClosed {n : ExactFiber 4 6 6 | MixedP P n.val} := by
  rw [setP_eq]
  apply isClosed_iUnion_of_finite
  intro p
  apply isClosed_iUnion_of_finite
  intro q
  apply (permHomeo p q).isClosedMap
  rw [zeroSet_eq hP]
  exact (isClosed_labeledM 6).inter hC

theorem cont_entries :
    (Continuous fun n : ExactFiber 4 6 6 => mixedA n.val) ∧
    (Continuous fun n : ExactFiber 4 6 6 => mixedB n.val) ∧
    (∀ i j, Continuous fun n : ExactFiber 4 6 6 => n.val.W₂ i j * rowScale n.val j) ∧
    (∀ i, Continuous fun n : ExactFiber 4 6 6 => n.val.w₃ i) := by
  refine ⟨Mixed65.continuous_mixedA.comp continuous_subtype_val,
    Mixed65.continuous_mixedB.comp continuous_subtype_val, fun i j => ?_, fun i => ?_⟩
  · exact ((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_W₂.comp continuous_subtype_val))).mul
      ((continuous_apply j).comp (Mixed65.continuous_rowScale.comp continuous_subtype_val))
  · exact (continuous_apply i).comp (continuous_w₃.comp continuous_subtype_val)

theorem isClosed_setA : IsClosed {n : ExactFiber 4 6 6 | MixedA n.val} := by
  obtain ⟨hα, hβ, hM, hw⟩ := cont_entries
  exact isClosed_setP chartA (isClosed_PAg _ _ _ _ hα hβ hM hw)

theorem isClosed_setB : IsClosed {n : ExactFiber 4 6 6 | MixedB n.val} := by
  obtain ⟨hα, hβ, hM, hw⟩ := cont_entries
  exact isClosed_setP chartB (isClosed_PBg _ _ _ _ hα hβ hM hw)

/-! ## Clopen, invariant, separating -/

theorem setA_compl : {n : ExactFiber 4 6 6 | MixedA n.val}ᶜ =
    (setM 6)ᶜ ∪ {n : ExactFiber 4 6 6 | MixedB n.val} := by
  ext n
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_union, setM]
  constructor
  · intro hA
    by_cases hM : MixedForm n.val
    · right
      rcases (mixed_dichotomy n hM).1 with h | h
      · exact absurd h hA
      · exact h
    · left
      exact hM
  · rintro (hM | hB) hA
    · exact hM (MixedP.mixedForm hA)
    · exact (mixed_dichotomy n (MixedP.mixedForm hB)).2 ⟨hA, hB⟩

theorem isClopen_setA : IsClopen {n : ExactFiber 4 6 6 | MixedA n.val} := by
  refine ⟨?_, isClosed_setA⟩
  rw [← isClosed_compl_iff, setA_compl]
  exact (isClopen_setM 6).1.isClosed_compl.union isClosed_setB

/-- **A chart-A network and a network without the chart-A label lie in different components
of the symmetry quotient at widths (6,6).** -/
theorem component_ne_of_A (a b : ExactFiber 4 6 6) (ha : MixedA a.val) (hb : ¬ MixedA b.val) :
    (ConnectedComponents.mk (quotientMk a) : ConnectedComponents (SymmetryQuotient 4 6 6)) ≠
      ConnectedComponents.mk (quotientMk b) := by
  intro hab
  have hsat : ∀ x y, quotientMk x = quotientMk y →
      (x ∈ {n : ExactFiber 4 6 6 | MixedA n.val} ↔ y ∈ {n : ExactFiber 4 6 6 | MixedA n.val}) :=
    fun x y hxy => setP_symmetryInvariant chartA x y ((quotientMk_eq_iff x y).mp hxy)
  have hQ : IsClopen (quotientMk '' {n : ExactFiber 4 6 6 | MixedA n.val}) :=
    isClopen_image_of_saturated quotientMk_quotientMap hsat isClopen_setA
  have hcc := hQ.connectedComponent_subset (x := quotientMk a) ⟨a, ha, rfl⟩
  have hbmem : quotientMk b ∈ connectedComponent (quotientMk a) := by
    rw [ConnectedComponents.coe_eq_coe] at hab
    rw [hab]
    exact mem_connectedComponent
  obtain ⟨c, hc, hcb⟩ := hcc hbmem
  exact hb ((hsat c b hcb).mp hc)

end MaxCaterpillar.Fiber.WipBranch66
