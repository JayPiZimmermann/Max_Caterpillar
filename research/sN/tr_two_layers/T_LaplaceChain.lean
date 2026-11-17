import research.sN.tr_two_layers.Defs
import research.sN.tr_two_layers.S_Basics
import research.sN.tr_two_layers.T_LaplaceSource
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Lane T, step T3: Lemma 9 (the transform of a chain source)

For `ξ` in the chamber, `(w, z) = L_{π,M} ξ` is polarized by `J(π, M)`
(`polarized_of_chamber`), and the transform of `g_{π,M} = G_J ∘ L^{-T}` at `ξ` equals the
chain factor at `L ξ` (`laplace_chainSource`).

Route.  `Tmap π M = L^T` and `coframe π M = L^{-T}` are mutually inverse
(`coframe_Tmap`, `Tmap_coframe`; the masked positions after `i` are the first one `k(i)` and
those after `k(i)`, `T3_laterMasked_eq`), and `⟨ξ, T u⟩ = ⟨L ξ, u⟩` (`T3_bilinear`).  The matrix
of `Tmap` is the unitriangular matrix `T3_B` (rows = positions) with rows permuted by `π`, so
its determinant is `±1` and `Tmap` preserves Lebesgue measure (`T3_measurePreserving`).  The
substitution `x = T u` turns the transform of `g_{π,M}` at `ξ` into the transform of `G_J` at
`L ξ`, which is `laplace_source` (T2).
-/

open BigOperators MeasureTheory

namespace MaxCaterpillar.TR

/-! ### Masked positions after a position -/

theorem T3_mem_laterMasked {m : ℕ} {M : Finset (Fin m)} {i : Fin (m + 1)} {j : Fin m} :
    j ∈ laterMasked M i ↔ j ∈ M ∧ i < Fin.succ j := by
  simp only [laterMasked, Finset.mem_filter]

theorem T3_not_mem_laterMasked_succ {m : ℕ} (M : Finset (Fin m)) (k : Fin m) :
    k ∉ laterMasked M (Fin.succ k) := fun h => lt_irrefl _ (T3_mem_laterMasked.1 h).2

/-- If `k` is the first masked position after `i`, the masked positions after `i` are `k` and
the masked positions after `succ k`. -/
theorem T3_laterMasked_eq {m : ℕ} (M : Finset (Fin m)) (i : Fin (m + 1)) (k : Fin m)
    (hk : k ∈ laterMasked M i) (hmin : ∀ j ∈ laterMasked M i, k ≤ j) :
    laterMasked M i = insert k (laterMasked M (Fin.succ k)) := by
  ext j
  rw [Finset.mem_insert, T3_mem_laterMasked, T3_mem_laterMasked]
  constructor
  · intro hj
    rcases eq_or_ne j k with h | hne
    · exact Or.inl h
    · refine Or.inr ⟨hj.1, ?_⟩
      have hle : k ≤ j := hmin j (T3_mem_laterMasked.2 hj)
      exact Fin.succ_lt_succ_iff.2 (lt_of_le_of_ne hle (Ne.symm hne))
  · rintro (h | hj)
    · rw [h]; exact T3_mem_laterMasked.1 hk
    · exact ⟨hj.1, (T3_mem_laterMasked.1 hk).2.trans hj.2⟩

/-! ### `Tmap` and `coframe` are inverse to each other -/

theorem T3_Tmap_perm {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m))
    (u : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    Tmap π M u (π i) = u i + ∑ j in laterMasked M i, u (Fin.succ j) := by
  simp only [Tmap, Equiv.symm_apply_apply]

theorem coframe_Tmap {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m))
    (u : Fin (m + 1) → ℝ) : coframe π M (Tmap π M u) = u := by
  funext i
  unfold coframe
  by_cases h : (laterMasked M i).Nonempty
  · rw [dif_pos h, T3_Tmap_perm, T3_Tmap_perm]
    have key := T3_laterMasked_eq M i ((laterMasked M i).min' h) (Finset.min'_mem _ h)
      (fun j hj => Finset.min'_le _ j hj)
    generalize (laterMasked M i).min' h = k at key ⊢
    rw [key, Finset.sum_insert (T3_not_mem_laterMasked_succ M k)]
    ring
  · rw [dif_neg h, T3_Tmap_perm, Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty]
    ring

theorem Tmap_coframe {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m))
    (y : Fin (m + 1) → ℝ) : Tmap π M (coframe π M y) = y := by
  have key : ∀ p : Fin (m + 1), Tmap π M (coframe π M y) (π p) = y (π p) := by
    intro p
    refine WellFounded.induction (wellFounded_gt (α := Fin (m + 1)))
      (C := fun p => Tmap π M (coframe π M y) (π p) = y (π p)) p (fun p ih => ?_)
    show Tmap π M (coframe π M y) (π p) = y (π p)
    rw [T3_Tmap_perm]
    by_cases h : (laterMasked M p).Nonempty
    · have hc : coframe π M y p =
          y (π p) - y (π (Fin.succ ((laterMasked M p).min' h))) := by
        unfold coframe
        rw [dif_pos h]
      have key := T3_laterMasked_eq M p ((laterMasked M p).min' h) (Finset.min'_mem _ h)
        (fun j hj => Finset.min'_le _ j hj)
      have hlt : p < Fin.succ ((laterMasked M p).min' h) :=
        (T3_mem_laterMasked.1 (Finset.min'_mem _ h)).2
      generalize (laterMasked M p).min' h = k at key hc hlt
      have ih' : Tmap π M (coframe π M y) (π (Fin.succ k)) = y (π (Fin.succ k)) :=
        ih (Fin.succ k) hlt
      rw [key, Finset.sum_insert (T3_not_mem_laterMasked_succ M k),
        ← T3_Tmap_perm π M (coframe π M y) (Fin.succ k), ih', hc]
      ring
    · have hc : coframe π M y p = y (π p) - 0 := by
        unfold coframe
        rw [dif_neg h]
      rw [hc, Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty]
      ring
  funext ℓ
  have := key (π.symm ℓ)
  rwa [Equiv.apply_symm_apply] at this

/-! ### The bilinear identity `⟨ξ, T u⟩ = ⟨L ξ, u⟩` -/

theorem T3_sum_le {n : ℕ} (g : Fin n → ℝ) (a : Fin n) :
    ∑ i in Finset.univ.filter (fun i => i ≤ a), g i = g a + ∑ i, if i < a then g i else 0 := by
  rw [Finset.sum_filter]
  have h : ∀ i, (if i ≤ a then g i else 0) =
      (if i < a then g i else 0) + (if i = a then g i else 0) := by
    intro i
    rcases lt_trichotomy i a with hi | hi | hi
    · simp [hi, hi.le, hi.ne]
    · simp [hi]
    · simp [not_le.2 hi, not_lt.2 hi.le, hi.ne']
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [add_comm]

theorem T3_sum_laterMasked {m : ℕ} (M : Finset (Fin m)) (f : Fin (m + 1) → Fin m → ℝ) :
    ∑ p, ∑ j in laterMasked M p, f p j =
      ∑ j, if j ∈ M then ∑ p, (if p < Fin.succ j then f p j else 0) else 0 := by
  simp only [laterMasked, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.sum_ite_mem, Finset.univ_inter]

theorem T3_bilinear {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m))
    (ξ u : Fin (m + 1) → ℝ) : ∑ i, ξ i * Tmap π M u i = ∑ i, Lmap π M ξ i * u i := by
  rw [← Equiv.sum_comp π (fun ℓ => ξ ℓ * Tmap π M u ℓ)]
  simp only [T3_Tmap_perm, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [T3_sum_laterMasked, Fin.sum_univ_succ (f := fun p => ξ (π p) * u p),
    Fin.sum_univ_succ (f := fun i => Lmap π M ξ i * u i)]
  simp only [Lmap, Fin.cons_zero, Fin.cons_succ]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j ∈ M
  · simp only [hj, if_true]
    rw [T3_sum_le (fun i => ξ (π i)) (Fin.succ j), add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs <;> ring
  · simp only [hj, if_false, add_zero]

/-! ### Polarization on the chamber -/

theorem polarized_of_chamber {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m))
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ chamber m) :
    Polarized (Jset π M) (Lmap π M ξ 0) (fun j => Lmap π M ξ (Fin.succ j)) := by
  have hpos := chamber_pos hξ
  have hmono := chamber_strictMono hξ
  simp only [Lmap, Fin.cons_zero, Fin.cons_succ]
  refine ⟨hpos _, fun j hj => ?_, fun j hj => ?_⟩
  · dsimp only
    by_cases hjM : j ∈ M
    · rw [if_pos hjM, T3_sum_le (fun i => ξ (π i)) (Fin.succ j)]
      have h1 : ξ (π 0) ≤ ∑ i, if i < Fin.succ j then ξ (π i) else 0 := by
        have := Finset.single_le_sum (f := fun i => if i < Fin.succ j then ξ (π i) else 0)
          (fun i _ => by
            show 0 ≤ (if i < Fin.succ j then ξ (π i) else 0)
            split_ifs
            · exact (hpos _).le
            · exact le_rfl) (Finset.mem_univ 0)
        simpa only [Fin.succ_pos, if_true] using this
      linarith [hpos (π (Fin.succ j))]
    · rw [if_neg hjM]
      have h : π 0 < π (Fin.succ j) := by
        rcases Finset.mem_union.1 hj with h | h
        · exact absurd h hjM
        · exact (Finset.mem_filter.1 h).2
      exact hmono h
  · have hjM : j ∉ M := fun h => hj (Finset.mem_union_left _ h)
    have hlt : ¬ π 0 < π (Fin.succ j) := fun h =>
      hj (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    dsimp only
    rw [if_neg hjM]
    refine ⟨hpos _, hmono ?_⟩
    have hne : π (Fin.succ j) ≠ π 0 := fun h => Fin.succ_ne_zero j (π.injective h)
    exact lt_of_le_of_ne (not_lt.1 hlt) hne

/-! ### `Tmap` is a measure-preserving linear equivalence -/

/-- The successor embedding `Fin m ↪ Fin (m + 1)`. -/
def T3_succEmb (m : ℕ) : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩

/-- The matrix `u ↦ (u_p + ∑_{q masked, q > p} u_q)_p` (rows and columns are positions). -/
noncomputable def T3_B {m : ℕ} (M : Finset (Fin m)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun p q => (if q = p then 1 else 0) +
    (if q ∈ (laterMasked M p).map (T3_succEmb m) then 1 else 0)

/-- The matrix of `Tmap π M`: the rows of `T3_B M` permuted by `π`. -/
noncomputable def T3_A {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun ℓ => T3_B M (π.symm ℓ)

theorem T3_B_mulVec {m : ℕ} (M : Finset (Fin m)) (u : Fin (m + 1) → ℝ) (p : Fin (m + 1)) :
    (T3_B M).mulVec u p = u p + ∑ j in laterMasked M p, u (Fin.succ j) := by
  simp only [Matrix.mulVec, Matrix.dotProduct, T3_B, add_mul, Finset.sum_add_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_map]
  rfl

theorem T3_A_mulVec {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m))
    (u : Fin (m + 1) → ℝ) : (T3_A π M).mulVec u = Tmap π M u := by
  funext ℓ
  exact T3_B_mulVec M u (π.symm ℓ)

theorem T3_B_upper {m : ℕ} (M : Finset (Fin m)) : (T3_B M).BlockTriangular id := by
  intro p q hqp
  simp only [id] at hqp
  show (if q = p then (1 : ℝ) else 0) +
    (if q ∈ (laterMasked M p).map (T3_succEmb m) then 1 else 0) = 0
  rw [if_neg (ne_of_lt hqp), if_neg]
  · simp
  · intro hq
    obtain ⟨k, hk, hkq⟩ := Finset.mem_map.1 hq
    have h1 : p < Fin.succ k := (T3_mem_laterMasked.1 hk).2
    have h2 : Fin.succ k = q := hkq
    rw [h2] at h1
    exact lt_asymm h1 hqp

theorem T3_B_diag {m : ℕ} (M : Finset (Fin m)) (p : Fin (m + 1)) : T3_B M p p = 1 := by
  show (if p = p then (1 : ℝ) else 0) +
    (if p ∈ (laterMasked M p).map (T3_succEmb m) then 1 else 0) = 1
  rw [if_pos rfl, if_neg]
  · simp
  · intro hp
    obtain ⟨k, hk, hkp⟩ := Finset.mem_map.1 hp
    have h1 : p < Fin.succ k := (T3_mem_laterMasked.1 hk).2
    have h2 : Fin.succ k = p := hkp
    rw [h2] at h1
    exact lt_irrefl _ h1

theorem T3_det_B {m : ℕ} (M : Finset (Fin m)) : (T3_B M).det = 1 := by
  rw [Matrix.det_of_upperTriangular (T3_B_upper M)]
  exact Finset.prod_eq_one (fun p _ => T3_B_diag M p)

theorem T3_abs_det_A {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m)) :
    |(T3_A π M).det| = 1 := by
  unfold T3_A
  rw [Matrix.det_permute, T3_det_B, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π.symm) with h | h <;> rw [h] <;> simp

theorem T3_continuous_Tmap {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m)) :
    Continuous (Tmap π M) := by
  refine continuous_pi (fun ℓ => ?_)
  unfold Tmap
  exact (continuous_apply _).add (continuous_finset_sum _ (fun j _ => continuous_apply _))

/-- `Tmap π M` as a measurable equivalence with inverse `coframe π M`. -/
noncomputable def T3_equiv {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m)) :
    (Fin (m + 1) → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) where
  toFun := Tmap π M
  invFun := coframe π M
  left_inv := fun u => coframe_Tmap π M u
  right_inv := fun y => Tmap_coframe π M y
  measurable_toFun := (T3_continuous_Tmap π M).measurable
  measurable_invFun := (continuous_coframe π M).measurable

theorem T3_equiv_apply {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m))
    (u : Fin (m + 1) → ℝ) : T3_equiv π M u = Tmap π M u := rfl

theorem T3_measurePreserving {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m)) :
    MeasurePreserving (T3_equiv π M) volume volume := by
  refine ⟨(T3_equiv π M).measurable, ?_⟩
  have hfun : (T3_equiv π M : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)) =
      Matrix.toLin' (T3_A π M) := by
    funext u
    rw [Matrix.toLin'_apply, T3_A_mulVec, T3_equiv_apply]
  have hdet : LinearMap.det (Matrix.toLin' (T3_A π M)) ≠ 0 := by
    rw [LinearMap.det_toLin']
    intro h
    have := T3_abs_det_A π M
    rw [h, abs_zero] at this
    exact zero_ne_one this
  rw [hfun, Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet, LinearMap.det_toLin', abs_inv,
    T3_abs_det_A, inv_one, ENNReal.ofReal_one, one_smul]

/-! ### Lemma 9 -/

theorem laplace_chainSource {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (M : Finset (Fin m))
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ chamber m) :
    LaplaceIntegrable (chainSource π M) ξ ∧
      laplace (chainSource π M) ξ =
        chainFactor m (Lmap π M ξ 0) (fun j => Lmap π M ξ (Fin.succ j)) := by
  obtain ⟨hint, heq⟩ := laplace_source m (Jset π M) _ _ (polarized_of_chamber π M hξ)
  have hL : (Fin.cons (Lmap π M ξ 0) (fun j => Lmap π M ξ (Fin.succ j)) : Fin (m + 1) → ℝ) =
      Lmap π M ξ := Fin.cons_self_tail _
  rw [hL] at hint heq
  have hmp := T3_measurePreserving π M
  have hcomp : (fun x => Real.exp (∑ i, ξ i * x i) * chainSource π M x) ∘ (T3_equiv π M) =
      fun u => Real.exp (∑ i, Lmap π M ξ i * u i) * source m (Jset π M) u := by
    funext u
    rw [Function.comp_apply, T3_equiv_apply]
    unfold chainSource
    rw [T3_bilinear, coframe_Tmap]
  refine ⟨?_, ?_⟩
  · unfold LaplaceIntegrable
    rw [← hmp.integrable_comp_emb (T3_equiv π M).measurableEmbedding, hcomp]
    exact hint
  · calc laplace (chainSource π M) ξ
        = ∫ u, (fun x => Real.exp (∑ i, ξ i * x i) * chainSource π M x) (T3_equiv π M u) :=
          (hmp.integral_comp' (fun x => Real.exp (∑ i, ξ i * x i) * chainSource π M x)).symm
      _ = ∫ u, Real.exp (∑ i, Lmap π M ξ i * u i) * source m (Jset π M) u :=
          congrArg (fun f => ∫ u, f u) hcomp
      _ = chainFactor m (Lmap π M ξ 0) (fun j => Lmap π M ξ (Fin.succ j)) := heq

/-! ### The `m = 1` example of SPEC.md: `π = id`, `M = {0}`

`coframe` gives `(x₀ − x₁, x₁)`, `Tmap` gives `(u₀ + u₁, u₁)`, `Lmap ξ = (ξ₀, ξ₀ + ξ₁)`. -/

theorem T3_ex_laterMasked_zero : laterMasked ({0} : Finset (Fin 1)) 0 = {0} := by
  ext j
  rw [Subsingleton.elim j 0]
  simp [laterMasked]

theorem T3_ex_laterMasked_one : laterMasked ({0} : Finset (Fin 1)) 1 = ∅ := by
  ext j
  rw [Subsingleton.elim j 0]
  simp [laterMasked]

example (a b : ℝ) : coframe (1 : Equiv.Perm (Fin 2)) {0} ![a, b] 0 = a - b := by
  simp [coframe, T3_ex_laterMasked_zero]

example (a b : ℝ) : coframe (1 : Equiv.Perm (Fin 2)) {0} ![a, b] 1 = b := by
  simp [coframe, T3_ex_laterMasked_one]

example (a b : ℝ) : Tmap (1 : Equiv.Perm (Fin 2)) {0} ![a, b] 0 = a + b := by
  have h := T3_Tmap_perm (1 : Equiv.Perm (Fin 2)) {0} ![a, b] 0
  simp only [Equiv.Perm.coe_one, id_eq] at h
  rw [h, T3_ex_laterMasked_zero]
  simp

example (a b : ℝ) : Lmap (1 : Equiv.Perm (Fin 2)) {0} ![a, b] 1 = a + b := by
  have h01 : (0 : Fin 2) < 1 := by decide
  show (if (0 : Fin 1) ∈ ({0} : Finset (Fin 1)) then
      ∑ i in Finset.univ.filter (fun i : Fin 2 => i ≤ Fin.succ 0), ![a, b] ((1 : Equiv.Perm (Fin 2)) i)
    else ![a, b] ((1 : Equiv.Perm (Fin 2)) (Fin.succ 0))) = a + b
  rw [if_pos (Finset.mem_singleton_self 0), T3_sum_le, Fin.sum_univ_two]
  simp [h01, add_comm]

end MaxCaterpillar.TR

#print axioms MaxCaterpillar.TR.coframe_Tmap
#print axioms MaxCaterpillar.TR.Tmap_coframe
#print axioms MaxCaterpillar.TR.T3_bilinear
#print axioms MaxCaterpillar.TR.T3_measurePreserving
#print axioms MaxCaterpillar.TR.polarized_of_chamber
#print axioms MaxCaterpillar.TR.laplace_chainSource
