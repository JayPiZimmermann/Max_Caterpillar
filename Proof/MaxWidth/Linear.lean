import Proof.MaxWidth.Fan

/-! # Even subspaces and the second hidden width -/

open BigOperators FiniteDimensional
namespace MaxWidth
open Exchange
namespace LinearWidth

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- A point detects every nonzero form in a finite family. -/
lemma genericPoint {ι : Type} (f : ι → V →ₗ[ℝ] ℝ) (s : Finset ι) :
    ∃ x : V, ∀ i ∈ s, f i x = 0 → ∀ y, f i y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx⟩ := ih
    by_cases h : ∀ y, f i y = 0
    · exact ⟨x, fun j hj => by
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact fun _ => h
        · exact hx j hj⟩
    push_neg at h
    obtain ⟨y,hy⟩ := h
    obtain ⟨t,ht⟩ := Infinite.exists_not_mem_finset
      ((insert i s).image fun j => -(f j x) / f j y)
    refine ⟨x + t • y, fun j hj hz => ?_⟩
    rw [map_add, map_smul, smul_eq_mul] at hz
    by_cases he : f j y = 0
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hy he).elim
      · exact hx j hj (by simpa [he] using hz)
    · exact (ht (Finset.mem_image.mpr ⟨j,hj, ((eq_div_iff he).mpr (by linarith)).symm⟩)).elim

variable {n a b : ℕ} [NeZero n]

/-- The subspace may be parametrized by any injective linear map. -/
lemma evenDimension (s : Finset (Fin n)) [FiniteDimensional ℝ V]
    (F : V →ₗ[ℝ] Point n) (inj : Function.Injective F)
    (supp : ∀ x i, i ∉ s → F x i = 0)
    (even : ∀ x, Maximum n (F x) = Maximum n (-F x)) :
    2 * finrank ℝ V ≤ s.card := by
  classical
  induction s using Finset.strongInductionOn generalizing V with
  | _ s ih =>
    let p : Fin n → V →ₗ[ℝ] ℝ := fun i => (LinearMap.proj i).comp F
    obtain ⟨x,hx⟩ := genericPoint (fun ij : Fin n × Fin n => p ij.1 + p ij.2) Finset.univ
    have pair (i j) : F x i + F x j = 0 → ∀ y, F y i + F y j = 0 :=
      hx (i,j) (Finset.mem_univ _)
    obtain ⟨i,hi⟩ := exists_eq_Maximum (F x)
    obtain ⟨j,hj⟩ := exists_eq_Maximum (-F x)
    rw [Pi.neg_apply] at hj
    have opp : F x i + F x j = 0 := by linarith [even x]
    by_cases h : F x i = 0
    · have hzero (y : V) : y = 0 := by
        apply inj
        rw [map_zero]
        ext k
        have lo := le_Maximum (-F x) k
        rw [Pi.neg_apply] at lo
        have hk : F x k + F x k = 0 := by linarith [le_Maximum (F x) k]
        change F y k = 0
        linarith [pair k k hk y]
      haveI : Subsingleton V := ⟨fun u v => (hzero u).trans (hzero v).symm⟩
      simp [finrank_zero_of_subsingleton]
    have mi : i ∈ s := by_contra fun hn => h (supp x i hn)
    have mj : j ∈ s := by_contra fun hn => h (by linarith [supp x j hn])
    have ne : j ≠ i := by intro e; subst j; apply h; linarith
    have mj' := Finset.mem_erase.mpr ⟨ne,mj⟩
    let K := LinearMap.ker (p i)
    have sub := lt_trans (Finset.erase_ssubset mj') (Finset.erase_ssubset mi)
    have small := ih _ sub (F.comp K.subtype) (inj.comp Subtype.val_injective)
      (by
        intro y k hk
        change F y.val k = 0
        have z : F y.val i = 0 := y.property
        by_cases ki : k = i
        · exact ki.symm ▸ z
        by_cases kj : k = j
        · subst k; linarith [pair i j opp y.val]
        exact supp _ _ (fun hm => hk (Finset.mem_erase.mpr
          ⟨kj,Finset.mem_erase.mpr ⟨ki,hm⟩⟩)))
      (fun y => even y.val)
    have r := (p i).range.finrank_le
    rw [finrank_self] at r
    have c := Finset.card_erase_add_one mj'
    have d := Finset.card_erase_add_one mi
    linarith [(p i).finrank_range_add_finrank_ker]

/-- The linear difference between the second preactivations at x and −x. -/
noncomputable def difference (M : Fan n a b) : Point n →ₗ[ℝ] Point b where
  toFun x k := 2 * lin (M.U k) x + ∑ j, M.W k j * lin (M.A j) x
  map_add' x y := by
    ext k
    simp only [Pi.add_apply, lin_add_right, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' t x := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, lin_smul_right, mul_add, Finset.mul_sum]
    apply congrArg₂ (· + ·) (mul_left_comm _ _ _)
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma evenKernel (M : Fan n a b) (x : Point n) (hx : x ∈ LinearMap.ker (difference M)) :
    M.eval x = M.eval (-x) := by
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg (fun z => M.d k * D (M.base k) z)
  apply sub_eq_zero.mp
  have neg (w : Point n) : lin w (-x) = -lin w x := by simp [lin, Finset.sum_neg_distrib]
  have sub (t : ℝ) : relu t - relu (-t) = t := by
    unfold relu
    rcases le_total 0 t with h|h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]; ring
  unfold Fan.inner
  rw [add_sub_add_comm]
  simp only [← Finset.sum_sub_distrib, ← mul_sub, neg, sub, sub_neg_eq_add, ← two_mul]
  exact congrFun (LinearMap.mem_ker.mp hx) k

end LinearWidth
open LinearWidth

/-- Every exact two-hidden-layer MAX network needs at least half the
input dimension in the second hidden layer, regardless of first width. -/
theorem linear_second_width {n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) : n ≤ 2*b := by
  obtain ⟨M,hM,_,_⟩ := diagonal net he
  let L := difference M
  have hk := evenDimension Finset.univ L.ker.subtype Subtype.val_injective
    (by simp) (fun x => by
      change Maximum n x.val = Maximum n (-x.val)
      rw [← hM, ← hM]
      exact evenKernel M _ x.property)
  have hr := L.range.finrank_le
  have hn := L.finrank_range_add_finrank_ker
  simp only [Point, finrank_fintype_fun_eq_card, Finset.card_univ, Fintype.card_fin] at hk hr hn
  linarith

end MaxWidth
