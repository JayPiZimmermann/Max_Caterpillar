import MaxCaterpillar.Exponential.Main
import MaxCaterpillar.Exponential.Lower.PairWidth
import Proof.MaxWidth.Linear

/-! # Exact MAX with a fixed first hidden layer

The first bound permits arbitrary biases and arbitrary real weights. Only
the support of each zero-sum row matters. The last theorem holds the entire
first hidden layer of the exponential construction fixed, including its
biases, while minimizing the second hidden layer width.

Build this module with `lake build MaxCaterpillar.Exponential.Fixed`.
-/

open BigOperators Finset
open scoped Classical
namespace MaxCaterpillar
open MaxNN.Caterpillar.Corrections MaxNN.Width
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork

/-- An exponential lower bound if every zero-sum row in the first
hidden layer uses at most two input coordinates. -/
theorem pair_support_lower {n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x)
    (hs : ∀ i, ∑ j, net.W₁ i j = 0 →
      (univ.filter fun j => net.W₁ i j ≠ 0).card ≤ 2) :
    (3/4:ℝ)^5 * ((4+2*Real.sqrt 3)/7)^n ≤ (b:ℝ) := by
  let M : MaxWidth.Network n a b := ⟨net.W₁,net.b₁,net.W₂,net.b₂,net.w₃,net.b₃⟩
  have H : ∀ x, M.eval x = MaxWidth.Maximum n x := he
  by_cases h : n < 5
  · have hb : (1:ℝ) ≤ b := by
      have := MaxWidth.linear_second_width M H
      have := NeZero.pos n
      exact_mod_cast (show 1 ≤ b by omega)
    have z : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    have le : ((4+2*Real.sqrt 3)/7)^n ≤ (8/7:ℝ)^4 :=
      (pow_le_pow_left (by positivity) (by linarith only [z]) n).trans
        (pow_le_pow_right (by norm_num) (by omega))
    exact (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ (3/4)^5)).trans
      ((by norm_num : (3/4:ℝ)^5 * (8/7)^4 ≤ 1).trans hb)
  obtain ⟨N,hN,hz,ha⟩ := Exchange.diagonal M H
  have small (i) : (rowSupport (N.A i)).card ≤ 2 := by
    rcases ha i with e|e
    · rw [e]; exact hs i (by change ∑ j, M.W₁ i j = 0; rw [← e]; exact hz i)
    · simp [e,rowSupport]
  exact MaxWidth.Fixed.pair_bound hN hz small (le_of_not_gt h)

private lemma compact_small {n : ℕ} (i : Fin (compactWidth n)) :
    (univ.filter fun j => (compactFeatureLayer n).A i j ≠ 0).card ≤ 2 := by
  have sm (v w : Fin (n+1)) (A : Fin (n+1) → ℝ)
      (z : ∀ j, j ≠ v → j ≠ w → A j = 0) :
      (univ.filter fun j => A j ≠ 0).card ≤ 2 := by
    apply le_trans (b := ({v,w} : Finset _).card)
    · apply card_le_of_subset
      intro j hj
      by_contra h
      simp only [mem_insert,mem_singleton,not_or] at h
      exact (mem_filter.mp hj).2 (z j h.1 h.2)
    · exact (card_insert_le _ _).trans (by simp)
  unfold compactWidth at i
  refine Fin.addCases (fun k => ?_) (fun l => ?_) i
  · apply sm 0 0
    intro j h _
    simp [compactFeatureLayer,MaxNN.Affine.stack,rootSignRows,h]
  · refine Fin.addCases (fun k => ?_) (fun q => ?_) l
    · apply sm k.succ 0
      intro j h g
      simp [compactFeatureLayer,MaxNN.Affine.stack,reverseStarRows,h,g]
    · apply sm (prFst q) (prSnd q)
      intro j h g
      simp [compactFeatureLayer,MaxNN.Affine.stack,pairRows,h,g]

/-- Every realization with the specified first hidden weights has exponential
second hidden width, even if its biases are allowed to change. -/
theorem fixed_first_lower {n b : ℕ} (net : Network (n+1) (compactWidth n) b)
    (hw : net.W₁ = (compactFeatureLayer n).A)
    (he : ∀ x, net.eval x = Maximum (n+1) x) :
    (3/4:ℝ)^5 * ((4+2*Real.sqrt 3)/7)^(n+1) ≤ (b:ℝ) := by
  apply pair_support_lower net he
  rw [hw]
  exact fun i _ => compact_small i

open Exponential in
theorem fixed_first_upper (n : ℕ) :
    ∃ b ≤ 9^(n+1), ∃ net : Network (n+1) (compactWidth n) b,
      net.W₁ = (compactFeatureLayer n).A ∧ net.b₁ = (compactFeatureLayer n).b ∧
      ∀ x, net.eval x = Maximum (n+1) x := by
  obtain ⟨V,hcard,hsh,hm⟩ := expansion (n+1)
  obtain ⟨net,hw,hb,he,_⟩ := compile_fixed n V hsh hm
  refine ⟨V.card+2,?_,net,hw,hb,he⟩
  have lo : 1 ≤ Real.sqrt 17 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hi : Real.sqrt 17 ≤ 21/5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have a : ((71+17*Real.sqrt 17)/16)^(n+1) ≤ (9:ℝ)^(n+1) :=
    pow_le_pow_left (by positivity) (by linarith only [hi]) _
  have bound : (V.card:ℝ) ≤ 1/2 * (9:ℝ)^(n+1) := by
    apply hcard.trans
    apply mul_le_mul_of_nonneg_left
      (le_trans (sub_le_self _ (by positivity)) a) (by linarith only [lo]) |>.trans
    exact mul_le_mul_of_nonneg_right (by linarith only [hi]) (by positivity)
  have size := pow_le_pow_right (by norm_num : (1:ℝ) ≤ 9) (show 1 ≤ n+1 by omega)
  rw [pow_one] at size
  exact_mod_cast (show (V.card:ℝ)+2 ≤ 9^(n+1) by linarith only [size,bound])

/-- For N = n+1 inputs the minimum second hidden width with the first
hidden layer fixed as in the construction is 2^Θ(N). -/
theorem fixed_first_theta (n : ℕ) :
    ∃ w : ℕ, IsLeast {b : ℕ | ∃ net : Network (n+1) (compactWidth n) b,
      net.W₁ = (compactFeatureLayer n).A ∧ net.b₁ = (compactFeatureLayer n).b ∧
      ∀ x, net.eval x = Maximum (n+1) x} w ∧
      (3/4:ℝ)^5 * ((4+2*Real.sqrt 3)/7)^(n+1) ≤ (w:ℝ) ∧ w ≤ 9^(n+1) := by
  classical
  let P := fun b => ∃ net : Network (n+1) (compactWidth n) b,
    net.W₁ = (compactFeatureLayer n).A ∧ net.b₁ = (compactFeatureLayer n).b ∧
    ∀ x, net.eval x = Maximum (n+1) x
  obtain ⟨b,hb,h⟩ := fixed_first_upper n
  have ex : ∃ w, P w := ⟨b,h⟩
  obtain ⟨net,hw,_,he⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex,⟨Nat.find_spec ex,fun _ => Nat.find_min' ex⟩,
    fixed_first_lower net hw he,(Nat.find_min' ex h).trans hb⟩

end MaxCaterpillar
