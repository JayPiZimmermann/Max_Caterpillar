import Proof.MaxWidth.Tradeoff

/-! # Refined support costs for injections -/

section
open MaxWidth
namespace Exchange.Counting.Perm.Refined

private lemma ratio (r : ℕ) (hr : 50 ≤ r) : 5*300^r ≤ 312^r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [pow_add,pow_add,← mul_assoc]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_of_le_left (by decide) _)

set_option maxHeartbeats 800000 in
theorem eightList {n a a₀ b r : ℕ} [NeZero n] (net : Network n a₀ b)
    (he : ∀ x, net.eval x = Maximum n x)
    (R : Fin a → Finset (Fin n)) (hR : Exchange.Lists net R) (hr : 25 ≤ r)
    (hn : 7569*r^2 ≤ n) (ha : 7569*r^2*a ≤ n^3) : 8^(2*r) < b := by
  by_contra! hb
  let L := 312*r
  have lp : 0 < L := by dsimp [L]; positivity
  have np := Nat.pos_of_ne_zero (NeZero.ne n)
  have hs : 6*(5*r+2*(L*(2*r))) ≤ n := by
    dsimp [L]
    linarith only [hn,Nat.le_self_pow (by decide : 2 ≠ 0) r]
  have hw : 5*(a*(50*((L*(2*r))*(5*r)^2+(L*(2*r))^2))) ≤ 2*n^4 := by
    calc
      _ = 101244000*(r^4*a) := by dsimp [L]; ring
      _ ≤ 2*7569^2*(r^4*a) := Nat.mul_le_mul_right _ (by decide)
      _ = 2*((7569*r^2*a)*(7569*r^2)) := by ring
      _ ≤ 2*(n^3*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hn)
      _ = _ := by ring
  have ht : 6*(a*(2*(5*r))^3) ≤ n^3*r := by
    calc
      _ = 6000*(r^3*a) := by ring
      _ ≤ 7569*(r^3*a) := Nat.mul_le_mul_right _ (by decide)
      _ = (7569*r^2*a)*r := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ha
  have hb' : 5*(b*(5*r)^(2*(2*r))) ≤ L^(2*r)*(2*r).factorial := by
    calc
      _ ≤ 5*(8^(2*r)*(5*r)^(2*(2*r))) := by gcongr
      _ = 5*((2*r)^(2*r)*(100*r)^(2*r)) := by
        rw [pow_mul _ 2 (2*r),← mul_pow,← mul_pow]
        congr 2
        ring
      _ ≤ 5*(((2*r).factorial * 3^(2*r))*(100*r)^(2*r)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (factorial_bound (2*r)))
      _ = (5*300^(2*r))*(r^(2*r)*(2*r).factorial) := by
        simp only [show 300 = 3*100 by decide,mul_pow]; ring
      _ ≤ 312^(2*r)*(r^(2*r)*(2*r).factorial) := Nat.mul_le_mul_right _ (ratio (2*r) (by omega))
      _ = _ := by dsimp [L]; simp only [mul_pow]; ring
  have h := integrate (p := (r:ℝ)/2) net he R hR (by positivity) lp hs (by positivity) (fun z hz => by
    have h : z*2 ≤ r := by exact_mod_cast (le_div_iff (by norm_num : (0:ℝ) < 2)).mp hz
    linarith only [h,hr])
  have fp := Nat.factorial_pos (2*r)
  let m : ℝ := ↑(5*r : ℕ)
  let M : ℝ := ↑(L*(2*r) : ℕ)
  have e₁ : 5*((a:ℝ)*(50*(M*m^2+M^2))/(n:ℝ)^4) ≤ 2 := by
    rw [← mul_div_assoc,div_le_iff (by positivity)]
    dsimp [M,m]; exact_mod_cast hw
  have e₂ : 3*((a:ℝ)*(2*m)^3/((n:ℝ)^3*(r/2))) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff (by positivity),one_mul]
    have t : 6*((a:ℝ)*(2*m)^3) ≤ (n:ℝ)^3*r := by dsimp [m]; exact_mod_cast ht
    linarith only [t]
  have e₃ : 5*((b:ℝ)*m^(2*(2*r))/((L:ℝ)^(2*r)*(2*r).factorial)) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff (by positivity),one_mul]
    dsimp [m]; exact_mod_cast hb'
  dsimp only at h
  rw [div_pow,div_pow,one_pow,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,
    mul_one,div_div,div_div] at h
  dsimp [m,M] at e₁ e₂ e₃
  linarith only [h,e₁,e₂,e₃]

end Exchange.Counting.Perm.Refined
end
