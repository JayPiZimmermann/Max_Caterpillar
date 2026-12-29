import MaxCaterpillar.Exponential.Lower.Selection

/-! A sum over all possible ties. Pair each weight with its value on
the complementary set, then split the Boolean cube one coordinate at a time. -/
open MaxWidth Exchange Finset BigOperators
open scoped Classical
noncomputable section
namespace MaxWidth.Fixed
variable {n a b : ℕ}

lemma cube (U : Finset (Fin n)) (f g : Finset (Fin n) → ℝ)
    (h : ∀ T, f T * g T = (3/4:ℝ)^n)
    (hf : ∀ v T, 3/4 * f T ≤ f (insert v T))
    (hg : ∀ v T, 3/4 * g T ≤ g (insert v T)) :
    (∑ T in U.powerset, f T) * (∑ T in U.powerset, g T) ≤
      (3/4:ℝ)^n * (49/12:ℝ)^U.card := by
  induction U using Finset.induction_on generalizing f g with
  | empty => simp [h]
  | @insert v U hv ih =>
    have H := ih f g h hf hg
    have sw (w) (T : Finset (Fin n)) : insert v (insert w T) = insert w (insert v T) := by
      ext i; simp; tauto
    have J := ih (fun T => f (insert v T)) (fun T => g (insert v T)) (fun T => h _)
      (fun w T => by dsimp only; rw [sw]; exact hf _ _)
      (fun w T => by dsimp only; rw [sw]; exact hg _ _)
    have step (F : Finset (Fin n) → ℝ) (s : ∀ v T, 3/4 * F T ≤ F (insert v T)) :
        0 ≤ (∑ T in U.powerset, F (insert v T)) - 3/4 * ∑ T in U.powerset, F T := by
      rw [mul_sum]
      exact sub_nonneg.mpr (sum_le_sum fun T _ => s _ _)
    rw [sum_powerset_insert hv,sum_powerset_insert hv,card_insert_of_not_mem hv,pow_succ]
    linarith only [H,J,mul_nonneg (step f hf) (step g hg)]

def exponent (N : Fan n a b) (k : Fin b) (T : Finset (Fin n)) :=
  T.card + size N k Tᶜ - size N k T

def wt (N : Fan n a b) (k : Fin b) (T : Finset (Fin n)) :=
  (3/4:ℝ)^exponent N k T

lemma change_one (N : Fan n a b) (k : Fin b) (v : Fin n) (T : Finset (Fin n)) :
    3/4 * wt N k T ≤ wt N k (insert v T) ∧
    3/4 * wt N k (insert v T) ≤ wt N k T := by
  by_cases hv : v ∈ T
  · rw [insert_eq_of_mem hv]
    have p : 0 ≤ wt N k T := by unfold wt; positivity
    constructor <;> linarith
  have E : (insert v T)ᶜ = Tᶜ.erase v := by ext x; simp
  have a := size_mono N k (subset_insert v T)
  have b := size_mono N k (erase_subset v Tᶜ)
  have c := size_erase N k (insert v T) v
  rw [erase_insert hv] at c
  have d := size_erase N k Tᶜ v
  unfold wt exponent
  rw [E,card_insert_of_not_mem hv,← pow_succ,← pow_succ]
  constructor <;> apply pow_le_pow_of_le_one (by norm_num) (by norm_num) <;> omega

lemma weight_sum (N : Fan n a b) (k : Fin b) :
    ∑ T : Finset (Fin n), wt N k T ≤ (7/4:ℝ)^n := by
  let f := wt N k
  have pair (T : Finset (Fin n)) : f T * f Tᶜ = (3/4:ℝ)^n := by
    dsimp only [f,wt,exponent]
    rw [compl_compl,← pow_add]
    congr 1
    have h₁ := size_le N k T
    have h₂ := size_le N k Tᶜ
    have h₃ : T.card + Tᶜ.card = n := by
      rw [card_compl,Fintype.card_fin,Nat.add_sub_of_le (by simpa using card_le_univ T)]
    have h₄ := Nat.sub_add_cancel (h₁.trans (Nat.le_add_right _ (size N k Tᶜ)))
    have h₅ := Nat.sub_add_cancel (h₂.trans (Nat.le_add_right _ (size N k T)))
    linarith only [h₃,h₄,h₅]
  have flip (v) (T : Finset (Fin n)) : 3/4 * f Tᶜ ≤ f (insert v T)ᶜ := by
    by_cases h : v ∈ T
    · rw [insert_eq_of_mem h]
      have p : 0 ≤ f Tᶜ := by dsimp only [f,wt]; positivity
      linarith
    have e : insert v (insert v T)ᶜ = Tᶜ := by
      ext w; by_cases a : w = v <;> simp [a,h]
    exact (show 3/4 * f (insert v (insert v T)ᶜ) ≤ f (insert v T)ᶜ from
      (change_one N k v _).2) |> fun h => by rwa [e] at h
  have H := cube univ f (fun T => f Tᶜ) pair (fun v T => (change_one N k v T).1) flip
  have eq : ∑ T : Finset (Fin n), f Tᶜ = ∑ T, f T :=
    Equiv.sum_comp (⟨fun T => Tᶜ,fun T => Tᶜ,compl_compl,compl_compl⟩ : Finset (Fin n) ≃ Finset (Fin n)) f
  rw [powerset_univ,eq,card_univ,Fintype.card_fin,← mul_pow,
    show (3/4:ℝ)*(49/12)=(7/4)^2 by norm_num,pow_right_comm] at H
  change ∑ T, f T ≤ _
  nlinarith only [H,show (0:ℝ) ≤ (7/4)^n by positivity]

lemma binomial (x : ℝ) (U : Finset (Fin n)) :
    ∑ T in U.powerset, x^T.card = (1+x)^U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert v U hv ih =>
    rw [sum_powerset_insert hv,card_insert_of_not_mem hv,pow_succ',← ih,mul_add,mul_one,sum_mul]
    congr 1
    exact sum_congr rfl fun T h => by
      rw [card_insert_of_not_mem (not_mem_of_mem_powerset_of_not_mem h hv),pow_succ']

end MaxWidth.Fixed
