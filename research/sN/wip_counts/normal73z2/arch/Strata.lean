import MaxCaterpillar.Fiber.First65
import MaxCaterpillar.Fiber.Count65.TripleLocality
import MaxCaterpillar.Fiber.Count65.TwoInvariantPairing.CarrierPlane
import research.sN.wip_counts.normal73z2.arch.SevenRows

/-! # Seven first-hidden-layer rows: coordinate-sum strata

Necessary conditions on the first weight matrix of an exact Max4 network with seven
first-hidden-layer neurons (any second width, arbitrary biases). Rows of `W₁` are split by the
sign of their coordinate sum: `p` positive, `z` zero ("invariant rows"), `n` negative.

* `max4_two_invariant_rows` (any first width): there are two distinct nonzero rows with zero
  coordinate sum.
* `max4_seven_rows_strata` : `(p,z,n)` is one of
  `(2,2,3), (3,2,2), (2,3,2), (1,4,2), (2,4,1), (1,5,1)`.
* `max4_seven_two_invariant_frame` : in the strata with `z = 2` the two invariant rows are
  positive multiples of `e_p - e_q`, `e_r - e_s` for a perfect matching `{p,q},{r,s}`, and on
  the side of the diagonal that has exactly two rows, these two rows are supported on the
  coordinates `q`, `s` and are linearly independent there.
* `max4_seven_single_carriers` : in the stratum `(1,5,1)` the unique row of negative sum is a
  negative multiple of the unique row of positive sum.

These are classification lemmas only; they do not classify the second hidden layer.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipNormal73z2.C74

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Count65

/-- Every exact Max4 network has two distinct nonzero first-hidden-layer rows with zero
coordinate sum. -/
theorem max4_two_invariant_rows {h₁ h₂ : ℕ} (net : Network 4 h₁ h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x) :
    ∃ j k : Fin h₁, j ≠ k ∧ (∑ i, net.W₁ j i) = 0 ∧ (∑ i, net.W₁ k i) = 0 ∧
      net.W₁ j ≠ 0 ∧ net.W₁ k ≠ 0 := by
  obtain ⟨j, hj, -, hj0⟩ := network_invariant_row_omits_coordinate net hnet 0
  have hex : ∃ i, net.W₁ j i ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hj0 (funext hall)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨k, hk, hki, hk0⟩ := network_invariant_row_omits_coordinate net hnet i
  refine ⟨j, k, ?_, hj, hk, hj0, hk0⟩
  rintro rfl
  exact hi hki

/-- At least two rows have zero coordinate sum. -/
theorem max4_two_le_card_invariant {h₁ h₂ : ℕ} (net : Network 4 h₁ h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x) :
    2 ≤ (Finset.univ.filter fun j : Fin h₁ => (∑ i, net.W₁ j i) = 0).card := by
  obtain ⟨j, k, hjk, hj, hk, -, -⟩ := max4_two_invariant_rows net hnet
  exact Finset.one_lt_card.2 ⟨j, by simp [hj], k, by simp [hk], hjk⟩

/-- **Coordinate-sum strata of seven first-hidden-layer rows.** -/
theorem max4_seven_rows_strata {h₂ : ℕ} (net : Network 4 7 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x) :
    ∃ p z n : ℕ,
      p = (Finset.univ.filter fun j : Fin 7 => 0 < ∑ i, net.W₁ j i).card ∧
      z = (Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) = 0).card ∧
      n = (Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) < 0).card ∧
      ((p = 2 ∧ z = 2 ∧ n = 3) ∨ (p = 3 ∧ z = 2 ∧ n = 2) ∨ (p = 2 ∧ z = 3 ∧ n = 2) ∨
        (p = 1 ∧ z = 4 ∧ n = 2) ∨ (p = 2 ∧ z = 4 ∧ n = 1) ∨ (p = 1 ∧ z = 5 ∧ n = 1)) := by
  have hz := net.toZ_eval_of_max hnet
  have a1 : 4 ≤ (Finset.univ.filter fun j : Fin 7 => 0 ≤ ∑ i, net.W₁ j i).card :=
    net.toZ.card_nonneg hz
  have a2 : 4 ≤ (Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) ≤ 0).card :=
    net.toZ.card_nonpos hz
  obtain ⟨j, hj⟩ := net.toZ.exists_neg hz
  obtain ⟨j', hj'⟩ := net.toZ.exists_pos hz
  have a3 : 1 ≤ (Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) < 0).card :=
    Finset.card_pos.2 ⟨j, by simpa using hj⟩
  have a4 : 1 ≤ (Finset.univ.filter fun j : Fin 7 => 0 < ∑ i, net.W₁ j i).card :=
    Finset.card_pos.2 ⟨j', by simpa using hj'⟩
  have a5 := max4_two_le_card_invariant net hnet
  have b1 := card_filter_split (fun j : Fin 7 => ∑ i, net.W₁ j i)
  have c1 := card_nonneg_split (fun j : Fin 7 => ∑ i, net.W₁ j i)
  have c2 := card_nonpos_split (fun j : Fin 7 => ∑ i, net.W₁ j i)
  rw [Fintype.card_fin] at b1
  have hM : ¬ ((Finset.univ.filter fun j : Fin 7 => 0 < ∑ i, net.W₁ j i).card = 1 ∧
      (Finset.univ.filter fun j : Fin 7 => 0 ≤ ∑ i, net.W₁ j i).card = 4) := fun h =>
    net.toZ.lemmaM le_rfl hz h.1 h.2
  have hM' : ¬ ((Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) < 0).card = 1 ∧
      (Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) ≤ 0).card = 4) := fun h =>
    net.toZ.lemmaM_neg le_rfl hz h.1 h.2
  refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
  generalize (Finset.univ.filter fun j : Fin 7 => 0 < ∑ i, net.W₁ j i).card = P at *
  generalize (Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) = 0).card = Z at *
  generalize (Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) < 0).card = M at *
  generalize (Finset.univ.filter fun j : Fin 7 => 0 ≤ ∑ i, net.W₁ j i).card = A at *
  generalize (Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) ≤ 0).card = B at *
  subst c1 c2
  clear hj hj' hz hnet
  have hsum : P + Z + M = 7 := b1
  have hMv : M = 7 - (P + Z) := by rw [← hsum, Nat.add_sub_cancel_left]
  have hPle : P ≤ 4 := by linarith only [hsum, a5, a3]
  have hZle : Z ≤ 5 := by linarith only [hsum, a4, a3]
  subst hMv
  clear hsum b1
  interval_cases P <;> interval_cases Z <;>
    first
    | (norm_num at a1; done)
    | (norm_num at a2; done)
    | (norm_num at a3; done)
    | (norm_num at hM; done)
    | (norm_num at hM'; done)
    | norm_num

/-- **The strata with two invariant rows.** If exactly two of the seven rows have zero
coordinate sum, they are positive multiples of `e_p - e_q` and `e_r - e_s` for a perfect
matching `{p,q}, {r,s}` of the four inputs; on one side of the diagonal there are exactly two
rows, and these two rows are supported on the coordinates `q`, `s` and independent there. -/
theorem max4_seven_two_invariant_frame {h₂ : ℕ} (net : Network 4 7 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hcard : (Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) = 0).card = 2) :
    ∃ j k : Fin 7, ∃ p q r s : Fin 4, ∃ ca cb : ℝ,
      j ≠ k ∧
      (Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) = 0) = {j, k} ∧
      p ≠ q ∧ r ≠ s ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ 0 < ca ∧ 0 < cb ∧
      (∀ i, net.W₁ j i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0)) ∧
      (∀ i, net.W₁ k i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0)) ∧
      ∃ a b : Fin 7, a ≠ b ∧
        net.W₁ a q * net.W₁ b s - net.W₁ a s * net.W₁ b q ≠ 0 ∧
        (∀ i, i ≠ q → i ≠ s → net.W₁ a i = 0 ∧ net.W₁ b i = 0) ∧
        ((Finset.univ.filter fun j : Fin 7 => 0 < ∑ i, net.W₁ j i) = {a, b} ∨
          (Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) < 0) = {a, b}) := by
  classical
  obtain ⟨j, k, hjk, hset⟩ := Finset.card_eq_two.1 hcard
  have hmem : ∀ e : Fin 7, (∑ i, net.W₁ e i) = 0 → e = j ∨ e = k := by
    intro e he
    have hm : e ∈ Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) = 0 := by simp [he]
    rw [hset] at hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hj : ∑ i, net.W₁ j i = 0 := by
    have hm : j ∈ Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) = 0 := by
      rw [hset]; simp
    simpa using hm
  have hk : ∑ i, net.W₁ k i = 0 := by
    have hm : k ∈ Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) = 0 := by
      rw [hset]; simp
    simpa using hm
  obtain ⟨u, v, huv, hu, hv, hu0, hv0⟩ := max4_two_invariant_rows net hnet
  have hj0 : net.W₁ j ≠ 0 := by
    rcases hmem u hu with rfl | rfl
    · exact hu0
    · rcases hmem v hv with rfl | rfl
      · exact hv0
      · exact (huv rfl).elim
  have hk0 : net.W₁ k ≠ 0 := by
    rcases hmem u hu with rfl | rfl
    · rcases hmem v hv with rfl | rfl
      · exact (huv rfl).elim
      · exact hv0
    · exact hu0
  have hdisj : ∀ i, net.W₁ j i = 0 ∨ net.W₁ k i = 0 := by
    intro i
    obtain ⟨a, ha, hai, -⟩ := network_invariant_row_omits_coordinate net hnet i
    rcases hmem a ha with rfl | rfl
    · exact Or.inl hai
    · exact Or.inr hai
  obtain ⟨p, q, r, s, ca, cb, hpq, hrs, hpr, hps, hqr, hqs, hca, hcb, hAj, hAk⟩ :=
    complementary_positive_coordinate_differences (net.W₁ j) (net.W₁ k) hj hk hj0 hk0 hdisj
  have hroots : ∀ e, net.toZ.s e = 0 →
      (∃ t : ℝ, 0 < t ∧ net.toZ.A e = t • (unitVec p - unitVec q)) ∨
      (∃ t : ℝ, 0 < t ∧ net.toZ.A e = t • (unitVec r - unitVec s)) := by
    intro e he
    have he' : (∑ i, net.W₁ e i) = 0 := by
      simpa only [ZNet.s, Network.toZ] using he
    rcases hmem e he' with rfl | rfl
    · exact Or.inl ⟨ca, hca, root_vector_of_coordinates _ p q ca hAj⟩
    · exact Or.inr ⟨cb, hcb, root_vector_of_coordinates _ r s cb hAk⟩
  have hz := net.toZ_eval_of_max hnet
  obtain ⟨P, Z, M, hP, hZ, hM, hstr⟩ := max4_seven_rows_strata net hnet
  have hside : (Finset.univ.filter fun j : Fin 7 => 0 < ∑ i, net.W₁ j i).card = 2 ∨
      (Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) < 0).card = 2 := by
    rw [← hP, ← hM]
    rw [hcard] at hZ
    rcases hstr with ⟨h1, -, -⟩ | ⟨-, -, h3⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩
    · exact Or.inl h1
    · exact Or.inr h3
    · exact absurd (hZ.symm.trans h2) (by norm_num)
    · exact absurd (hZ.symm.trans h2) (by norm_num)
    · exact absurd (hZ.symm.trans h2) (by norm_num)
    · exact absurd (hZ.symm.trans h2) (by norm_num)
  refine ⟨j, k, p, q, r, s, ca, cb, hjk, hset, hpq, hrs, hpr, hps, hqr, hqs, hca, hcb,
    hAj, hAk, ?_⟩
  rcases hside with h2 | h2
  · obtain ⟨a, b, hab, hpos⟩ := Finset.card_eq_two.mp h2
    have hcar : ∀ e, 0 < (1 : ℝ) * net.toZ.s e → e = a ∨ e = b := by
      intro e he
      have hm : e ∈ Finset.univ.filter fun j : Fin 7 => 0 < ∑ i, net.W₁ j i := by
        simpa only [one_mul, Finset.mem_filter, Finset.mem_univ, true_and,
          ZNet.s, Network.toZ] using he
      rw [hpos] at hm
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have hg := two_carriers_anchor_geometry net.toZ hz p q r s hpq hpr hps hqr hqs hrs
      hroots 1 (by norm_num) a b hcar
    exact ⟨a, b, hab, hg.1, hg.2, Or.inl hpos⟩
  · obtain ⟨a, b, hab, hneg⟩ := Finset.card_eq_two.mp h2
    have hcar : ∀ e, 0 < (-1 : ℝ) * net.toZ.s e → e = a ∨ e = b := by
      intro e he
      have hs : net.toZ.s e < 0 := by linarith
      have hm : e ∈ Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) < 0 := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
          ZNet.s, Network.toZ] using hs
      rw [hneg] at hm
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have hg := two_carriers_anchor_geometry net.toZ hz p q r s hpq hpr hps hqr hqs hrs
      hroots (-1) (by norm_num) a b hcar
    exact ⟨a, b, hab, hg.1, hg.2, Or.inr hneg⟩

/-- **The stratum `(1,5,1)`.** If exactly one row has positive and exactly one row has
negative coordinate sum, the latter is a negative multiple of the former. -/
theorem max4_seven_single_carriers {h₁ h₂ : ℕ} (net : Network 4 h₁ h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hp1 : (Finset.univ.filter fun j : Fin h₁ => 0 < ∑ i, net.W₁ j i).card = 1)
    (hn1 : (Finset.univ.filter fun j : Fin h₁ => (∑ i, net.W₁ j i) < 0).card = 1) :
    ∃ a b : Fin h₁, ∃ c : ℝ, a ≠ b ∧ 0 < c ∧ 0 < ∑ i, net.W₁ a i ∧ (∑ i, net.W₁ b i) < 0 ∧
      net.W₁ b = (-c) • net.W₁ a ∧ ∀ j, j ≠ a → j ≠ b → (∑ i, net.W₁ j i) = 0 := by
  classical
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hp1
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hn1
  have hsp : 0 < ∑ i, net.W₁ p i := by
    have hm : p ∈ Finset.univ.filter fun j : Fin h₁ => 0 < ∑ i, net.W₁ j i := by
      rw [hp]; simp
    simpa using hm
  have hsq : (∑ i, net.W₁ q i) < 0 := by
    have hm : q ∈ Finset.univ.filter fun j : Fin h₁ => (∑ i, net.W₁ j i) < 0 := by
      rw [hq]; simp
    simpa using hm
  have hpq : p ≠ q := by intro he; subst q; linarith
  have hother : ∀ j, j ≠ p → j ≠ q → (∑ i, net.W₁ j i) = 0 := by
    intro j hjp hjq
    have hpos : ¬ 0 < ∑ i, net.W₁ j i := by
      intro hj
      have hm : j ∈ Finset.univ.filter fun j : Fin h₁ => 0 < ∑ i, net.W₁ j i := by simp [hj]
      rw [hp] at hm
      exact hjp (Finset.mem_singleton.1 hm)
    have hneg : ¬ (∑ i, net.W₁ j i) < 0 := by
      intro hj
      have hm : j ∈ Finset.univ.filter fun j : Fin h₁ => (∑ i, net.W₁ j i) < 0 := by
        simp [hj]
      rw [hq] at hm
      exact hjq (Finset.mem_singleton.1 hm)
    exact le_antisymm (not_lt.1 hpos) (not_lt.1 hneg)
  have he := Frontier.single_carrier_rows_proportional net hnet p q hsp hsq hother
  refine ⟨p, q, -((∑ i, net.W₁ q i) / ∑ i, net.W₁ p i), hpq,
    neg_pos.2 (div_neg_of_neg_of_pos hsq hsp), hsp, hsq, ?_, hother⟩
  simpa only [neg_neg] using he

end MaxCaterpillar.Fiber.WipNormal73z2.C74
