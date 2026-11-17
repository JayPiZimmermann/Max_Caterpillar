import research.sN.wip_counts.twogate73.Rows

/-! # twogate73 / Wall: free cross walls, generic points and slopes

* `crossTuple_facts` : a cross tuple consists of four distinct inputs.
* `exists_free_cross` : with at most four zero-sum rows and both frame pairs roots, some cross
  wall is free (six distinct root pairs would need six zero-sum rows).
* `dropZero`, `wall_locked'` : `wall_locked` with genericity required only for the nonzero
  zero-sum rows (zero rows are replaced by dead positive-sum rows).
* `generic_wall_point`, `vanish_closed_of_generic` : on a free wall all but finitely many ray
  points are generic, so an intercept vanishing at the generic points vanishes on the closed
  ray.
* `Expn`, `expn_near_wall`, `kappa_at_wall` : the frame expansion `κ (A - B) + Σ_y γ_y φ_y`
  equals `κ (x_a' - x_b')` near a cross wall whose vertices have `γ = 0`; a local form
  `K (x_a' - x_b')` at a wall point forces `K = κ`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (pick_pos pick_zero pick_neg wpt)

variable {h₁ h₂ : ℕ}

/-! ## Cross tuples -/

lemma crossTuple_facts {p q r s c' d' a' b' : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s)
    (hct : CrossTuple p q r s c' d' a' b') :
    a' ≠ b' ∧ a' ≠ c' ∧ a' ≠ d' ∧ b' ≠ c' ∧ b' ≠ d' ∧ c' ≠ d' ∧
      ∀ i : Fin 4, i = a' ∨ i = b' ∨ i = c' ∨ i = d' := by
  obtain ⟨⟨hc, ha⟩ | ⟨hc, ha⟩, ⟨hd, hb⟩ | ⟨hd, hb⟩⟩ := hct <;> rw [hc, ha, hd, hb]
  · refine ⟨hqs, hpq.symm, hqr, hps.symm, hrs.symm, hpr, fun i => ?_⟩
    rcases hcov i with h | h | h | h <;> simp [h]
  · refine ⟨hqr, hpq.symm, hqs, hpr.symm, hrs, hps, fun i => ?_⟩
    rcases hcov i with h | h | h | h <;> simp [h]
  · refine ⟨hps, hpq, hpr, hqs.symm, hrs.symm, hqr, fun i => ?_⟩
    rcases hcov i with h | h | h | h <;> simp [h]
  · refine ⟨hpr, hpq, hps, hqr.symm, hrs, hqs, fun i => ?_⟩
    rcases hcov i with h | h | h | h <;> simp [h]

lemma pair_ne {a b c d : Fin 4} (h1 : a ≠ c) (h2 : a ≠ d) :
    ({a, b} : Finset (Fin 4)) ≠ {c, d} := by
  intro h
  have : a ∈ ({c, d} : Finset (Fin 4)) := by
    rw [← h]
    exact Finset.mem_insert_self a {b}
  rw [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with e | e
  · exact h1 e
  · exact h2 e

lemma pair_ne' {a b c d : Fin 4} (h1 : b ≠ c) (h2 : b ≠ d) :
    ({a, b} : Finset (Fin 4)) ≠ {c, d} := by
  intro h
  have : b ∈ ({c, d} : Finset (Fin 4)) := by
    rw [← h]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  rw [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with e | e
  · exact h1 e
  · exact h2 e

lemma card_six {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) :
    ({{p, q}, {r, s}, {p, r}, {p, s}, {q, r}, {q, s}} : Finset (Finset (Fin 4))).card = 6 := by
  rw [Finset.card_insert_of_not_mem, Finset.card_insert_of_not_mem, Finset.card_insert_of_not_mem,
    Finset.card_insert_of_not_mem, Finset.card_insert_of_not_mem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    exact pair_ne' hqr.symm hrs
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨pair_ne hpq hpr, pair_ne hpq hps⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨pair_ne' hpr.symm hrs, pair_ne hpq hpr, pair_ne hpq hps⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨pair_ne' hps.symm hrs.symm, pair_ne hpr.symm hrs, pair_ne' hqs.symm hrs.symm,
      pair_ne hqr.symm hrs⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨pair_ne hpr hps, pair_ne' hpq.symm hqr, pair_ne' hpq.symm hqs, pair_ne hpq hpr,
      pair_ne hpq hps⟩

/-- **Some cross wall is free.** -/
theorem exists_free_cross (nt : ZNet 4 h₁ h₂) {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s)
    (hz : (Finset.univ.filter fun j => nt.s j = 0).card ≤ 4)
    (h01 : ¬ FreePair nt p q r s) (h23 : ¬ FreePair nt r s p q) :
    ∃ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' ∧ FreePair nt a' b' c' d' := by
  by_contra hno
  push_neg at hno
  have f1 := hno p r q s ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  have f2 := hno p s q r ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  have f3 := hno q r p s ⟨Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  have f4 := hno q s p r ⟨Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  have S := fun A : Point 4 => sum_four hpq hpr hps hqr hqs hrs hcov A
  have cv : ∀ a b c d : Fin 4, (p = a ∨ p = b ∨ p = c ∨ p = d) → (q = a ∨ q = b ∨ q = c ∨ q = d) →
      (r = a ∨ r = b ∨ r = c ∨ r = d) → (s = a ∨ s = b ∨ s = c ∨ s = d) →
      ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d := by
    intro a b c d hp hq hr hs i
    rcases hcov i with h | h | h | h <;> rw [h] <;> assumption
  have m1 := WipNormal73z2.C73.mem_image_of_not_freePair nt p q r s hpr hps hqr hqs hcov S h01
  have m2 := WipNormal73z2.C73.mem_image_of_not_freePair nt r s p q hpr.symm hqr.symm hps.symm
    hqs.symm (cv r s p q (by simp) (by simp) (by simp) (by simp))
    (fun A => by rw [S A]; ring) h23
  have m3 := WipNormal73z2.C73.mem_image_of_not_freePair nt q s p r hpq.symm hqr hps.symm
    hrs.symm (cv q s p r (by simp) (by simp) (by simp) (by simp))
    (fun A => by rw [S A]; ring) f1
  have m4 := WipNormal73z2.C73.mem_image_of_not_freePair nt q r p s hpq.symm hqs hpr.symm
    hrs (cv q r p s (by simp) (by simp) (by simp) (by simp))
    (fun A => by rw [S A]; ring) f2
  have m5 := WipNormal73z2.C73.mem_image_of_not_freePair nt p s q r hpq hpr hqs.symm
    hrs.symm (cv p s q r (by simp) (by simp) (by simp) (by simp))
    (fun A => by rw [S A]; ring) f3
  have m6 := WipNormal73z2.C73.mem_image_of_not_freePair nt p r q s hpq hps hqr.symm
    hrs (cv p r q s (by simp) (by simp) (by simp) (by simp))
    (fun A => by rw [S A]; ring) f4
  have hsub : ({{p, q}, {r, s}, {p, r}, {p, s}, {q, r}, {q, s}} : Finset (Finset (Fin 4))) ⊆
      (Finset.univ.filter fun j => nt.s j = 0).image
        (fun j => Finset.univ.filter fun i => nt.A j i ≠ 0) := by
    intro S' hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [m1, m2, m6, m5, m4, m3]
  have h1 := Finset.card_le_of_subset hsub
  rw [card_six hpq hpr hps hqr hqs hrs] at h1
  have h2 := Finset.card_image_le (s := Finset.univ.filter fun j => nt.s j = 0)
    (f := fun j => Finset.univ.filter fun i => nt.A j i ≠ 0)
  linarith

/-! ## Zero rows do not matter -/

/-- Replace every zero first-layer row by the dead positive-sum row `(1,1,1,1)` with zero
outgoing weights. -/
noncomputable def dropZero (nt : ZNet 4 h₁ h₂) : ZNet 4 h₁ h₂ where
  A j := if nt.A j = 0 then diag 1 else nt.A j
  W k j := if nt.A j = 0 then 0 else nt.W k j
  d := nt.d

lemma dropZero_A (nt : ZNet 4 h₁ h₂) (j : Fin h₁) :
    (dropZero nt).A j = if nt.A j = 0 then diag 1 else nt.A j := rfl

lemma dropZero_W (nt : ZNet 4 h₁ h₂) (k : Fin h₂) (j : Fin h₁) :
    (dropZero nt).W k j = if nt.A j = 0 then 0 else nt.W k j := rfl

lemma s_of_zero (nt : ZNet 4 h₁ h₂) {j : Fin h₁} (h : nt.A j = 0) : nt.s j = 0 := by
  unfold ZNet.s
  rw [h]
  simp

lemma dropZero_s (nt : ZNet 4 h₁ h₂) (j : Fin h₁) :
    (dropZero nt).s j = if nt.A j = 0 then 4 else nt.s j := by
  unfold ZNet.s
  rw [dropZero_A]
  split_ifs
  · simp [diag]
  · rfl

lemma dropZero_Gp (nt : ZNet 4 h₁ h₂) : (dropZero nt).Gp = nt.Gp := by
  funext k x
  unfold ZNet.Gp
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : nt.A j = 0
  · rw [dropZero_W, if_pos h, zero_mul, h, pick_zero (s_of_zero nt h), lin_zero_left, relu_zero',
      mul_zero]
  · rw [dropZero_W, if_neg h, dropZero_s, if_neg h, dropZero_A, if_neg h]

lemma dropZero_Tp (nt : ZNet 4 h₁ h₂) : (dropZero nt).Tp = nt.Tp := by
  funext k
  unfold ZNet.Tp
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : nt.A j = 0
  · rw [dropZero_W, if_pos h, zero_mul, pick_zero (s_of_zero nt h), mul_zero]
  · rw [dropZero_W, if_neg h, dropZero_s, if_neg h]

lemma dropZero_eval (nt : ZNet 4 h₁ h₂) (x : Point 4) : (dropZero nt).eval x = nt.eval x := by
  have hin : ∀ k, ∑ j, (dropZero nt).W k j * relu (lin ((dropZero nt).A j) x) =
      ∑ j, nt.W k j * relu (lin (nt.A j) x) := by
    intro k
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : nt.A j = 0
    · rw [dropZero_W, if_pos h, zero_mul, h, lin_zero_left, relu_zero', mul_zero]
    · rw [dropZero_W, if_neg h, dropZero_A, if_neg h]
  unfold ZNet.eval
  simp only [hin]
  rfl

/-- `wall_locked` with genericity only for the nonzero zero-sum rows. -/
theorem wall_locked' (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x)
    {n m c : Fin 3} (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c)
    (hTn : 0 < nt.Tp n) (hTm : nt.Tp m = 0) (hTc : nt.Tp c = 0)
    (hdm : nt.d m < 0) (hdc : 0 < nt.d c)
    (a b c' d' : Fin 4) (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d')
    (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (y : Point 4) (hy : y a = y b) (hc : y c' < y a) (hd : y d' < y a)
    (hgen : ∀ j, nt.s j = 0 → nt.A j ≠ 0 → lin (nt.A j) y ≠ 0) :
    nt.Gp c y = 0 ∧ ∃ k : ℝ, (∀ᶠ x in 𝓝 y, nt.Gp c x = k * (x a - x b)) ∧
      ((nt.Gp m y ≠ 0 ∧ nt.d c * |k| = 1) ∨
        ∃ k' : ℝ, (∀ᶠ x in 𝓝 y, nt.Gp m x = k' * (x a - x b)) ∧
          nt.d c * |k| + nt.d m * |k'| = 1) := by
  have hG := dropZero_Gp nt
  have hT := dropZero_Tp nt
  have hgen' : ∀ j, (dropZero nt).s j = 0 → lin ((dropZero nt).A j) y ≠ 0 := by
    intro j hs
    rw [dropZero_s] at hs
    by_cases hA : nt.A j = 0
    · rw [if_pos hA] at hs
      norm_num at hs
    · rw [if_neg hA] at hs
      rw [dropZero_A, if_neg hA]
      exact hgen j hs hA
  have key := wall_locked (dropZero nt) (fun x => by rw [dropZero_eval]; exact h x) hnm hnc hmc
    (by rw [hT]; exact hTn) (by rw [hT]; exact hTm) (by rw [hT]; exact hTc) hdm hdc
    a b c' d' hab hac had hbc hbd hcd y hy hc hd hgen'
  rw [hG] at key
  exact key

/-! ## Generic points of a free wall -/

lemma wpt_at_c {c d : Fin 4} (hcd : c ≠ d) (t : ℝ) : wpt c d t c = -t := by
  show (-t) * (unitVec c : Point 4) c + (-1) * (unitVec d : Point 4) c = -t
  rw [unitVec_self, unitVec_ne hcd]
  ring

lemma wpt_at_d {c d : Fin 4} (hcd : c ≠ d) (t : ℝ) : wpt c d t d = -1 := by
  show (-t) * (unitVec c : Point 4) d + (-1) * (unitVec d : Point 4) d = -1
  rw [unitVec_self, unitVec_ne hcd.symm]
  ring

lemma wpt_at_other {c d i : Fin 4} (hc : i ≠ c) (hd : i ≠ d) (t : ℝ) : wpt c d t i = 0 := by
  show (-t) * (unitVec c : Point 4) i + (-1) * (unitVec d : Point 4) i = 0
  rw [unitVec_ne hc, unitVec_ne hd]
  ring

lemma wpt_zero (c d : Fin 4) : wpt c d 0 = -unitVec d := by
  funext i
  show (-0) * (unitVec c : Point 4) i + (-1) * (unitVec d : Point 4) i = -(unitVec d : Point 4) i
  ring

lemma generic_wall_point (nt : ZNet 4 h₁ h₂) {a' b' c' d' : Fin 4} (hab : a' ≠ b') (hac : a' ≠ c')
    (had : a' ≠ d') (hbc : b' ≠ c') (hbd : b' ≠ d') (hcd : c' ≠ d')
    (hcov : ∀ i : Fin 4, i = a' ∨ i = b' ∨ i = c' ∨ i = d')
    (hfree : FreePair nt a' b' c' d') {lam : ℝ}
    (hlam : lam ∉ Finset.univ.image (fun j : Fin h₁ => -nt.A j d' / nt.A j c')) :
    ∀ j, nt.s j = 0 → nt.A j ≠ 0 → lin (nt.A j) (wpt c' d' lam) ≠ 0 := by
  intro j hs hA h0
  rw [lin_wpt] at h0
  obtain ⟨hc, hd⟩ := WipNormal73z2.R1S73.generic_of_not_mem nt c' d' lam hlam j (by linarith)
  have hab' := hfree j hs hc hd
  have hsum : nt.s j = nt.A j a' + nt.A j b' + nt.A j c' + nt.A j d' := by
    unfold ZNet.s
    exact sum_four hab hac had hbc hbd hcd hcov (nt.A j)
  rw [hs, hc, hd, ← hab'] at hsum
  have ha0 : nt.A j a' = 0 := by linarith
  apply hA
  funext i
  rcases hcov i with rfl | rfl | rfl | rfl
  · exact ha0
  · rw [← hab']
    exact ha0
  · exact hc
  · exact hd

/-- An intercept vanishing at the generic points of a free wall ray vanishes on the closed ray. -/
theorem vanish_closed_of_generic (nt : ZNet 4 h₁ h₂) (k : Fin h₂) {a' b' c' d' : Fin 4}
    (hab : a' ≠ b') (hac : a' ≠ c') (had : a' ≠ d') (hbc : b' ≠ c') (hbd : b' ≠ d')
    (hcd : c' ≠ d') (hcov : ∀ i : Fin 4, i = a' ∨ i = b' ∨ i = c' ∨ i = d')
    (hfree : FreePair nt a' b' c' d')
    (hgv : ∀ lam : ℝ, 0 < lam → (∀ j, nt.s j = 0 → nt.A j ≠ 0 → lin (nt.A j) (wpt c' d' lam) ≠ 0) →
      nt.Gp k (wpt c' d' lam) = 0) :
    ∀ t : ℝ, 0 ≤ t → nt.Gp k (wpt c' d' t) = 0 := by
  classical
  intro t0 ht0
  by_contra hne
  have hc : Continuous fun lam : ℝ => nt.Gp k (wpt c' d' lam) :=
    (WipNormal73z2.R1S73.continuous_Gp nt k).comp (WipNormal73z2.R1S73.continuous_wpt c' d')
  have hopen : ∀ᶠ lam in 𝓝 t0, nt.Gp k (wpt c' d' lam) ≠ 0 := hc.continuousAt.eventually_ne hne
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hopen
  obtain ⟨lam, hlamI, hlamB⟩ :=
    (Set.Ioo_infinite (show t0 < t0 + δ by linarith)).exists_not_mem_finset
      (Finset.univ.image (fun j : Fin h₁ => -nt.A j d' / nt.A j c'))
  have hpos : 0 < lam := lt_of_le_of_lt ht0 hlamI.1
  refine hball ?_ (hgv lam hpos (generic_wall_point nt hab hac had hbc hbd hcd hcov hfree hlamB))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hlamI.1, hlamI.2]

/-! ## The frame expansion near a cross wall -/

/-- `κ (A - B) + γ_q σ(x_p - x_q) + γ_p σ(x_q - x_p) + γ_s σ(x_r - x_s) + γ_r σ(x_s - x_r)`. -/
noncomputable def Expn (p q r s : Fin 4) (κ : ℝ) (γ : Fin 4 → ℝ) (x : Point 4) : ℝ :=
  κ * (max (x p) (x q) - max (x r) (x s)) + γ q * relu (x p - x q) + γ p * relu (x q - x p) +
    γ s * relu (x r - x s) + γ r * relu (x s - x r)

lemma expn_near_wall {p q r s c' d' a' b' : Fin 4} (hct : CrossTuple p q r s c' d' a' b')
    (κ : ℝ) (γ : Fin 4 → ℝ) (hγc : γ c' = 0) (hγd : γ d' = 0) (x : Point 4)
    (hxc : x c' ≤ x a') (hxd : x d' ≤ x b') :
    Expn p q r s κ γ x = κ * (x a' - x b') := by
  unfold Expn
  obtain ⟨⟨hc, ha⟩ | ⟨hc, ha⟩, ⟨hd, hb⟩ | ⟨hd, hb⟩⟩ := hct <;>
    rw [hc, ha] at hxc <;> rw [hd, hb] at hxd <;> rw [hc] at hγc <;> rw [hd] at hγd <;>
    rw [ha, hb]
  · rw [max_eq_right hxc, max_eq_right hxd, relu_of_nonpos (show x p - x q ≤ 0 by linarith),
      relu_of_nonpos (show x r - x s ≤ 0 by linarith), hγc, hγd]
    ring
  · rw [max_eq_right hxc, max_eq_left hxd, relu_of_nonpos (show x p - x q ≤ 0 by linarith),
      relu_of_nonpos (show x s - x r ≤ 0 by linarith), hγc, hγd]
    ring
  · rw [max_eq_left hxc, max_eq_right hxd, relu_of_nonpos (show x q - x p ≤ 0 by linarith),
      relu_of_nonpos (show x r - x s ≤ 0 by linarith), hγc, hγd]
    ring
  · rw [max_eq_left hxc, max_eq_left hxd, relu_of_nonpos (show x q - x p ≤ 0 by linarith),
      relu_of_nonpos (show x s - x r ≤ 0 by linarith), hγc, hγd]
    ring

lemma exists_small_shift {y : Point 4} {P : Point 4 → Prop} (h : ∀ᶠ x in 𝓝 y, P x)
    (a : Fin 4) : ∃ ε : ℝ, 0 < ε ∧ P (y + ε • unitVec a) := by
  have hc : Continuous fun ε : ℝ => y + ε • (unitVec a : Point 4) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto (fun ε : ℝ => y + ε • (unitVec a : Point 4)) (𝓝[>] 0) (𝓝 y) := by
    have := hc.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε, hpos⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  exact ⟨ε, hpos, hε⟩

/-- **Slope at a wall point.** A local form `K (x_a' - x_b')` of a function with frame
expansion `κ (A - B) + Σ γ φ` (`γ = 0` at the wall's vertices) forces `K = κ`. -/
lemma kappa_at_wall {p q r s c' d' a' b' : Fin 4} (hct : CrossTuple p q r s c' d' a' b')
    (hab : a' ≠ b') (hac : a' ≠ c') (had : a' ≠ d')
    {Φ : Point 4 → ℝ} {κ : ℝ} {γ : Fin 4 → ℝ} (hγc : γ c' = 0) (hγd : γ d' = 0)
    (hΦ : ∀ x, Φ x = Expn p q r s κ γ x)
    {y : Point 4} (hy : y a' = y b') (hyc : y c' < y a') (hyd : y d' < y a')
    {K : ℝ} (hK : ∀ᶠ x in 𝓝 y, Φ x = K * (x a' - x b')) : K = κ := by
  obtain ⟨ε, hε, hP⟩ := exists_small_shift hK a'
  have ea : (y + ε • unitVec a') a' = y a' + ε := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_self, mul_one]
  have eb : (y + ε • unitVec a') b' = y b' := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_ne hab.symm, mul_zero, add_zero]
  have ec : (y + ε • unitVec a') c' = y c' := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_ne hac.symm, mul_zero, add_zero]
  have ed : (y + ε • unitVec a') d' = y d' := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_ne had.symm, mul_zero, add_zero]
  rw [hΦ, expn_near_wall hct κ γ hγc hγd _ (by rw [ea, ec]; linarith)
    (by rw [ed, eb]; linarith), ea, eb, hy] at hP
  have e : (κ - K) * ε = 0 := by linear_combination hP
  rcases mul_eq_zero.1 e with h | h
  · linarith
  · exact absurd h hε.ne'

end MaxCaterpillar.Fiber.WipTwoGate73
