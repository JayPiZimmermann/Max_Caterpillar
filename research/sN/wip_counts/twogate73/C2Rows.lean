import research.sN.wip_counts.twogate73.C2Psi

/-! # twogate73 / C2Rows: the zero-sum row configurations outside `MainRows`

Frame `{p,q}, {r,s}` (rows `j0 ∝ e_p - e_q`, `k0 ∝ e_r - e_s`), at most four zero-sum first
rows. A zero-sum row not proportional to a frame row is *transversal*; there are at most two.
`rows_cases`: either `MainRows` holds, or

* `R0E3`: two non-proportional transversal rows, neither a cross root, all cross walls free,
  with two common free crossings at which the ratios of the rows have different absolute
  values (then the two crease identities kill both weights);
* `E1Rows`: the transversal rows are the cross roots `e_i - e_j`, `e_i' - e_j'` (four-cycle);
* `E2aRows`, `E2bRows`: one cross root `e_i - e_j`, and a row crossing only the root wall
  `x_i = x_j ≥ x_i', x_j'`, normalised to `e_i' + θ e_j - (1+θ) e_j'` (`θ > 0`) or
  `e_i' - θ e_i - (1-θ) e_j'` (`0 < θ < 1`);
* `E3Rows`: one cross root `e_i - e_j` and the row `(e_i - e_j) - ρ (e_i' - e_j')`, `ρ > 0`.

Labels: `CrossTuple p q r s i j i' j'`, i.e. `{i, i'} = {p, q}`, `{j, j'} = {r, s}`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)

variable {h₁ h₂ : ℕ}

/-- The zero-sum first rows that are not proportional to a frame row are among `ja, jb`. -/
def OnlyT (nt : ZNet 4 h₁ h₂) (p q r s : Fin 4) (ja jb : Fin h₁) : Prop :=
  ∀ i, nt.s i = 0 → ¬ FM p q r s (nt.A i) → i = ja ∨ i = jb

/-- Exactly two transversal zero-sum rows `ja ≠ jb`. -/
def ExcBase (nt : ZNet 4 h₁ h₂) (p q r s : Fin 4) (ja jb : Fin h₁) : Prop :=
  ja ≠ jb ∧ OnlyT nt p q r s ja jb ∧ nt.s ja = 0 ∧ nt.s jb = 0 ∧
    ¬ FM p q r s (nt.A ja) ∧ ¬ FM p q r s (nt.A jb)

/-- Case E1: the transversal rows are the cross roots `ja ∝ e_i - e_j`, `jb ∝ e_i' - e_j'`. -/
def E1Rows (nt : ZNet 4 h₁ h₂) (p q r s i j i' j' : Fin 4) (ja jb : Fin h₁) : Prop :=
  CrossTuple p q r s i j i' j' ∧ ExcBase nt p q r s ja jb ∧
    (∃ lam : ℝ, lam ≠ 0 ∧ ∀ x, lin (nt.A ja) x = lam * (x i - x j)) ∧
    (∃ mu : ℝ, mu ≠ 0 ∧ ∀ x, lin (nt.A jb) x = mu * (x i' - x j'))

/-- Case E2a: the cross root `ja ∝ e_i - e_j` and `jb ∝ e_i' + θ e_j - (1+θ) e_j'`, `θ > 0`. -/
def E2aRows (nt : ZNet 4 h₁ h₂) (p q r s i j i' j' : Fin 4) (ja jb : Fin h₁) (θ : ℝ) : Prop :=
  CrossTuple p q r s i j i' j' ∧ ExcBase nt p q r s ja jb ∧ 0 < θ ∧
    (∃ lam : ℝ, lam ≠ 0 ∧ ∀ x, lin (nt.A ja) x = lam * (x i - x j)) ∧
    (∃ t : ℝ, t ≠ 0 ∧ ∀ x, lin (nt.A jb) x = t * (x i' + θ * x j - (1 + θ) * x j'))

/-- Case E2b: the cross root `ja ∝ e_i - e_j` and `jb ∝ e_i' - θ e_i - (1-θ) e_j'`,
`0 < θ < 1`. -/
def E2bRows (nt : ZNet 4 h₁ h₂) (p q r s i j i' j' : Fin 4) (ja jb : Fin h₁) (θ : ℝ) : Prop :=
  CrossTuple p q r s i j i' j' ∧ ExcBase nt p q r s ja jb ∧ 0 < θ ∧ θ < 1 ∧
    (∃ lam : ℝ, lam ≠ 0 ∧ ∀ x, lin (nt.A ja) x = lam * (x i - x j)) ∧
    (∃ t : ℝ, t ≠ 0 ∧ ∀ x, lin (nt.A jb) x = t * (x i' - θ * x i - (1 - θ) * x j'))

/-- Case E3: the cross root `ja ∝ e_i - e_j` and `jb ∝ (e_i - e_j) - ρ (e_i' - e_j')`,
`ρ > 0`. -/
def E3Rows (nt : ZNet 4 h₁ h₂) (p q r s i j i' j' : Fin 4) (ja jb : Fin h₁) (ρ : ℝ) : Prop :=
  CrossTuple p q r s i j i' j' ∧ ExcBase nt p q r s ja jb ∧ 0 < ρ ∧
    (∃ lam : ℝ, lam ≠ 0 ∧ ∀ x, lin (nt.A ja) x = lam * (x i - x j)) ∧
    (∃ t : ℝ, t ≠ 0 ∧ ∀ x, lin (nt.A jb) x = t * (x i - x j - ρ * (x i' - x j')))

/-- Two transversal rows with two common free crossings of different absolute ratios. -/
def R0E3 (nt : ZNet 4 h₁ h₂) (p q r s : Fin 4) : Prop :=
  ∃ ja jb : Fin h₁, ExcBase nt p q r s ja jb ∧ ∃ c1 d1 a1 b1 c2 d2 a2 b2 : Fin 4,
    CrossTuple p q r s c1 d1 a1 b1 ∧ FreePair nt a1 b1 c1 d1 ∧
    CrossTuple p q r s c2 d2 a2 b2 ∧ FreePair nt a2 b2 c2 d2 ∧
    nt.A ja c1 * nt.A ja d1 < 0 ∧ nt.A ja c2 * nt.A ja d2 < 0 ∧
    nt.A ja c1 * nt.A jb d1 = nt.A ja d1 * nt.A jb c1 ∧
    nt.A ja c2 * nt.A jb d2 = nt.A ja d2 * nt.A jb c2 ∧
    |nt.A ja c1| * |nt.A jb c2| ≠ |nt.A ja c2| * |nt.A jb c1|

/-! ## Elementary facts -/

/-- A zero-sum row all of whose cross products are nonnegative is frame-proportional. -/
lemma fm_of_crosses_nonneg {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s) (a : Point 4)
    (hsum : a p + a q + a r + a s = 0) (h1 : 0 ≤ a p * a r) (h2 : 0 ≤ a p * a s)
    (h3 : 0 ≤ a q * a r) (h4 : 0 ≤ a q * a s) : FM p q r s a := by
  have hexp : (a p + a q) * (a r + a s) = a p * a r + a p * a s + a q * a r + a q * a s := by ring
  have hpq' : a p + a q = -(a r + a s) := by linarith
  have hneg : 0 ≤ -((a r + a s) * (a r + a s)) := by
    have hx : -((a r + a s) * (a r + a s)) = (a p + a q) * (a r + a s) := by
      rw [hpq']
      ring
    rw [hx, hexp]
    linarith
  have hsq : (a r + a s) * (a r + a s) = 0 := le_antisymm (by linarith) (mul_self_nonneg _)
  have e1 : a r + a s = 0 := mul_self_eq_zero.mp hsq
  have e2 : a q = -a p := by linarith
  have e3 : a p * a r = 0 := by
    have : a q * a r = -(a p * a r) := by rw [e2]; ring
    exact le_antisymm (by linarith) h1
  have e4 : a p * a s = 0 := by
    have : a q * a s = -(a p * a s) := by rw [e2]; ring
    exact le_antisymm (by linarith) h2
  by_cases hp0 : a p = 0
  · have hq0 : a q = 0 := by rw [e2, hp0]; ring
    have hs' : a s = -a r := by linarith
    refine ⟨a r, Or.inr fun i => ?_⟩
    rcases hcov i with h | h | h | h <;> rw [h]
    · simp [hpr, hps, hp0]
    · simp [hqr, hqs, hq0]
    · simp [hrs]
    · simp [hrs.symm, hs']
  · have hr0 : a r = 0 := (mul_eq_zero.mp e3).resolve_left hp0
    have hs0 : a s = 0 := (mul_eq_zero.mp e4).resolve_left hp0
    refine ⟨a p, Or.inl fun i => ?_⟩
    rcases hcov i with h | h | h | h <;> rw [h]
    · simp [hpq]
    · simp [hpq.symm, e2]
    · simp [hpr.symm, hqr.symm, hr0]
    · simp [hps.symm, hqs.symm, hs0]

/-- A transversal row crosses some cross wall. -/
lemma cross_exists {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s) (a : Point 4) (hsum : ∑ i, a i = 0)
    (hnF : ¬ FM p q r s a) :
    ∃ c d a' b' : Fin 4, CrossTuple p q r s c d a' b' ∧ a c * a d < 0 := by
  by_contra hno
  push_neg at hno
  apply hnF
  refine fm_of_crosses_nonneg hpq hpr hps hqr hqs hrs hcov a ?_
    (hno p r q s ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩)
    (hno p s q r ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩)
    (hno q r p s ⟨Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩)
    (hno q s p r ⟨Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩)
  rw [← sum_four hpq hpr hps hqr hqs hrs hcov a]
  exact hsum

lemma pv_vals {a : Point 4} {lam : ℝ} {u w : Fin 4} (huw : u ≠ w)
    (h : ∀ i, a i = lam * (if i = u then 1 else 0) - lam * (if i = w then 1 else 0)) :
    a u = lam ∧ a w = -lam := by
  constructor
  · rw [h, if_pos rfl, if_neg huw]
    ring
  · rw [h, if_neg huw.symm, if_pos rfl]
    ring

/-- A frame-proportional row vanishing at the two low vertices of a cross wall vanishes. -/
lemma fm_free {p q r s c' d' a' b' : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (hct : CrossTuple p q r s c' d' a' b')
    {a : Point 4} (ha : FM p q r s a) (hc : a c' = 0) (hd : a d' = 0) : a a' = a b' := by
  obtain ⟨hc', hd'⟩ := hct
  obtain ⟨lam, h | h⟩ := ha
  · obtain ⟨hp, hq⟩ := pv_vals hpq h
    have hb : a b' = 0 := by
      rcases hd' with ⟨-, hb⟩ | ⟨-, hb⟩ <;> rw [hb]
      · exact pv_other h hps.symm hqs.symm
      · exact pv_other h hpr.symm hqr.symm
    have hl : lam = 0 := by
      rcases hc' with ⟨hc1, -⟩ | ⟨hc1, -⟩ <;> rw [hc1] at hc <;> linarith
    have ha' : a a' = 0 := by
      rcases hc' with ⟨-, ha1⟩ | ⟨-, ha1⟩ <;> rw [ha1] <;> linarith
    rw [ha', hb]
  · obtain ⟨hr, hs⟩ := pv_vals hrs h
    have ha' : a a' = 0 := by
      rcases hc' with ⟨-, ha1⟩ | ⟨-, ha1⟩ <;> rw [ha1]
      · exact pv_other h hqr hqs
      · exact pv_other h hpr hps
    have hl : lam = 0 := by
      rcases hd' with ⟨hd1, -⟩ | ⟨hd1, -⟩ <;> rw [hd1] at hd <;> linarith
    have hb : a b' = 0 := by
      rcases hd' with ⟨-, hb1⟩ | ⟨-, hb1⟩ <;> rw [hb1] <;> linarith
    rw [ha', hb]

/-- A cross wall is free if neither transversal row is supported on its top pair. -/
lemma free_of_onlyT (nt : ZNet 4 h₁ h₂) {p q r s c' d' a' b' : Fin 4} (hpq : p ≠ q)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hct : CrossTuple p q r s c' d' a' b') {ja jb : Fin h₁} (hT : OnlyT nt p q r s ja jb)
    (ha : nt.A ja c' = 0 → nt.A ja d' = 0 → nt.A ja a' = nt.A ja b')
    (hb : nt.A jb c' = 0 → nt.A jb d' = 0 → nt.A jb a' = nt.A jb b') :
    FreePair nt a' b' c' d' := by
  intro j hs hc hd
  by_cases hF : FM p q r s (nt.A j)
  · exact fm_free hpq hpr hps hqr hqs hrs hct hF hc hd
  · rcases hT j hs hF with rfl | rfl
    · exact ha hc hd
    · exact hb hc hd

/-- The blocker of a non-free cross wall is a transversal cross root. -/
lemma blocker (nt : ZNet 4 h₁ h₂) {p q r s c' d' a' b' : Fin 4} (hpq : p ≠ q)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s)
    (hct : CrossTuple p q r s c' d' a' b') (hnf : ¬ FreePair nt a' b' c' d') :
    ∃ ρ : Fin h₁, nt.s ρ = 0 ∧ ¬ FM p q r s (nt.A ρ) ∧ nt.A ρ c' = 0 ∧ nt.A ρ d' = 0 ∧
      nt.A ρ a' ≠ 0 ∧ nt.A ρ b' = -nt.A ρ a' := by
  unfold FreePair at hnf
  push_neg at hnf
  obtain ⟨j, hs, hc, hd, hne⟩ := hnf
  obtain ⟨hab, hac, had, hbc, hbd, hcd, hcv⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
  have hsum : nt.A j a' + nt.A j b' + nt.A j c' + nt.A j d' = 0 := by
    rw [← sum_four hab hac had hbc hbd hcd hcv (nt.A j)]
    exact hs
  have hb : nt.A j b' = -nt.A j a' := by linarith
  have ha0 : nt.A j a' ≠ 0 := by
    intro h0
    apply hne
    rw [hb, h0, neg_zero]
  refine ⟨j, hs, ?_, hc, hd, ha0, hb⟩
  obtain ⟨hc', hd'⟩ := hct
  rintro ⟨lam, h | h⟩
  · apply ha0
    have : nt.A j b' = 0 := by
      rcases hd' with ⟨-, hb1⟩ | ⟨-, hb1⟩ <;> rw [hb1]
      · exact pv_other h hps.symm hqs.symm
      · exact pv_other h hpr.symm hqr.symm
    linarith
  · apply ha0
    rcases hc' with ⟨-, ha1⟩ | ⟨-, ha1⟩ <;> rw [ha1]
    · exact pv_other h hqr hqs
    · exact pv_other h hpr hps

lemma ct_swap1 {p q r s c d a' b' : Fin 4} (h : CrossTuple p q r s c d a' b') :
    CrossTuple p q r s a' d c b' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inr ⟨e2, e1⟩
  · exact Or.inl ⟨e2, e1⟩

lemma ct_swap2 {p q r s c d a' b' : Fin 4} (h : CrossTuple p q r s c d a' b') :
    CrossTuple p q r s c b' a' d := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inr ⟨e2, e1⟩
  · exact Or.inl ⟨e2, e1⟩

lemma ct_swap12 {p q r s c d a' b' : Fin 4} (h : CrossTuple p q r s c d a' b') :
    CrossTuple p q r s a' b' c d := ct_swap2 (ct_swap1 h)

lemma lin_four {a' b' c' d' : Fin 4} (hab : a' ≠ b') (hac : a' ≠ c') (had : a' ≠ d')
    (hbc : b' ≠ c') (hbd : b' ≠ d') (hcd : c' ≠ d')
    (hcov : ∀ i : Fin 4, i = a' ∨ i = b' ∨ i = c' ∨ i = d') (a x : Point 4) :
    lin a x = a a' * x a' + a b' * x b' + a c' * x c' + a d' * x d' := by
  unfold lin
  exact sum_four hab hac had hbc hbd hcd hcov (fun i => a i * x i)

lemma smul_of_four {a' b' c' d' : Fin 4}
    (hcov : ∀ i : Fin 4, i = a' ∨ i = b' ∨ i = c' ∨ i = d') {α β : Point 4} {μ : ℝ}
    (h1 : β a' = μ * α a') (h2 : β b' = μ * α b') (h3 : β c' = μ * α c')
    (h4 : β d' = μ * α d') : β = μ • α := by
  funext i
  rcases hcov i with rfl | rfl | rfl | rfl <;> simp [h1, h2, h3, h4]

lemma zero_fm {p q r s : Fin 4} {a : Point 4} (h : ∀ i, a i = 0) : FM p q r s a :=
  ⟨0, Or.inl fun i => by rw [h i]; ring⟩

/-- At most two transversal rows (at most four zero-sum rows, two of them frame rows). -/
lemma three_T (nt : ZNet 4 h₁ h₂) {p q r s : Fin 4} {j0 k0 : Fin h₁} (hjk : j0 ≠ k0)
    (hs0 : nt.s j0 = 0) (hs1 : nt.s k0 = 0) (hF0 : FM p q r s (nt.A j0))
    (hF1 : FM p q r s (nt.A k0))
    (hz : (Finset.univ.filter fun j => nt.s j = 0).card ≤ 4)
    (x y w : Fin h₁) (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) (hsx : nt.s x = 0)
    (hsy : nt.s y = 0) (hsw : nt.s w = 0) (hFx : ¬ FM p q r s (nt.A x))
    (hFy : ¬ FM p q r s (nt.A y)) (hFw : ¬ FM p q r s (nt.A w)) : False := by
  have n0x : j0 ≠ x := fun e => hFx (e ▸ hF0)
  have n0y : j0 ≠ y := fun e => hFy (e ▸ hF0)
  have n0w : j0 ≠ w := fun e => hFw (e ▸ hF0)
  have n1x : k0 ≠ x := fun e => hFx (e ▸ hF1)
  have n1y : k0 ≠ y := fun e => hFy (e ▸ hF1)
  have n1w : k0 ≠ w := fun e => hFw (e ▸ hF1)
  have hsub : ({j0, k0, x, y, w} : Finset (Fin h₁)) ⊆
      Finset.univ.filter fun j => nt.s j = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({j0, k0, x, y, w} : Finset (Fin h₁)).card = 5 := by
    rw [Finset.card_insert_of_not_mem, Finset.card_insert_of_not_mem,
      Finset.card_insert_of_not_mem, Finset.card_doubleton hyw]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxy, hxw⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨n1x, n1y, n1w⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hjk, n0x, n0y, n0w⟩
  have := Finset.card_le_of_subset hsub
  rw [hcard] at this
  exact absurd (le_trans this hz) (by norm_num)

/-! ## Rows without a free crossing (cases E1, E2) -/

theorem case_i (nt : ZNet 4 h₁ h₂) {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s)
    (h3 : ∀ x y w : Fin h₁, x ≠ y → x ≠ w → y ≠ w → nt.s x = 0 → nt.s y = 0 → nt.s w = 0 →
      ¬ FM p q r s (nt.A x) → ¬ FM p q r s (nt.A y) → ¬ FM p q r s (nt.A w) → False)
    {jx : Fin h₁} (hsx : nt.s jx = 0) (hnFx : ¬ FM p q r s (nt.A jx))
    (hno : ¬ HasFreeCross nt p q r s (nt.A jx)) :
    (∃ (i j i' j' : Fin 4) (ja jb : Fin h₁), E1Rows nt p q r s i j i' j' ja jb) ∨
    (∃ (i j i' j' : Fin 4) (ja jb : Fin h₁) (θ : ℝ), E2aRows nt p q r s i j i' j' ja jb θ) ∨
    (∃ (i j i' j' : Fin 4) (ja jb : Fin h₁) (θ : ℝ), E2bRows nt p q r s i j i' j' ja jb θ) := by
  obtain ⟨c1, d1, a1, b1, hct1, hx1⟩ :=
    cross_exists hpq hpr hps hqr hqs hrs hcov (nt.A jx) hsx hnFx
  obtain ⟨hab, hac, had, hbc, hbd, hcd, hcov1⟩ :=
    crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct1
  have hnf1 : ¬ FreePair nt a1 b1 c1 d1 := fun hf => hno ⟨c1, d1, a1, b1, hct1, hf, hx1⟩
  obtain ⟨jr, hsr, hnFr, hrc, hrd, hra, hrb⟩ :=
    blocker nt hpq hpr hps hqr hqs hrs hcov hct1 hnf1
  have hc0 : nt.A jx c1 ≠ 0 := cross_ne_zero hx1
  have hd0 : nt.A jx d1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hx1
    exact lt_irrefl _ hx1
  have hjr : jr ≠ jx := by
    intro e
    rw [e] at hrc
    exact hc0 hrc
  have hT : OnlyT nt p q r s jx jr := by
    intro i hsi hFi
    by_contra hne
    push_neg at hne
    exact h3 jx jr i hjr.symm (Ne.symm hne.1) (Ne.symm hne.2) hsx hsr hsi hnFx hnFr hFi
  have hT' : OnlyT nt p q r s jr jx := fun i hsi hFi => (hT i hsi hFi).symm
  have hlinr : ∀ x, lin (nt.A jr) x = nt.A jr a1 * (x a1 - x b1) := by
    intro x
    rw [lin_four hab hac had hbc hbd hcd hcov1, hrc, hrd, hrb]
    ring
  have hsum1 : nt.A jx a1 + nt.A jx b1 + nt.A jx c1 + nt.A jx d1 = 0 := by
    rw [← sum_four hab hac had hbc hbd hcd hcov1 (nt.A jx)]
    exact hsx
  by_cases hsup : nt.A jx a1 = 0 ∧ nt.A jx b1 = 0
  · left
    refine ⟨c1, d1, a1, b1, jx, jr, hct1, ⟨hjr.symm, hT, hsx, hsr, hnFx, hnFr⟩,
      ⟨nt.A jx c1, hc0, fun x => ?_⟩, ⟨nt.A jr a1, hra, hlinr⟩⟩
    rw [lin_four hab hac had hbc hbd hcd hcov1, hsup.1, hsup.2]
    have : nt.A jx d1 = -nt.A jx c1 := by linarith [hsup.1, hsup.2]
    rw [this]
    ring
  right
  have hct' : CrossTuple p q r s a1 b1 c1 d1 := ct_swap12 hct1
  -- the row `jx` crosses no other cross wall
  have hW2 : 0 ≤ nt.A jx a1 * nt.A jx b1 := by
    by_contra hneg
    push_neg at hneg
    apply hno
    refine ⟨a1, b1, c1, d1, hct', ?_, hneg⟩
    exact free_of_onlyT nt hpq hpr hps hqr hqs hrs hct' hT
      (fun h _ => absurd h (cross_ne_zero hneg)) (fun h _ => absurd h hra)
  have hW3 : 0 ≤ nt.A jx c1 * nt.A jx b1 := by
    by_contra hneg
    push_neg at hneg
    apply hno
    refine ⟨c1, b1, a1, d1, ct_swap2 hct1, ?_, hneg⟩
    exact free_of_onlyT nt hpq hpr hps hqr hqs hrs (ct_swap2 hct1) hT
      (fun h _ => absurd h hc0) (fun _ h => absurd h (by rw [hrb]; exact neg_ne_zero.2 hra))
  have hW4 : 0 ≤ nt.A jx a1 * nt.A jx d1 := by
    by_contra hneg
    push_neg at hneg
    apply hno
    refine ⟨a1, d1, c1, b1, ct_swap1 hct1, ?_, hneg⟩
    exact free_of_onlyT nt hpq hpr hps hqr hqs hrs (ct_swap1 hct1) hT
      (fun _ h => absurd h hd0) (fun h _ => absurd h hra)
  have hab0 : nt.A jx a1 * nt.A jx b1 = 0 := by
    refine le_antisymm ?_ hW2
    have e : (nt.A jx c1 * nt.A jx b1) * (nt.A jx a1 * nt.A jx d1) =
        (nt.A jx a1 * nt.A jx b1) * (nt.A jx c1 * nt.A jx d1) := by ring
    have h0 := mul_nonneg hW3 hW4
    by_contra hpos
    push_neg at hpos
    have : (nt.A jx a1 * nt.A jx b1) * (nt.A jx c1 * nt.A jx d1) < 0 := mul_neg_of_pos_of_neg hpos hx1
    linarith
  rcases mul_eq_zero.1 hab0 with ha0 | hb0
  · -- E2a
    left
    have hb0 : nt.A jx b1 ≠ 0 := fun h => hsup ⟨ha0, h⟩
    have hcb : 0 < nt.A jx c1 * nt.A jx b1 := lt_of_le_of_ne hW3 (mul_ne_zero hc0 hb0).symm
    have hθ : 0 < nt.A jx b1 / nt.A jx c1 := by
      have e : nt.A jx b1 / nt.A jx c1 = (nt.A jx c1 * nt.A jx b1) / (nt.A jx c1 * nt.A jx c1) := by
        field_simp
        ring
      rw [e]
      exact div_pos hcb (mul_self_pos.2 hc0)
    refine ⟨a1, b1, c1, d1, jr, jx, nt.A jx b1 / nt.A jx c1, hct',
      ⟨hjr, hT', hsr, hsx, hnFr, hnFx⟩, hθ, ⟨nt.A jr a1, hra, hlinr⟩,
      ⟨nt.A jx c1, hc0, fun x => ?_⟩⟩
    rw [lin_four hab hac had hbc hbd hcd hcov1, ha0]
    have hd : nt.A jx d1 = -(nt.A jx b1 + nt.A jx c1) := by linarith
    rw [hd]
    field_simp
    ring
  · -- E2b
    right
    have ha0 : nt.A jx a1 ≠ 0 := fun h => hsup ⟨h, hb0⟩
    have hd : nt.A jx d1 = -(nt.A jx a1 + nt.A jx c1) := by linarith
    have hac' : nt.A jx a1 * nt.A jx c1 < 0 := by
      have h1 : (nt.A jx a1 * nt.A jx d1) * (nt.A jx c1 * nt.A jx d1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hW4 hx1.le
      have e : (nt.A jx a1 * nt.A jx d1) * (nt.A jx c1 * nt.A jx d1) =
          (nt.A jx a1 * nt.A jx c1) * (nt.A jx d1 * nt.A jx d1) := by ring
      have hdd : 0 < nt.A jx d1 * nt.A jx d1 := mul_self_pos.2 hd0
      have h2 : nt.A jx a1 * nt.A jx c1 ≤ 0 := by
        by_contra hpos
        push_neg at hpos
        have := mul_pos hpos hdd
        linarith
      exact lt_of_le_of_ne h2 (mul_ne_zero ha0 hc0)
    have hcc : 0 < nt.A jx c1 * nt.A jx c1 := mul_self_pos.2 hc0
    have eθ : -nt.A jx a1 / nt.A jx c1 = -(nt.A jx a1 * nt.A jx c1) / (nt.A jx c1 * nt.A jx c1) := by
      field_simp
      ring
    have hθ0 : 0 < -nt.A jx a1 / nt.A jx c1 := by
      rw [eθ]
      exact div_pos (by linarith) hcc
    have hθ1 : -nt.A jx a1 / nt.A jx c1 < 1 := by
      rw [eθ, div_lt_one hcc]
      have : nt.A jx c1 * nt.A jx d1 = -(nt.A jx a1 * nt.A jx c1) - nt.A jx c1 * nt.A jx c1 := by
        rw [hd]
        ring
      linarith
    refine ⟨a1, b1, c1, d1, jr, jx, -nt.A jx a1 / nt.A jx c1, hct',
      ⟨hjr, hT', hsr, hsx, hnFr, hnFx⟩, hθ0, hθ1, ⟨nt.A jr a1, hra, hlinr⟩,
      ⟨nt.A jx c1, hc0, fun x => ?_⟩⟩
    rw [lin_four hab hac had hbc hbd hcd hcov1, hb0, hd]
    field_simp
    ring

end MaxCaterpillar.Fiber.WipTwoGate73
