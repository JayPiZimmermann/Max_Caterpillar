import research.sN.wip_counts.pp73.Classify
import research.sN.wip_counts.normal73z2.Assembly
import research.sN.wip_counts.coord.P7

/-! # pp73 / Exit: the two planar types lie in the component of `ref73`

`FData` : the final normal form (comparison neuron reads exactly `j0 = ca(e₀-e₁)`,
`a = α(e₁ - e₃)`, `b = -κ a`, `k0 = cb(e₂ - e₃)`; the base neurons read only the planar rows).

* `exitA` : type A is a `P7Form` network up to symmetries (`WipNormal73z2.assemble`), hence in
  the component of `ref73` (`WipCoord.p7_component`).
* `exitB` : type B is the planar four-row base of `z5` (`WipZ5.caseB_core`, in one of the two
  orientations of `x₂, x₃`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPP73

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (preact eval_eq_preact sum3)

structure FData (N : ZNet 4 7 3) (j0 a b k0 : Fin 7) (n m c : Fin 3) (ca cb μ κ : ℝ) : Prop where
  hnm : n ≠ m
  hnc : n ≠ c
  hmc : m ≠ c
  h0a : j0 ≠ a
  h0b : j0 ≠ b
  hab : a ≠ b
  hk0 : k0 ≠ j0
  hka : k0 ≠ a
  hkb : k0 ≠ b
  hca : 0 < ca
  hcb : 0 < cb
  hμ : 0 < μ
  hκ : 0 < κ
  hA0 : N.A j0 = ![ca, -ca, 0, 0]
  hAk : N.A k0 = ![0, 0, cb, -cb]
  hAa : N.A a = ![0, N.A a 1, 0, -N.A a 1]
  hα : N.A a 1 ≠ 0
  hAb : N.A b = (-κ) • N.A a
  hplan : ∀ j, ¬(j = j0 ∨ j = a ∨ j = b) → N.A j 0 = 0 ∧ N.A j 1 = 0
  hunused : ∀ j, (j = j0 ∨ j = a ∨ j = b) → N.W n j = 0 ∧ N.W m j = 0
  hWc0 : N.W c j0 = μ / ca
  hWca : N.W c a = μ / N.A a 1
  hWcb : N.W c b = -(μ / (N.A a 1 * κ))
  hWck : N.W c k0 = -(μ / cb)
  hWcP : ∀ j, IsP j0 a b k0 j → N.W c j = 0
  hdn : 0 < N.d n
  hdm : N.d m < 0
  hd : N.d c * μ = 1
  hnp : ∀ j j' : Fin 7, j ≠ j' → ∀ t : ℝ, 0 ≤ t → N.A j' ≠ t • N.A j
  hbase : ∀ x, N.d n * relu (preact N n x) + N.d m * relu (preact N m x) = max (x 2) (x 3)

lemma smul_flip' (l : ℝ) (r s : Fin 4) :
    l • (unitVec r - unitVec s : Point 4) = (-l) • (unitVec s - unitVec r) := by
  rw [neg_smul, ← smul_neg, neg_sub]

section Exit

variable {N : ZNet 4 7 3} {j0 a b k0 : Fin 7} {n m c : Fin 3} {ca cb μ κ : ℝ}
  (F : FData N j0 a b k0 n m c ca cb μ κ)

lemma FData.pdata : PData N j0 a b k0 n m cb :=
  ⟨F.h0a, F.h0b, F.hab, F.hk0, F.hka, F.hkb, F.hcb, F.hAk, F.hplan, F.hunused, F.hnp, F.hbase⟩

lemma FData.hdc : 0 < N.d c := by
  have h := F.hd
  have hμ := F.hμ
  by_contra hc
  push_neg at hc
  nlinarith

lemma IsP.ne0 {j : Fin 7} (h : IsP j0 a b k0 j) : j ≠ j0 := fun e => h.1 (Or.inl e)
lemma IsP.nea {j : Fin 7} (h : IsP j0 a b k0 j) : j ≠ a := fun e => h.1 (Or.inr (Or.inl e))
lemma IsP.neb {j : Fin 7} (h : IsP j0 a b k0 j) : j ≠ b := fun e => h.1 (Or.inr (Or.inr e))
lemma IsP.nek {j : Fin 7} (h : IsP j0 a b k0 j) : j ≠ k0 := h.2

/-- **Type A.** -/
theorem FData.exitA (hex : ∀ x, N.eval x = Maximum 4 x) {e f r : Fin 7} (he : IsP j0 a b k0 e)
    (hf : IsP j0 a b k0 f) (hr : IsP j0 a b k0 r) (hre : r ≠ e) (hrf : r ≠ f)
    (he2 : N.A e 2 = 0) (he3 : 0 < N.A e 3) (hf2 : N.A f 2 = 0) (hf3 : N.A f 3 < 0) :
    (ConnectedComponents.mk (quotientMk (WipZ5.zfib N hex)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk WipPlanar73.ref73) := by
  have hef : e ≠ f := by
    intro h
    rw [h] at he3
    linarith
  have hinj : Function.Injective ![j0, k0, a, b, e, f, r] :=
    WipNormal73z2.inj7 j0 k0 a b e f r F.hk0.symm F.h0a F.h0b he.ne0.symm hf.ne0.symm
      hr.ne0.symm F.hka F.hkb he.nek.symm hf.nek.symm hr.nek.symm F.hab he.nea.symm hf.nea.symm
      hr.nea.symm he.neb.symm hf.neb.symm hr.neb.symm hef hre.symm hrf.symm
  have hple := F.hplan e he.1
  have hplf := F.hplan f hf.1
  have hα := F.hα
  have hκ := F.hκ.ne'
  have hca := F.hca.ne'
  have hcb := F.hcb.ne'
  have hc2 : 0 < -N.A f 3 / N.A e 3 := div_pos (neg_pos.2 hf3) he3
  have ha3 : N.A a 3 = -N.A a 1 := by rw [F.hAa]; rfl
  have ha0 : N.A a 0 = 0 := by rw [F.hAa]; rfl
  have ha2 : N.A a 2 = 0 := by rw [F.hAa]; rfl
  obtain ⟨net', hP7, heq⟩ := WipNormal73z2.assemble (WipZ5.zfib N hex) ⟨rfl, rfl, rfl⟩
    F.hnm F.hnc F.hmc F.hdn F.hdm F.hdc (p := 0) (q := 1) (r := 2) (s := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hinj F.hca F.hcb
    F.hκ hc2 F.hμ
    (fun i => by
      show N.A j0 i = _
      rw [F.hA0]
      fin_cases i <;> simp (config := {decide := true}))
    (fun i => by
      show N.A k0 i = _
      rw [F.hAk]
      fin_cases i <;> simp (config := {decide := true}))
    ⟨ha0, ha2⟩ ⟨hple.1, he2⟩
    (fun i => by
      show N.A b i = -κ * N.A a i
      rw [F.hAb]
      rfl)
    (fun i => by
      show N.A f i = -(-N.A f 3 / N.A e 3) * N.A e i
      fin_cases i
      · show N.A f 0 = -(-N.A f 3 / N.A e 3) * N.A e 0
        rw [hplf.1, hple.1, mul_zero]
      · show N.A f 1 = -(-N.A f 3 / N.A e 3) * N.A e 1
        rw [hplf.2, hple.2, mul_zero]
      · show N.A f 2 = -(-N.A f 3 / N.A e 3) * N.A e 2
        rw [hf2, he2, mul_zero]
      · show N.A f 3 = -(-N.A f 3 / N.A e 3) * N.A e 3
        field_simp)
    (by
      show N.A a 1 * N.A e 3 - N.A a 3 * N.A e 1 ≠ 0
      rw [hple.2, mul_zero, sub_zero]
      exact mul_ne_zero hα he3.ne')
    (by show N.W c j0 * ca = μ; rw [F.hWc0]; field_simp)
    (by show N.W c k0 * cb = -μ; rw [F.hWck]; field_simp)
    (by show N.W c a + κ * N.W c b = 0; rw [F.hWca, F.hWcb]; field_simp; ring)
    (by show N.W c e + _ * N.W c f = 0; rw [F.hWcP e he, F.hWcP f hf]; ring)
    (by show N.W c r = 0; exact F.hWcP r hr)
    (by
      show N.W c a * N.A a 1 + N.W c e * N.A e 1 = μ
      rw [F.hWcP e he, F.hWca]
      field_simp)
    (by
      show N.W c a * N.A a 3 + N.W c e * N.A e 3 = -μ
      rw [F.hWcP e he, F.hWca, ha3]
      field_simp)
    F.hd
  rw [heq]
  exact WipCoord.p7_component net' hP7

/-- The comparison pair as multiples of `e₁ - e₃`. -/
lemma FData.hZa : N.A a = N.A a 1 • (unitVec 1 - unitVec 3 : Point 4) := by
  rw [F.hAa]
  funext i
  fin_cases i <;> simp [unitVec, Fin.ext_iff]

/-- **Type B with a chosen orientation of the pair.** -/
theorem FData.exitB' (hex : ∀ x, N.eval x = Maximum 4 x) {g ja jb : Fin 7}
    (hg : IsP j0 a b k0 g) (hja : IsP j0 a b k0 ja) (hjb : IsP j0 a b k0 jb) (hgja : g ≠ ja)
    (hgjb : g ≠ jb) (hjab : ja ≠ jb)
    (hcov : ∀ p, IsP j0 a b k0 p → p = g ∨ p = ja ∨ p = jb) (hg2 : N.A g 2 = -N.A g 3)
    (hg3 : 0 < N.A g 3) {κ' : ℝ} (hκ' : 0 < κ') (hba : N.A jb = (-κ') • N.A ja)
    (hs : 0 < N.A ja 2 + N.A ja 3) :
    (ConnectedComponents.mk (quotientMk (WipZ5.zfib N hex)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk WipPlanar73.ref73) := by
  classical
  have hplg := F.hplan g hg.1
  have hpla := F.hplan ja hja.1
  have hα := F.hα
  -- the rotation data on the comparison pair
  set κf : Fin 7 → ℝ := fun j => if j = a then N.A a 1 else -(κ * N.A a 1) with hκf
  have hZ : ∀ j ∈ ({a, b} : Finset (Fin 7)), N.A j = κf j • (unitVec 1 - unitVec 3 : Point 4) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simp only [hκf, if_pos rfl]
      exact F.hZa
    · simp only [hκf, if_neg F.hab.symm]
      conv_lhs => rw [F.hAb, F.hZa]
      rw [smul_smul]
      congr 1
      ring
  have hZb : ∀ k, k ≠ c → ∀ j ∈ ({a, b} : Finset (Fin 7)), N.W k j = 0 := by
    intro k hk j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    have hj' : j = j0 ∨ j = a ∨ j = b := by
      rcases hj with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    rcases WipNormal73z2.C73.fin3_cases n m c k F.hnm F.hnc F.hmc with e | e | e
    · rw [e]; exact (F.hunused j hj').1
    · rw [e]; exact (F.hunused j hj').2
    · exact absurd e hk
  have hκ := F.hκ
  have hK : ∑ j in ({a, b} : Finset (Fin 7)), N.W c j * relu (κf j) = μ := by
    rw [Finset.sum_pair F.hab]
    simp only [hκf, if_pos rfl, if_neg F.hab.symm]
    rw [F.hWca, F.hWcb]
    rcases lt_or_gt_of_ne hα with h | h
    · rw [relu_of_nonpos h.le, relu_of_nonneg (by nlinarith), mul_zero, zero_add, neg_mul_neg,
        mul_comm κ (N.A a 1), div_mul_cancel _ (mul_ne_zero hα hκ.ne')]
    · rw [relu_of_nonneg h.le, relu_of_nonpos (by nlinarith), mul_zero, add_zero,
        div_mul_cancel _ hα]
  have hK' : ∑ j in ({a, b} : Finset (Fin 7)), N.W c j * relu (-κf j) = -μ := by
    rw [Finset.sum_pair F.hab]
    simp only [hκf, if_pos rfl, if_neg F.hab.symm, neg_neg]
    rw [F.hWca, F.hWcb]
    rcases lt_or_gt_of_ne hα with h | h
    · rw [relu_of_nonneg (by linarith), relu_of_nonpos (by nlinarith), mul_zero, add_zero,
        mul_neg, div_mul_cancel _ hα]
    · rw [relu_of_nonpos (by linarith), relu_of_nonneg (by nlinarith), mul_zero, zero_add,
        neg_mul, mul_comm κ (N.A a 1), div_mul_cancel _ (mul_ne_zero hα hκ.ne')]
  have hgZ : g ∉ ({a, b} : Finset (Fin 7)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hg.nea, hg.neb⟩
  have hkZ : k0 ∉ ({a, b} : Finset (Fin 7)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨F.hka, F.hkb⟩
  have haZ : ja ∉ ({a, b} : Finset (Fin 7)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hja.nea, hja.neb⟩
  have hbZ : jb ∉ ({a, b} : Finset (Fin 7)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hjb.nea, hjb.neb⟩
  have hAk' : N.A k0 = cb • (unitVec 2 - unitVec 3 : Point 4) := by
    rw [F.hAk]
    funext i
    fin_cases i <;> simp [unitVec, Fin.ext_iff]
  have hAk'' : N.A k0 = (-cb) • (unitVec 3 - unitVec 2 : Point 4) := by
    rw [F.hAk]
    funext i
    fin_cases i <;> simp [unitVec, Fin.ext_iff]
  have hAg' : N.A g = (-N.A g 3) • (unitVec 2 - unitVec 3 : Point 4) := by
    funext i
    fin_cases i
    · show N.A g 0 = _
      simp [unitVec, Fin.ext_iff, hplg.1]
    · show N.A g 1 = _
      simp [unitVec, Fin.ext_iff, hplg.2]
    · show N.A g 2 = _
      simp [unitVec, Fin.ext_iff, hg2]
    · show N.A g 3 = _
      simp [unitVec, Fin.ext_iff]
  have hAg'' : N.A g = (N.A g 3) • (unitVec 3 - unitVec 2 : Point 4) := by
    funext i
    fin_cases i
    · show N.A g 0 = _
      simp [unitVec, Fin.ext_iff, hplg.1]
    · show N.A g 1 = _
      simp [unitVec, Fin.ext_iff, hplg.2]
    · show N.A g 2 = _
      simp [unitVec, Fin.ext_iff, hg2]
    · show N.A g 3 = _
      simp [unitVec, Fin.ext_iff]
  have hAa' : N.A ja = N.A ja 2 • unitVec 2 + N.A ja 3 • (unitVec 3 : Point 4) := by
    funext i
    fin_cases i
    · show N.A ja 0 = _
      simp [unitVec, Fin.ext_iff, hpla.1]
    · show N.A ja 1 = _
      simp [unitVec, Fin.ext_iff, hpla.2]
    · show N.A ja 2 = _
      simp [unitVec, Fin.ext_iff]
    · show N.A ja 3 = _
      simp [unitVec, Fin.ext_iff]
  have hb0 : ∀ k, k ≠ c → ∀ j, j ≠ ja → j ≠ jb → j ≠ k0 → j ≠ g → N.W k j = 0 := by
    intro k hk j h1 h2 h3 h4
    have hj : j = j0 ∨ j = a ∨ j = b := by
      by_contra hj
      rcases hcov j ⟨hj, h3⟩ with e | e | e
      · exact h4 e
      · exact h1 e
      · exact h2 e
    rcases WipNormal73z2.C73.fin3_cases n m c k F.hnm F.hnc F.hmc with e | e | e
    · rw [e]; exact (F.hunused j hj).1
    · rw [e]; exact (F.hunused j hj).2
    · exact absurd e hk
  have hca0 : N.W c ja = 0 := F.hWcP ja hja
  have hcb0 : N.W c jb = 0 := F.hWcP jb hjb
  by_cases hc1 : N.A ja 2 / (N.A ja 2 + N.A ja 3) < 1
  · have R : WipZ5.RotData N c (unitVec 2 - unitVec 3) (unitVec 1 - unitVec 3) {a, b} κf k0 g
        cb (-N.A g 3) μ :=
      { hZ := hZ, hZb := hZb, hK := hK, hK' := hK', hK0 := F.hμ.ne', hpZ := hkZ, hmZ := hgZ,
        hpm := Ne.symm hg.nek, hAp := hAk', hAm := hAg', hlp := F.hcb, hlm := neg_neg_of_pos hg3 }
    have Fm : WipZ5.BForm N c 2 3 ja jb k0 g κ' cb (-N.A g 3) :=
      { hAb := hba, hAp := hAk', hAm := hAg', hb0 := hb0 }
    exact WipZ5.caseB_core hex R Fm hAa' F.hnm F.hnc F.hmc (by decide) hjab hja.nek
      (Ne.symm hgja) hjb.nek (Ne.symm hgjb) haZ hbZ hs hκ' hca0 hcb0 F.hdn F.hdm F.hbase hc1
  · push_neg at hc1
    have R : WipZ5.RotData N c (unitVec 3 - unitVec 2) (unitVec 1 - unitVec 3) {a, b} κf g k0
        (N.A g 3) (-cb) μ :=
      { hZ := hZ, hZb := hZb, hK := hK, hK' := hK', hK0 := F.hμ.ne', hpZ := hgZ, hmZ := hkZ,
        hpm := hg.nek, hAp := hAg'', hAm := hAk'', hlp := hg3, hlm := neg_neg_of_pos F.hcb }
    have Fm : WipZ5.BForm N c 3 2 ja jb g k0 κ' (N.A g 3) (-cb) :=
      { hAb := hba, hAp := hAg'', hAm := hAk'',
        hb0 := fun k hk j h1 h2 h3 h4 => hb0 k hk j h1 h2 h4 h3 }
    have hAa'' : N.A ja = N.A ja 3 • unitVec 3 + N.A ja 2 • (unitVec 2 : Point 4) := by
      rw [add_comm]; exact hAa'
    have hc1' : N.A ja 3 / (N.A ja 3 + N.A ja 2) < 1 := by
      rw [le_div_iff hs, one_mul] at hc1
      rw [div_lt_one (by linarith)]
      linarith
    exact WipZ5.caseB_core hex R Fm hAa'' F.hnm F.hnc F.hmc (by decide) hjab (Ne.symm hgja)
      hja.nek (Ne.symm hgjb) hjb.nek haZ hbZ (by linarith) hκ' hca0 hcb0 F.hdn F.hdm
      (fun x => by rw [F.hbase x, max_comm]) hc1'

/-- **Type B.** -/
theorem FData.exitB (hex : ∀ x, N.eval x = Maximum 4 x) {g u v : Fin 7}
    (hg : IsP j0 a b k0 g) (hu : IsP j0 a b k0 u) (hv : IsP j0 a b k0 v) (hgu : g ≠ u)
    (hgv : g ≠ v) (huv : u ≠ v) (hcov : ∀ p, IsP j0 a b k0 p → p = g ∨ p = u ∨ p = v)
    (hg2 : N.A g 2 = -N.A g 3) (hg3 : 0 < N.A g 3) {κ' : ℝ} (hκ' : 0 < κ')
    (hvu : N.A v = (-κ') • N.A u) :
    (ConnectedComponents.mk (quotientMk (WipZ5.zfib N hex)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk WipPlanar73.ref73) := by
  have hplu := F.hplan u hu.1
  have hplg := F.hplan g hg.1
  have hsu : N.A u 2 + N.A u 3 ≠ 0 := by
    intro h0
    rcases lt_trichotomy (N.A u 2) 0 with h | h | h
    · -- `u` is a positive multiple of `g`
      apply F.hnp g u hgu (N.A u 3 / N.A g 3) (div_nonneg (by linarith) hg3.le)
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      have hg3' := hg3.ne'
      fin_cases i
      · show N.A u 0 = N.A u 3 / N.A g 3 * N.A g 0
        rw [hplu.1, hplg.1, mul_zero]
      · show N.A u 1 = N.A u 3 / N.A g 3 * N.A g 1
        rw [hplu.2, hplg.2, mul_zero]
      · show N.A u 2 = N.A u 3 / N.A g 3 * N.A g 2
        rw [hg2, mul_neg, div_mul_cancel _ hg3']
        linarith
      · show N.A u 3 = N.A u 3 / N.A g 3 * N.A g 3
        rw [div_mul_cancel _ hg3']
    · -- `u` vanishes
      have h3 : N.A u 3 = 0 := by linarith
      apply F.hnp g u hgu 0 le_rfl
      rw [zero_smul]
      funext i
      fin_cases i
      exacts [hplu.1, hplu.2, h, h3]
    · -- `u` is a positive multiple of `k0`
      apply F.hnp k0 u (Ne.symm hu.nek) (N.A u 2 / cb) (div_nonneg h.le F.hcb.le)
      rw [F.hAk]
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      have hcb := F.hcb.ne'
      fin_cases i
      · show N.A u 0 = N.A u 2 / cb * 0
        rw [hplu.1, mul_zero]
      · show N.A u 1 = N.A u 2 / cb * 0
        rw [hplu.2, mul_zero]
      · show N.A u 2 = N.A u 2 / cb * cb
        rw [div_mul_cancel _ hcb]
      · show N.A u 3 = N.A u 2 / cb * -cb
        rw [mul_neg, div_mul_cancel _ hcb]
        linarith
  rcases lt_or_gt_of_ne hsu with h | h
  · -- orient the pair by `v`
    have hsv : 0 < N.A v 2 + N.A v 3 := by
      rw [hvu]
      simp only [Pi.smul_apply, smul_eq_mul]
      nlinarith
    have huv' : N.A u = (-(1 / κ')) • N.A v := by
      rw [hvu, smul_smul]
      have : -(1 / κ') * -κ' = 1 := by field_simp
      rw [this, one_smul]
    refine F.exitB' hex hg hv hu hgv hgu huv.symm (fun p hp => ?_) hg2 hg3
      (div_pos one_pos hκ') huv' hsv
    rcases hcov p hp with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
    · exact Or.inr (Or.inl e)
  · exact F.exitB' hex hg hu hv hgu hgv huv hcov hg2 hg3 hκ' hvu h

end Exit

end MaxCaterpillar.Fiber.WipPP73
