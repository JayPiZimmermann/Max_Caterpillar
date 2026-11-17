import research.sN.wip_counts.pp73.Dev
import research.sN.wip_counts.pp73.COnly
import research.sN.wip_counts.pp73.Exit

/-! # pp73: the comparator form lies in the reducible component

`pp73` : every exact `(7,3)` network in comparator form (`CForm`: zero biases, a neuron `c`
with preactivation `μ (max(x₀,x₁) - max(x₂,x₃))`, `w₃ c · μ = 1`, rows `j0 = ca (e₀ - e₁)`,
`k0 = cb (e₂ - e₃)`) lies in the component of `ref73`. No hypothesis on zero-sum rows.

Route: deviation scaling (`dev_component`); the comparison pair (`pair_exists`, or two
nonnegatively proportional rows: `exit_prop`); the planarizing path (`qs_component`); the
comparison move (`co_component`); the planar lemma (`PData.classify`); type A is `P7Form`
up to symmetries (`FData.exitA`), type B is the planar base of `z5` (`FData.exitB`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPP73

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (preact eval_eq_preact sum3)

lemma third_P {j0 a b k0 : Fin 7} (hcard : (Finset.univ.filter (IsP j0 a b k0)).card = 3)
    {e f : Fin 7} : ∃ r, IsP j0 a b k0 r ∧ r ≠ e ∧ r ≠ f := by
  by_contra h
  push_neg at h
  have hsub : Finset.univ.filter (IsP j0 a b k0) ⊆ {e, f} := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hre : r = e
    · exact Or.inl hre
    · exact Or.inr (h r hr hre)
  have h1 := Finset.card_le_of_subset hsub
  have h2 : ({e, f} : Finset (Fin 7)).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
  rw [hcard] at h1
  exact absurd (h1.trans h2) (by norm_num)

/-- **The core: a bias-free exact network in comparator form.** -/
theorem core (nt : ZNet 4 7 3) (hex : ∀ x, nt.eval x = Maximum 4 x) {c : Fin 3} {j0 k0 : Fin 7}
    {ca cb μ : ℝ} (hca : 0 < ca) (hcb : 0 < cb) (hμ : 0 < μ) (hAj0 : nt.A j0 = ![ca, -ca, 0, 0])
    (hAk0 : nt.A k0 = ![0, 0, cb, -cb]) (hd : nt.d c * μ = 1)
    (hc : ∀ x, preact nt c x = μ * (max (x 0) (x 1) - max (x 2) (x 3))) {n m : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hdn : 0 < nt.d n) (hdm : nt.d m < 0) :
    (ConnectedComponents.mk (quotientMk (WipZ5.zfib nt hex)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk WipPlanar73.ref73) := by
  have hjk : j0 ≠ k0 := by
    intro h
    have e := congrFun hAj0 0
    rw [h, hAk0, v40, v40] at e
    linarith
  /- 1. deviation scaling -/
  obtain ⟨hex1, e1⟩ := dev_component hex hAj0 hca hμ hd hc hnm hnc hmc
  rw [e1]
  set N1 := devZ nt j0 c ca μ 0 with hN1
  have hN1A0 : N1.A j0 = ![ca, -ca, 0, 0] := by rw [hN1, devZ_zero_A0]; exact hAj0
  have hN1row : ∀ j, j ≠ j0 → N1.A j 0 = 0 := fun j hj => devZ_zero_row j hj
  have hN1k : N1.A k0 = ![0, 0, cb, -cb] := by
    rw [hN1, devZ_zero_A k0 hjk.symm, hAk0]
    simp only [v40, v41, v42, v43, add_zero]
  have hN1W0 : ∀ k, k ≠ c → N1.W k j0 = 0 := fun k hk => devZ_zero_w k hk
  have hN1Wc : N1.W c j0 = μ / ca := devZ_zero_wc
  have hN1c : ∀ x, preact N1 c x = μ * (max (x 0) (x 1) - max (x 2) (x 3)) :=
    fun x => devZ_c hAj0 hca hc le_rfl x
  have hN1d : N1.d = nt.d := rfl
  /- 2. the comparison pair -/
  rcases pair_exists (N := N1) (j0 := j0) (c := c) hN1row (rest_of hN1A0 hca hN1Wc hN1c)
      hμ.ne' with ⟨j, j', hjj, t, ht, hA⟩ | ⟨a, b, ha0, hb0, hab, hα, κ, hκ, hAb⟩
  · exact WipZ5.exit_prop _ hex1 hjj ht hA
  have hka : k0 ≠ a := by
    intro h
    apply hα
    have e := congrFun hN1k 1
    rw [h, v41] at e
    exact e
  have hkb : k0 ≠ b := by
    intro h
    have e := congrFun hN1k 1
    rw [h, hAb, v41] at e
    simp only [Pi.smul_apply, smul_eq_mul] at e
    rcases mul_eq_zero.1 e with h' | h'
    · linarith
    · exact hα h'
  /- 3. the planarizing path -/
  obtain ⟨hex2, e2⟩ := qs_component (N := N1) (j0 := j0) (a := a) (b := b) (c := c) (κ := κ)
    hex1 (Ne.symm ha0) (Ne.symm hb0) hab hα (hN1row a ha0) hAb hκ hN1A0 hca hN1Wc hN1W0 hμ
    hd hN1c hnm hnc hmc
  rw [e2]
  set N2 := qsZ N1 j0 a b c μ κ 0 with hN2
  have hN2A0 : N2.A j0 = ![ca, -ca, 0, 0] := by
    rw [hN2, qsZ0_A_keep j0 (Or.inl rfl)]; exact hN1A0
  have hN2Aa : N2.A a = N1.A a := qsZ0_A_keep a (Or.inr (Or.inl rfl))
  have hN2Ab : N2.A b = N1.A b := qsZ0_A_keep b (Or.inr (Or.inr rfl))
  have hk' : ¬(k0 = j0 ∨ k0 = a ∨ k0 = b) := by
    rintro (h | h | h)
    · exact hjk h.symm
    · exact hka h
    · exact hkb h
  have hN2k : N2.A k0 = ![0, 0, cb, -cb] := by
    rw [hN2, qsZ0_A_other k0 hk', hN1k]
    simp only [v40, v41, v42, v43, zero_mul, add_zero]
  have hN2plan : ∀ j, ¬(j = j0 ∨ j = a ∨ j = b) → N2.A j 0 = 0 ∧ N2.A j 1 = 0 := by
    intro j hj
    rw [hN2, qsZ0_A_other j hj]
    exact ⟨hN1row j (fun h => hj (Or.inl h)), rfl⟩
  have hN2Wo : ∀ k, k ≠ c → N2.W k a = 0 ∧ N2.W k b = 0 :=
    fun k hk => ⟨qsZ0_Wa k hk, qsZ0_Wb k hk⟩
  have hN2α : N2.A a 1 ≠ 0 := by rw [hN2Aa]; exact hα
  have hN2Wca : N2.W c a = μ / N2.A a 1 := by rw [hN2Aa]; exact qsZ0_Wca
  have hN2Wcb : N2.W c b = -(μ / (N2.A a 1 * κ)) := by rw [hN2Aa]; exact qsZ0_Wcb hab
  have hN2Wc0 : N2.W c j0 = μ / ca := by
    rw [hN2, qsZ0_W_other c j0 (Ne.symm ha0) (Ne.symm hb0)]; exact hN1Wc
  have hN2W0 : ∀ k, k ≠ c → N2.W k j0 = 0 := by
    intro k hk
    rw [hN2, qsZ0_W_other k j0 (Ne.symm ha0) (Ne.symm hb0)]
    exact hN1W0 k hk
  have hN2c : ∀ x, preact N2 c x = μ * (max (x 0) (x 1) - max (x 2) (x 3)) :=
    fun x => qsZ_c (Ne.symm ha0) (Ne.symm hb0) hab hα (hN1row a ha0) hAb hκ hN1A0 hca hN1Wc
      hN1c le_rfl x
  have hN2Aa0 : N2.A a 0 = 0 := by rw [hN2Aa]; exact hN1row a ha0
  have hN2Ab' : N2.A b = (-κ) • N2.A a := by rw [hN2Aa, hN2Ab]; exact hAb
  /- 4. the comparison move -/
  obtain ⟨hex3, e3⟩ := co_component (N := N2) (j0 := j0) (a := a) (b := b) (k0 := k0) (c := c)
    (μ := μ) (κ := κ) (cb := cb) hex2 (Ne.symm ha0) (Ne.symm hb0) hab hjk.symm hka hkb hN2A0
    hca hN2k hcb hN2Aa0 hN2α hN2Ab' hκ hN2Wc0 hN2Wca hN2Wcb hN2Wo hμ hd hN2c hnm hnc hmc
  rw [e3]
  set N3 := coZ N2 j0 a b k0 c μ κ cb 1 with hN3
  /- 5. degenerate end -/
  by_cases hdeg : ∃ j j' : Fin 7, j ≠ j' ∧ ∃ t : ℝ, 0 ≤ t ∧ N3.A j' = t • N3.A j
  · obtain ⟨j, j', hjj, t, ht, hA⟩ := hdeg
    exact WipZ5.exit_prop _ hex3 hjj ht hA
  push_neg at hdeg
  /- 6. the final normal form -/
  have hN3a1 : N3.A a 1 = N2.A a 1 := by rw [hN3, coZ1_Aa]; rfl
  have hN3c : ∀ x, preact N3 c x = μ * (max (x 0) (x 1) - max (x 2) (x 3)) :=
    coZ_c (Ne.symm ha0) (Ne.symm hb0) hab hjk.symm hka hkb hN2A0 hca hN2k hcb hN2Aa0 hN2α
      hN2Ab' hκ hN2Wc0 hN2Wca hN2Wcb hN2c 1
  have F : FData N3 j0 a b k0 n m c ca cb μ κ :=
    { hnm := hnm
      hnc := hnc
      hmc := hmc
      h0a := Ne.symm ha0
      h0b := Ne.symm hb0
      hab := hab
      hk0 := hjk.symm
      hka := hka
      hkb := hkb
      hca := hca
      hcb := hcb
      hμ := hμ
      hκ := hκ
      hA0 := by rw [hN3, coZ1_A_other j0 (Ne.symm ha0) (Ne.symm hb0)]; exact hN2A0
      hAk := by rw [hN3, coZ1_A_other k0 hka hkb]; exact hN2k
      hAa := by rw [hN3, coZ1_Aa]; rfl
      hα := by rw [hN3a1]; exact hN2α
      hAb := coZ1_Ab hab
      hplan := fun j hj => by
        rw [hN3, coZ1_A_other j (fun h => hj (Or.inr (Or.inl h)))
          (fun h => hj (Or.inr (Or.inr h)))]
        exact hN2plan j hj
      hunused := fun j hj => by
        rw [hN3, coZ1_W_keep n j (Or.inl hnc), coZ1_W_keep m j (Or.inl hmc)]
        rcases hj with h | h | h
        · rw [h]; exact ⟨hN2W0 n hnc, hN2W0 m hmc⟩
        · rw [h]; exact ⟨(hN2Wo n hnc).1, (hN2Wo m hmc).1⟩
        · rw [h]; exact ⟨(hN2Wo n hnc).2, (hN2Wo m hmc).2⟩
      hWc0 := by
        rw [hN3, coZ1_W_keep c j0 (Or.inr (Or.inl rfl))]; exact hN2Wc0
      hWca := by
        rw [hN3a1, hN3, coZ1_W_keep c a (Or.inr (Or.inr (Or.inl rfl)))]; exact hN2Wca
      hWcb := by
        rw [hN3a1, hN3, coZ1_W_keep c b (Or.inr (Or.inr (Or.inr rfl)))]; exact hN2Wcb
      hWck := coZ1_Wck hjk.symm hka hkb
      hWcP := fun j hj => coZ1_Wc_other j hj.1 hj.2
      hdn := hdn
      hdm := hdm
      hd := hd
      hnp := hdeg
      hbase := base_of_exact N3 hnm hnc hmc hμ hd hex3 hN3c }
  /- 7. the planar lemma and the two exits -/
  have hcard := card_P (Ne.symm ha0) (Ne.symm hb0) hab hjk.symm hka hkb
  rcases F.pdata.classify hcard with ⟨e, f, he, hf, he2, he3, hf2, hf3⟩ |
      ⟨g, u, v, hg, hu, hv, hgu, hgv, huv, hcov, hg2, hg3, κ', hκ', hvu⟩
  · obtain ⟨r, hr, hre, hrf⟩ := third_P hcard (e := e) (f := f)
    exact F.exitA hex3 he hf hr hre hrf he2 he3 hf2 hf3
  · exact F.exitB hex3 hg hu hv hgu hgv huv hcov hg2 hg3 hκ' hvu

/-- **The comparator form lies in the reducible component.** -/
theorem pp73 (net : ExactFiber 4 7 3) (h : CForm net.val) :
    (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk WipPlanar73.ref73) := by
  obtain ⟨hzb, c, j0, k0, ca, cb, μ, hca, hcb, hμ, hAj0, hAk0, hd, hc⟩ := h
  have hex : ∀ x, net.val.toZ.eval x = Maximum 4 x := net.val.toZ_eval_of_max net.property
  rw [← WipZ5.zfib_eq net hzb hex]
  have hc' : ∀ x, preact net.val.toZ c x = μ * (max (x 0) (x 1) - max (x 2) (x 3)) :=
    fun x => hc x
  obtain ⟨n, m, hnm, hnc, hmc⟩ := exists_nm c
  have hbase := base_of_exact net.val.toZ hnm hnc hmc hμ hd hex hc'
  rcases base_signs net.val.toZ hbase with ⟨hdn, hdm⟩ | ⟨hdm, hdn⟩
  · exact core net.val.toZ hex hca hcb hμ hAj0 hAk0 hd hc' hnm hnc hmc hdn hdm
  · exact core net.val.toZ hex hca hcb hμ hAj0 hAk0 hd hc' hnm.symm hmc hnc hdm hdn

end MaxCaterpillar.Fiber.WipPP73
