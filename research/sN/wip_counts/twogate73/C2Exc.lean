import research.sN.wip_counts.twogate73.C2Forms

/-! # twogate73 / C2Exc: the intercepts in the exceptional row configurations

For `k` with `Tp k = 0` and `Gp k` vanishing on the closed free cross walls (`HVcl`):

* E1: `Gp k = κ (A - B) + ω₁ hook i j j' + ω₂ hook i' j' j` (no crease identity needed);
* E2a: the crease at the free crossing of the root kills its weight;
  `Gp k = κ (A - B) + ω psiA i' j j' θ`;
* E2b: likewise, `Gp k = κ (A - B) + ω psiB i i' j j' θ`;
* E3: the crease at the common crossing gives `W_root |λ| + W_jb |t| = 0`;
  `Gp k = κ (A - B) + ω psiC i i' j j' ρ`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)

variable {h₁ : ℕ}

lemma vertex_zero_fun {f : Point 4 → ℝ} {c' d' a' b' : Fin 4} (hac : a' ≠ c') (had : a' ≠ d')
    (hbc : b' ≠ c') (hbd : b' ≠ d') (hcd : c' ≠ d')
    (hf : ∀ x : Point 4, x a' = x b' → x c' ≤ x a' → x d' ≤ x a' → f x = 0) :
    f (-unitVec c') = 0 ∧ f (-unitVec d') = 0 := by
  constructor
  · refine hf _ ?_ ?_ ?_
    · rw [negE_ne hac, negE_ne hbc]
    · rw [negE_self, negE_ne hac]
      norm_num
    · rw [negE_ne hcd.symm, negE_ne hac]
  · refine hf _ ?_ ?_ ?_
    · rw [negE_ne had, negE_ne hbd]
    · rw [negE_ne hcd, negE_ne had]
    · rw [negE_self, negE_ne had]
      norm_num

/-- Closing step for the exceptional cases: the free walls `Wc`, `Wd` contain all vertices. -/
theorem close_exc (nt : ZNet 4 h₁ 3) (k : Fin 3) (hTk : nt.Tp k = 0) {p q r s : Fin 4}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s) {i j i' j' : Fin 4}
    (hct : CrossTuple p q r s i j i' j') (fc : FreePair nt i j' i' j)
    (fd : FreePair nt i' j i j') (hv : HVcl nt p q r s k) {Θ : Point 4 → ℝ}
    (hF : FrameForm p q r s (fun x => nt.Gp k x - Θ x)) (hΘd : Θ (diag 1) = 0)
    (hΘc : ∀ x : Point 4, x i = x j' → x i' ≤ x i → x j ≤ x i → Θ x = 0)
    (hΘe : ∀ x : Point 4, x i' = x j → x i ≤ x i' → x j' ≤ x i' → Θ x = 0) :
    ∃ κ : ℝ, ∀ x, nt.Gp k x = κ * (max (x p) (x q) - max (x r) (x s)) + Θ x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hcv⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
  have gc := vertex_zero hpq hpr hps hqr hqs hrs hcov hv (ct_swap1 hct) fc
  have gd := vertex_zero hpq hpr hps hqr hqs hrs hcov hv (ct_swap2 hct) fd
  have tc := vertex_zero_fun h2.symm h6 h1.symm h5 h3 hΘc
  have td := vertex_zero_fun h2 h1 h6.symm h5.symm h4.symm hΘe
  refine form_close nt k hTk hpq hpr hps hqr hqs hrs hcov hF hΘd (fun y => ?_) (fun y => ?_)
  · rcases hcv y with rfl | rfl | rfl | rfl
    · exact gc.1
    · exact gd.2
    · exact gd.1
    · exact gc.2
  · rcases hcv y with rfl | rfl | rfl | rfl
    · exact tc.1
    · exact td.2
    · exact td.1
    · exact tc.2

/-! ## E1 -/

theorem form_E1 (nt : ZNet 4 h₁ 3) (k : Fin 3) (hTk : nt.Tp k = 0) {p q r s : Fin 4}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    {i j i' j' : Fin 4} {ja jb : Fin h₁} (hE : E1Rows nt p q r s i j i' j' ja jb)
    (hv : HVcl nt p q r s k) :
    ∃ κ ω1 ω2 : ℝ, ∀ x, nt.Gp k x = κ * (max (x p) (x q) - max (x r) (x s)) +
      ω1 * hook i j j' x + ω2 * hook i' j' j x := by
  have hcov := WipNormal73z2.R1S73.cover4 p q r s hpq hpr hps hqr hqs hrs
  obtain ⟨hct, hB, ⟨lam, hl, hla⟩, ⟨mu, hm, hmb⟩⟩ := hE
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
  obtain ⟨-, -, fjj', fj'j⟩ := fpair_of_ct hct
  obtain ⟨ai, aj, -⟩ := root_entries h6 hla
  obtain ⟨bi', bj', bo⟩ := root_entries h1 hmb
  have fc : FreePair nt i j' i' j :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs (ct_swap1 hct) hB.2.1
      (fun _ h => absurd h (by rw [aj]; exact neg_ne_zero.2 hl))
      (fun h _ => absurd h (by rw [bi']; exact hm))
  have fd : FreePair nt i' j i j' :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs (ct_swap2 hct) hB.2.1
      (fun h _ => absurd h (by rw [ai]; exact hl))
      (fun _ h => absurd h (by rw [bj']; exact neg_ne_zero.2 hm))
  have hF : FrameForm p q r s (fun x => nt.Gp k x -
      (nt.W k ja * |lam| * hook i j j' x + nt.W k jb * |mu| * hook i' j' j x)) := by
    have hL : IsLin (fun x => nt.W k ja * min lam 0 * (x i - x j) +
        nt.W k jb * min mu 0 * (x i' - x j')) := (isLin_diff _ i j).add (isLin_diff _ i' j')
    refine ((((gp_minus_T nt k hB).add (frameForm_relu fj'j (nt.W k ja * |lam|))).add
      (frameForm_relu fjj' (nt.W k jb * |mu|))).add_lin hL).congr fun x => ?_
    dsimp only
    rw [hla, hmb, relu_mul_eq, relu_mul_eq]
    unfold hook
    ring
  obtain ⟨κ, hκ⟩ := close_exc nt k hTk hpq hpr hps hqr hqs hrs hcov hct fc fd hv
    (Θ := fun x => nt.W k ja * |lam| * hook i j j' x + nt.W k jb * |mu| * hook i' j' j x) hF
    (by simp only [hook_diag, mul_zero, add_zero])
    (fun x e1 e2 e3 => by
      show nt.W k ja * |lam| * hook i j j' x + nt.W k jb * |mu| * hook i' j' j x = 0
      rw [hook_zero1 e1 e3, hook_zero2 (by linarith) (by linarith)]
      ring)
    (fun x e1 e2 e3 => by
      show nt.W k ja * |lam| * hook i j j' x + nt.W k jb * |mu| * hook i' j' j x = 0
      rw [hook_zero2 (by linarith) (by linarith), hook_zero1 e1 e3]
      ring)
  exact ⟨κ, nt.W k ja * |lam|, nt.W k jb * |mu|, fun x => by rw [hκ x]; ring⟩

/-! ## E2a -/

theorem form_E2a (nt : ZNet 4 h₁ 3) (k : Fin 3) (hTk : nt.Tp k = 0) {p q r s : Fin 4}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    {i j i' j' : Fin 4} {ja jb : Fin h₁} {θ : ℝ} (hE : E2aRows nt p q r s i j i' j' ja jb θ)
    (hv : HVcl nt p q r s k) :
    ∃ κ ω : ℝ, ∀ x, nt.Gp k x = κ * (max (x p) (x q) - max (x r) (x s)) +
      ω * psiA i' j j' θ x := by
  have hcov := WipNormal73z2.R1S73.cover4 p q r s hpq hpr hps hqr hqs hrs
  obtain ⟨hct, hB, hθ, ⟨lam, hl, hla⟩, ⟨t, ht, htb⟩⟩ := hE
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
  obtain ⟨-, -, fjj', -⟩ := fpair_of_ct hct
  obtain ⟨ai, aj, -⟩ := root_entries h6 hla
  have bi : nt.A jb i = 0 := by
    rw [entry_of_lin htb, unitVec_ne h2, unitVec_ne h6.symm, unitVec_ne h4]
    ring
  have bj : nt.A jb j = t * θ := by
    rw [entry_of_lin htb, unitVec_ne h3, unitVec_self, unitVec_ne h5]
    ring
  have bi' : nt.A jb i' = t := by
    rw [entry_of_lin htb, unitVec_self, unitVec_ne h3.symm, unitVec_ne h1.symm]
    ring
  have bj' : nt.A jb j' = -(t * (1 + θ)) := by
    rw [entry_of_lin htb, unitVec_ne h1, unitVec_ne h5.symm, unitVec_self]
    ring
  have htθ : t * θ ≠ 0 := mul_ne_zero ht hθ.ne'
  have fa : FreePair nt i' j' i j :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs hct hB.2.1
      (fun h _ => absurd h (by rw [ai]; exact hl)) (fun _ h => absurd h (by rw [bj]; exact htθ))
  have fc : FreePair nt i j' i' j :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs (ct_swap1 hct) hB.2.1
      (fun _ h => absurd h (by rw [aj]; exact neg_ne_zero.2 hl))
      (fun h _ => absurd h (by rw [bi']; exact ht))
  have fd : FreePair nt i' j i j' :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs (ct_swap2 hct) hB.2.1
      (fun h _ => absurd h (by rw [ai]; exact hl))
      (fun _ h => absurd h (by rw [bj']; exact neg_ne_zero.2 (mul_ne_zero ht (by linarith : (0:ℝ) < 1 + θ).ne')))
  have hWa : nt.W k ja = 0 := by
    refine weight_zero_sep nt k hpr hps hqr hqs (hvo_of_hvcl hpq hpr hps hqr hqs hrs hcov hv)
      hB.1 (hoth_of hB) hB.2.2.1 hct ⟨fa, ?_⟩ ?_
    · rw [ai, aj, mul_neg]
      exact neg_neg_of_pos (mul_self_pos.2 hl)
    · rw [ai, aj, bi, bj, mul_zero]
      exact mul_ne_zero hl htθ
  have hF : FrameForm p q r s (fun x => nt.Gp k x - nt.W k jb * |t| * psiA i' j j' θ x) := by
    have hL : IsLin (fun x => nt.W k jb * min t 0 * (x i' + θ * x j - (1 + θ) * x j')) :=
      (((isLin_coord i').add ((isLin_coord j).smul θ)).sub
        ((isLin_coord j').smul (1 + θ))).smul _
    refine (((gp_minus_T nt k hB).add
      (frameForm_relu fjj' (nt.W k jb * |t| * (1 + θ)))).add_lin hL).congr fun x => ?_
    dsimp only
    rw [hWa, htb, relu_mul_eq]
    unfold psiA
    ring
  obtain ⟨κ, hκ⟩ := close_exc nt k hTk hpq hpr hps hqr hqs hrs hcov hct fc fd hv
    (Θ := fun x => nt.W k jb * |t| * psiA i' j j' θ x) hF
    (by simp only [psiA_diag, mul_zero])
    (fun x e1 e2 e3 => by
      show nt.W k jb * |t| * psiA i' j j' θ x = 0
      rw [psiA_zero_c hθ.le (by linarith) (by linarith), mul_zero])
    (fun x e1 e2 e3 => by
      show nt.W k jb * |t| * psiA i' j j' θ x = 0
      rw [psiA_zero_d hθ.le e1 (by linarith), mul_zero])
  exact ⟨κ, nt.W k jb * |t|, fun x => by rw [hκ x]⟩

/-! ## E2b -/

theorem form_E2b (nt : ZNet 4 h₁ 3) (k : Fin 3) (hTk : nt.Tp k = 0) {p q r s : Fin 4}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    {i j i' j' : Fin 4} {ja jb : Fin h₁} {θ : ℝ} (hE : E2bRows nt p q r s i j i' j' ja jb θ)
    (hv : HVcl nt p q r s k) :
    ∃ κ ω : ℝ, ∀ x, nt.Gp k x = κ * (max (x p) (x q) - max (x r) (x s)) +
      ω * psiB i i' j j' θ x := by
  have hcov := WipNormal73z2.R1S73.cover4 p q r s hpq hpr hps hqr hqs hrs
  obtain ⟨hct, hB, hθ0, hθ1, ⟨lam, hl, hla⟩, ⟨t, ht, htb⟩⟩ := hE
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
  obtain ⟨-, fi'i, fjj', -⟩ := fpair_of_ct hct
  obtain ⟨ai, aj, -⟩ := root_entries h6 hla
  have bi : nt.A jb i = -(t * θ) := by
    rw [entry_of_lin htb, unitVec_ne h2, unitVec_self, unitVec_ne h4]
    ring
  have bj : nt.A jb j = 0 := by
    rw [entry_of_lin htb, unitVec_ne h3, unitVec_ne h6, unitVec_ne h5]
    ring
  have bi' : nt.A jb i' = t := by
    rw [entry_of_lin htb, unitVec_self, unitVec_ne h2.symm, unitVec_ne h1.symm]
    ring
  have htθ : t * θ ≠ 0 := mul_ne_zero ht hθ0.ne'
  have fa : FreePair nt i' j' i j :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs hct hB.2.1
      (fun h _ => absurd h (by rw [ai]; exact hl))
      (fun h _ => absurd h (by rw [bi]; exact neg_ne_zero.2 htθ))
  have fc : FreePair nt i j' i' j :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs (ct_swap1 hct) hB.2.1
      (fun _ h => absurd h (by rw [aj]; exact neg_ne_zero.2 hl))
      (fun h _ => absurd h (by rw [bi']; exact ht))
  have fd : FreePair nt i' j i j' :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs (ct_swap2 hct) hB.2.1
      (fun h _ => absurd h (by rw [ai]; exact hl))
      (fun h _ => absurd h (by rw [bi]; exact neg_ne_zero.2 htθ))
  have hWa : nt.W k ja = 0 := by
    refine weight_zero_sep nt k hpr hps hqr hqs (hvo_of_hvcl hpq hpr hps hqr hqs hrs hcov hv)
      hB.1 (hoth_of hB) hB.2.2.1 hct ⟨fa, ?_⟩ ?_
    · rw [ai, aj, mul_neg]
      exact neg_neg_of_pos (mul_self_pos.2 hl)
    · rw [ai, aj, bi, bj, mul_zero, neg_mul_neg]
      exact (mul_ne_zero hl htθ).symm
  have hF : FrameForm p q r s (fun x => nt.Gp k x - nt.W k jb * |t| * psiB i i' j j' θ x) := by
    have hL : IsLin (fun x => nt.W k jb * min t 0 * (x i' - θ * x i - (1 - θ) * x j')) :=
      (((isLin_coord i').sub ((isLin_coord i).smul θ)).sub
        ((isLin_coord j').smul (1 - θ))).smul _
    refine ((((gp_minus_T nt k hB).add
      (frameForm_relu fi'i (nt.W k jb * |t| * θ))).add
      (frameForm_relu fjj' (nt.W k jb * |t| * (1 - θ)))).add_lin hL).congr fun x => ?_
    dsimp only
    rw [hWa, htb, relu_mul_eq]
    unfold psiB
    ring
  obtain ⟨κ, hκ⟩ := close_exc nt k hTk hpq hpr hps hqr hqs hrs hcov hct fc fd hv
    (Θ := fun x => nt.W k jb * |t| * psiB i i' j j' θ x) hF
    (by simp only [psiB_diag, mul_zero])
    (fun x e1 e2 e3 => by
      show nt.W k jb * |t| * psiB i i' j j' θ x = 0
      rw [psiB_zero_c e1 e2 e3, mul_zero])
    (fun x e1 e2 e3 => by
      show nt.W k jb * |t| * psiB i i' j j' θ x = 0
      rw [psiB_zero_d hθ0.le hθ1.le e1 (by linarith) (by linarith), mul_zero])
  exact ⟨κ, nt.W k jb * |t|, fun x => by rw [hκ x]⟩

/-! ## E3 -/

theorem form_E3 (nt : ZNet 4 h₁ 3) (k : Fin 3) (hTk : nt.Tp k = 0) {p q r s : Fin 4}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    {i j i' j' : Fin 4} {ja jb : Fin h₁} {ρ : ℝ} (hE : E3Rows nt p q r s i j i' j' ja jb ρ)
    (hv : HVcl nt p q r s k) :
    ∃ κ ω : ℝ, ∀ x, nt.Gp k x = κ * (max (x p) (x q) - max (x r) (x s)) +
      ω * psiC i i' j j' ρ x := by
  have hcov := WipNormal73z2.R1S73.cover4 p q r s hpq hpr hps hqr hqs hrs
  obtain ⟨hct, hB, hρ, ⟨lam, hl, hla⟩, ⟨t, ht, htb⟩⟩ := hE
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
  obtain ⟨fii', -, -, -⟩ := fpair_of_ct hct
  obtain ⟨ai, aj, -⟩ := root_entries h6 hla
  have bi : nt.A jb i = t := by
    rw [entry_of_lin htb, unitVec_self, unitVec_ne h6.symm, unitVec_ne h2, unitVec_ne h4]
    ring
  have bj : nt.A jb j = -t := by
    rw [entry_of_lin htb, unitVec_ne h6, unitVec_self, unitVec_ne h3, unitVec_ne h5]
    ring
  have bi' : nt.A jb i' = -(t * ρ) := by
    rw [entry_of_lin htb, unitVec_ne h2.symm, unitVec_ne h3.symm, unitVec_self,
      unitVec_ne h1.symm]
    ring
  have fa : FreePair nt i' j' i j :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs hct hB.2.1
      (fun h _ => absurd h (by rw [ai]; exact hl)) (fun h _ => absurd h (by rw [bi]; exact ht))
  have fc : FreePair nt i j' i' j :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs (ct_swap1 hct) hB.2.1
      (fun _ h => absurd h (by rw [aj]; exact neg_ne_zero.2 hl))
      (fun h _ => absurd h (by rw [bi']; exact neg_ne_zero.2 (mul_ne_zero ht hρ.ne')))
  have fd : FreePair nt i' j i j' :=
    free_of_onlyT nt hpq hpr hps hqr hqs hrs (ct_swap2 hct) hB.2.1
      (fun h _ => absurd h (by rw [ai]; exact hl)) (fun h _ => absurd h (by rw [bi]; exact ht))
  have hrel : nt.W k ja * |lam| + nt.W k jb * |t| = 0 := by
    have e := weight_rel_common nt k hpr hps hqr hqs
      (hvo_of_hvcl hpq hpr hps hqr hqs hrs hcov hv) hB.1 (hoth_of hB) hB.2.2.1 hB.2.2.2.1 hct
      ⟨fa, by rw [ai, aj, mul_neg]; exact neg_neg_of_pos (mul_self_pos.2 hl)⟩
      (by rw [ai, aj, bi, bj]; ring)
    rw [ai, bi] at e
    exact e
  have hF : FrameForm p q r s (fun x => nt.Gp k x - nt.W k jb * |t| * psiC i i' j j' ρ x) := by
    have hL : IsLin (fun x => nt.W k ja * min lam 0 * (x i - x j) +
        nt.W k jb * min t 0 * (x i - x j - ρ * (x i' - x j'))) :=
      (isLin_diff (nt.W k ja * min lam 0) i j).add (IsLin.smul (nt.W k jb * min t 0)
        (((isLin_coord i).sub (isLin_coord j)).sub (isLin_diff ρ i' j')))
    refine (((gp_minus_T nt k hB).add
      (frameForm_relu fii' (nt.W k jb * |t| * ρ))).add_lin hL).congr fun x => ?_
    dsimp only
    rw [hla, htb, relu_mul_eq, relu_mul_eq]
    unfold psiC
    linear_combination relu (x i - x j) * hrel
  obtain ⟨κ, hκ⟩ := close_exc nt k hTk hpq hpr hps hqr hqs hrs hcov hct fc fd hv
    (Θ := fun x => nt.W k jb * |t| * psiC i i' j j' ρ x) hF
    (by simp only [psiC_diag, mul_zero])
    (fun x e1 e2 e3 => by
      show nt.W k jb * |t| * psiC i i' j j' ρ x = 0
      rw [psiC_zero_c hρ.le e1 e2 e3, mul_zero])
    (fun x e1 e2 e3 => by
      show nt.W k jb * |t| * psiC i i' j j' ρ x = 0
      rw [psiC_zero_d hρ.le e1 (by linarith) (by linarith), mul_zero])
  exact ⟨κ, nt.W k jb * |t|, fun x => by rw [hκ x]⟩

end MaxCaterpillar.Fiber.WipTwoGate73
