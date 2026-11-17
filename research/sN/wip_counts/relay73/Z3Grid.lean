import research.sN.wip_counts.relay73.Visible

/-! # relay73 / Z3Grid: at `z = 3` no root closes, and one root confines the survivors (step `a5b`)

Fix a role tuple `Roles73 net n m c p q r s` of an exact `(7,3)` network with `z = 3` zero-sum
rows and `NoProp`. By `z3_crossing` the nonzero-sum rows are `P1, P2` (positive sum) and
`N1, N2` (negative sum), and the class segments `[u_P1, u_P2]`, `[u_N1, u_N2]` meet at a point
(`u_j = fhat j`). Write `ω_j = W_cj |s_j|`, so `Ω_c(u) = Σ_{u_j = u} ω_j` and `τ_c = ω_P1 + ω_P2`.

* `grid73` (step theorem). If every class has the same coordinate `κ < 0` at an index `o` of a
  frame pair `{o, x}`, and the two cross pairs `(x, y1)`, `(x, y2)` are free, then `visible73`
  gives zero fiber sums of `ω` along `y1` and along `y2`: the signed measure `Σ ω_j δ_{u_j}` on
  the plane `{u_o = κ, Σ u = -1}` has zero marginals in the coordinates `y1` and `y2`. With
  `τ_c = 0` it is `ω (δ_P1 - δ_P2) + ν (δ_N1 - δ_N2)`; a 1D dipole analysis (`marg1`) of each
  marginal and the crossing of the two segments (used only when both dipoles are parallel to a
  coordinate axis: `marg2`) show that the measure vanishes, i.e. `CorrZero73 net c`.
* `z3_plane`, `z3_dep`: all classes lie in the plane through the crossing point spanned by
  `u_P1 - u_P2` and `u_N1 - u_N2`, so any three class differences are linearly dependent
  (`dep2`).
* `link73`: if `Ω_c(v) ≠ 0` and `v` is visible through a free cross pair, `v` has a partner
  class agreeing with `v` on the complement (contrapositive of `visible_kill`).
* `share73`: two partners of `v` along `(x, y1)` and `(x, y2)` force every class to have the
  coordinate `v_o` (`z3_dep` evaluated at `o`, `y1`, `y2`).
* `corr_of_links`: if `v_o < 0` and the two cross pairs `(x, y1)`, `(x, y2)` are free, then
  `Ω_c(v) = 0` (otherwise `link73` + `share73` give the hypotheses of `grid73`).
* `z3_noroot` (step theorem): all four cross pairs free ⇒ `CorrZero73 net c` (every class has a
  negative coordinate `i`; apply `corr_of_links` with `o = i`). No three-link argument is
  needed.
* `z3_root_reduce` (step theorem): with the root `(p, r)` (`roots_z3`: the other three cross
  pairs are free), a class with `Ω_c ≠ 0` has `u_p ≥ 0` and `u_r ≥ 0` (`corr_of_links` with
  `o = p`, pairs `(q,r), (q,s)`; with `o = r`, pairs `(s,p), (s,q)`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipRelay73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2 MaxCaterpillar.Fiber.WipNormal73z2.R1S73

/-! ## Finite bookkeeping -/

lemma sum_four73 {f : Fin 7 → ℝ} {a b c d : Fin 7} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hf : ∀ j, j ≠ a → j ≠ b → j ≠ c → j ≠ d → f j = 0) :
    ∑ j, f j = f a + f b + f c + f d := by
  have h := Finset.sum_subset (Finset.subset_univ ({a, b, c, d} : Finset (Fin 7))) (f := f)
    (fun j _ hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hf j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2)
  rw [← h, Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_pair hcd]
  ring

/-- A zero marginal has zero total. -/
lemma total_of_marg {P : Fin 7 → Prop} [DecidablePred P] {g w : Fin 7 → ℝ}
    (h : ∀ t : ℝ, ∑ j, (if P j ∧ g j = t then w j else 0) = 0) :
    ∑ j, (if P j then w j else 0) = 0 := by
  have e : ∑ j, (if P j then w j else 0) =
      ∑ t in Finset.univ.image g, ∑ j, (if P j ∧ g j = t then w j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ∀ t, (if P j ∧ g j = t then w j else 0) =
        if g j = t then (if P j then w j else 0) else 0 := by
      intro t
      by_cases hP : P j
      · by_cases hg : g j = t
        · rw [if_pos ⟨hP, hg⟩, if_pos hg, if_pos hP]
        · rw [if_neg (fun h => hg h.2), if_neg hg]
      · rw [if_neg (fun h => hP h.1)]
        by_cases hg : g j = t
        · rw [if_pos hg, if_neg hP]
        · rw [if_neg hg]
    simp only [hj]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem g (Finset.mem_univ j))]
  rw [e]
  exact Finset.sum_eq_zero fun t _ => h t

/-- Two points of `R⁴` with equal coordinate sums agreeing at three coordinates are equal. -/
lemma pt_eq3 {u v : Point 4} {o x y1 y2 : Fin 4} (hox : o ≠ x) (hoy1 : o ≠ y1) (hoy2 : o ≠ y2)
    (hxy1 : x ≠ y1) (hxy2 : x ≠ y2) (hy12 : y1 ≠ y2) (hs : ∑ i, u i = ∑ i, v i)
    (ho : u o = v o) (h1 : u y1 = v y1) (h2 : u y2 = v y2) : u = v := by
  have hu := sum4 o x y1 y2 hox hoy1 hoy2 hxy1 hxy2 hy12 u
  have hv := sum4 o x y1 y2 hox hoy1 hoy2 hxy1 hxy2 hy12 v
  have hx : u x = v x := by linarith
  funext i
  rcases cover4 o x y1 y2 hox hoy1 hoy2 hxy1 hxy2 hy12 i with h | h | h | h <;> rw [h]
  · exact ho
  · exact hx
  · exact h1
  · exact h2

/-! ## Signed measures with zero marginals -/

/-- **One marginal of two dipoles.** If `ω (δ_a1 - δ_a2) + ν (δ_b1 - δ_b2)` is the zero measure
on `ℝ`, then both dipoles vanish, or they cancel straight, or crosswise. -/
lemma marg1 {a1 a2 b1 b2 ω ν : ℝ}
    (h : ∀ t : ℝ, (if a1 = t then ω else 0) + (if a2 = t then -ω else 0) +
      (if b1 = t then ν else 0) + (if b2 = t then -ν else 0) = 0) :
    ((ω = 0 ∨ a1 = a2) ∧ (ν = 0 ∨ b1 = b2)) ∨
      (ω ≠ 0 ∧ b1 = a1 ∧ b2 = a2 ∧ ν = -ω) ∨ (ω ≠ 0 ∧ b1 = a2 ∧ b2 = a1 ∧ ν = ω) := by
  have hN : (ω = 0 ∨ a1 = a2) → (ν = 0 ∨ b1 = b2) := by
    intro hP
    by_cases hb : b1 = b2
    · exact Or.inr hb
    · left
      have e := h b1
      have hb' : ¬ b2 = b1 := fun e => hb e.symm
      rw [if_pos (rfl : b1 = b1), if_neg hb'] at e
      rcases hP with hP | hP
      · by_cases h1 : a1 = b1
        · rw [if_pos h1] at e
          by_cases h2 : a2 = b1
          · rw [if_pos h2] at e
            linarith
          · rw [if_neg h2] at e
            linarith
        · rw [if_neg h1] at e
          by_cases h2 : a2 = b1
          · rw [if_pos h2] at e
            linarith
          · rw [if_neg h2] at e
            linarith
      · rw [hP] at e
        by_cases h2 : a2 = b1
        · rw [if_pos h2, if_pos h2] at e
          linarith
        · rw [if_neg h2, if_neg h2] at e
          linarith
  by_cases hP : ω = 0 ∨ a1 = a2
  · exact Or.inl ⟨hP, hN hP⟩
  · push_neg at hP
    obtain ⟨hω, ha⟩ := hP
    right
    have e1 := h a1
    have e2 := h a2
    have ha' : ¬ a2 = a1 := fun e => ha e.symm
    rw [if_pos (rfl : a1 = a1), if_neg ha'] at e1
    rw [if_neg ha, if_pos (rfl : a2 = a2)] at e2
    by_cases h11 : b1 = a1
    · have h12 : ¬ b1 = a2 := fun e => ha (h11.symm.trans e)
      rw [if_pos h11] at e1
      rw [if_neg h12] at e2
      by_cases h21 : b2 = a1
      · rw [if_pos h21] at e1
        exact absurd (by linarith) hω
      · rw [if_neg h21] at e1
        by_cases h22 : b2 = a2
        · exact Or.inl ⟨hω, h11, h22, by linarith⟩
        · rw [if_neg h22] at e2
          exact absurd (by linarith) hω
    · rw [if_neg h11] at e1
      by_cases h21 : b2 = a1
      · rw [if_pos h21] at e1
        have h22 : ¬ b2 = a2 := fun e => ha (h21.symm.trans e)
        rw [if_neg h22] at e2
        by_cases h12 : b1 = a2
        · exact Or.inr ⟨hω, h12, h21, by linarith⟩
        · rw [if_neg h12] at e2
          exact absurd (by linarith) hω
      · rw [if_neg h21] at e1
        exact absurd (by linarith) hω

/-- **Both marginals of two crossing dipoles.** If `ω (δ_P1 - δ_P2) + ν (δ_N1 - δ_N2)` on `ℝ²`
(points `P_k = (a_k, c_k)`, `N_k = (b_k, d_k)`) has zero marginals and the segments `[P1, P2]`,
`[N1, N2]` meet, then the measure is zero: both dipoles vanish, or they cancel. -/
lemma marg2 {a1 a2 b1 b2 c1 c2 d1 d2 ω ν A B A' B' : ℝ}
    (hX : ∀ t : ℝ, (if a1 = t then ω else 0) + (if a2 = t then -ω else 0) +
      (if b1 = t then ν else 0) + (if b2 = t then -ν else 0) = 0)
    (hY : ∀ t : ℝ, (if c1 = t then ω else 0) + (if c2 = t then -ω else 0) +
      (if d1 = t then ν else 0) + (if d2 = t then -ν else 0) = 0)
    (hAB : A + B = 1) (hAB' : A' + B' = 1)
    (hx : A * a1 + B * a2 = A' * b1 + B' * b2) (hy : A * c1 + B * c2 = A' * d1 + B' * d2) :
    ((ω = 0 ∨ (a1 = a2 ∧ c1 = c2)) ∧ (ν = 0 ∨ (b1 = b2 ∧ d1 = d2))) ∨
      (b1 = a1 ∧ b2 = a2 ∧ d1 = c1 ∧ d2 = c2 ∧ ν = -ω) ∨
      (b1 = a2 ∧ b2 = a1 ∧ d1 = c2 ∧ d2 = c1 ∧ ν = ω) := by
  rcases marg1 hX with ⟨hXP, hXN⟩ | ⟨hω, e1, e2, e3⟩ | ⟨hω, e1, e2, e3⟩ <;>
    rcases marg1 hY with ⟨hYP, hYN⟩ | ⟨hω', f1, f2, f3⟩ | ⟨hω', f1, f2, f3⟩
  · left
    constructor
    · rcases hXP with h | h
      · exact Or.inl h
      · rcases hYP with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨h, h'⟩
    · rcases hXN with h | h
      · exact Or.inl h
      · rcases hYN with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨h, h'⟩
  · -- vertical dipoles on one line
    have hν : ν ≠ 0 := by rw [f3]; exact neg_ne_zero.2 hω'
    have ha : a1 = a2 := hXP.resolve_left hω'
    have hb : b1 = b2 := hXN.resolve_left hν
    rw [← ha, ← hb] at hx
    have hab : b1 = a1 := by linear_combination -hx + a1 * hAB - b1 * hAB'
    exact Or.inr (Or.inl ⟨hab, by rw [← hb, hab, ha], f1, f2, f3⟩)
  · have hν : ν ≠ 0 := by rw [f3]; exact hω'
    have ha : a1 = a2 := hXP.resolve_left hω'
    have hb : b1 = b2 := hXN.resolve_left hν
    rw [← ha, ← hb] at hx
    have hab : b1 = a1 := by linear_combination -hx + a1 * hAB - b1 * hAB'
    exact Or.inr (Or.inr ⟨by rw [hab, ha], by rw [← hb, hab], f1, f2, f3⟩)
  · have hν : ν ≠ 0 := by rw [e3]; exact neg_ne_zero.2 hω
    have hc : c1 = c2 := hYP.resolve_left hω
    have hd : d1 = d2 := hYN.resolve_left hν
    rw [← hc, ← hd] at hy
    have hcd : d1 = c1 := by linear_combination -hy + c1 * hAB - d1 * hAB'
    exact Or.inr (Or.inl ⟨e1, e2, hcd, by rw [← hd, hcd, hc], e3⟩)
  · exact Or.inr (Or.inl ⟨e1, e2, f1, f2, e3⟩)
  · exact absurd (by linarith) hω
  · have hν : ν ≠ 0 := by rw [e3]; exact hω
    have hc : c1 = c2 := hYP.resolve_left hω
    have hd : d1 = d2 := hYN.resolve_left hν
    rw [← hc, ← hd] at hy
    have hcd : d1 = c1 := by linear_combination -hy + c1 * hAB - d1 * hAB'
    exact Or.inr (Or.inr ⟨e1, e2, by rw [hcd, hc], by rw [← hd, hcd], e3⟩)
  · exact absurd (by linarith) hω
  · exact Or.inr (Or.inr ⟨e1, e2, f1, f2, e3⟩)

/-- Three vectors in a plane are dependent: a nonzero `c ∈ ℝ³` orthogonal to `a, b ∈ ℝ³`. -/
lemma dep2 (a1 a2 a3 b1 b2 b3 : ℝ) : ∃ c1 c2 c3 : ℝ, ¬ (c1 = 0 ∧ c2 = 0 ∧ c3 = 0) ∧
    c1 * a1 + c2 * a2 + c3 * a3 = 0 ∧ c1 * b1 + c2 * b2 + c3 * b3 = 0 := by
  by_cases hm : a1 * b2 - a2 * b1 = 0
  · by_cases ha : a1 = 0 ∧ a2 = 0
    · by_cases hb : b1 = 0 ∧ b2 = 0
      · refine ⟨1, 0, 0, fun h => one_ne_zero h.1, ?_, ?_⟩
        · rw [ha.1]
          ring
        · rw [hb.1]
          ring
      · refine ⟨b2, -b1, 0, ?_, ?_, ?_⟩
        · rintro ⟨h1, h2, -⟩
          exact hb ⟨by linarith, h1⟩
        · rw [ha.1, ha.2]
          ring
        · ring
    · refine ⟨a2, -a1, 0, ?_, ?_, ?_⟩
      · rintro ⟨h1, h2, -⟩
        exact ha ⟨by linarith, h1⟩
      · ring
      · linear_combination -hm
  · refine ⟨a2 * b3 - a3 * b2, a3 * b1 - a1 * b3, a1 * b2 - a2 * b1, ?_, by ring, by ring⟩
    rintro ⟨-, -, h⟩
    exact hm h

/-! ## Frame-pair bookkeeping -/

lemma ox_ne {p q r s o x : Fin 4} (hpq : p ≠ q) (hrs : r ≠ s)
    (hox : (o = p ∧ x = q) ∨ (o = q ∧ x = p) ∨ (o = r ∧ x = s) ∨ (o = s ∧ x = r)) : o ≠ x := by
  rcases hox with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact hpq
  · exact hpq.symm
  · exact hrs
  · exact hrs.symm

/-- The cross pair `{x, y}` in the orientation of `visible73`. -/
lemma ox_pair {nt : ZNet 4 7 3} {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {o x y y' : Fin 4}
    (hox : (o = p ∧ x = q) ∨ (o = q ∧ x = p) ∨ (o = r ∧ x = s) ∨ (o = s ∧ x = r))
    (hyy : y ≠ y') (hyo : y ≠ o) (hyx : y ≠ x) (hy'o : y' ≠ o) (hy'x : y' ≠ x)
    (hf : WipNormal73z2.C73.FreePair nt x y o y') :
    ∃ a b : Fin 4, (a = p ∨ a = q) ∧ (b = r ∨ b = s) ∧ a ≠ b ∧ a ≠ o ∧ a ≠ y' ∧ b ≠ o ∧
      b ≠ y' ∧ o ≠ y' ∧ WipNormal73z2.C73.FreePair nt a b o y' := by
  have hox' : o ≠ x := ox_ne hpq hrs hox
  have hcov := cover4 p q r s hpq hpr hps hqr hqs hrs y
  rcases hox with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hy : y = r ∨ y = s := by
      rcases hcov with h | h | h | h
      · exact absurd (h.trans h1.symm) hyo
      · exact absurd (h.trans h2.symm) hyx
      · exact Or.inl h
      · exact Or.inr h
    exact ⟨x, y, Or.inr h2, hy, hyx.symm, hox'.symm, hy'x.symm, hyo, hyy, hy'o.symm, hf⟩
  · have hy : y = r ∨ y = s := by
      rcases hcov with h | h | h | h
      · exact absurd (h.trans h2.symm) hyx
      · exact absurd (h.trans h1.symm) hyo
      · exact Or.inl h
      · exact Or.inr h
    exact ⟨x, y, Or.inl h2, hy, hyx.symm, hox'.symm, hy'x.symm, hyo, hyy, hy'o.symm, hf⟩
  · have hy : y = p ∨ y = q := by
      rcases hcov with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h.trans h1.symm) hyo
      · exact absurd (h.trans h2.symm) hyx
    exact ⟨y, x, hy, Or.inr h2, hyx, hyo, hyy, hox'.symm, hy'x.symm, hy'o.symm,
      freePair_swap12.1 hf⟩
  · have hy : y = p ∨ y = q := by
      rcases hcov with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h.trans h2.symm) hyx
      · exact absurd (h.trans h1.symm) hyo
    exact ⟨y, x, hy, Or.inl h2, hyx, hyo, hyy, hox'.symm, hy'x.symm, hy'o.symm,
      freePair_swap12.1 hf⟩

/-! ## Four rows -/

/-- `Ω_k` as a sum over the four nonzero-sum rows. -/
lemma omega_four {nt : ZNet 4 7 3} {k : Fin 3} {P1 P2 N1 N2 : Fin 7} (d12 : P1 ≠ P2)
    (d13 : P1 ≠ N1) (d14 : P1 ≠ N2) (d23 : P2 ≠ N1) (d24 : P2 ≠ N2) (d34 : N1 ≠ N2)
    (hoff : ∀ j, j ≠ P1 → j ≠ P2 → j ≠ N1 → j ≠ N2 → nt.s j = 0)
    (h1 : nt.s P1 ≠ 0) (h2 : nt.s P2 ≠ 0) (h3 : nt.s N1 ≠ 0) (h4 : nt.s N2 ≠ 0) (u : Point 4) :
    Omega nt k u = (if fhat nt P1 = u then nt.W k P1 * |nt.s P1| else 0) +
      (if fhat nt P2 = u then nt.W k P2 * |nt.s P2| else 0) +
      (if fhat nt N1 = u then nt.W k N1 * |nt.s N1| else 0) +
      (if fhat nt N2 = u then nt.W k N2 * |nt.s N2| else 0) := by
  have e : ∀ j, nt.s j ≠ 0 → nt.W k j * (if nt.s j ≠ 0 ∧ fhat nt j = u then |nt.s j| else 0) =
      (if fhat nt j = u then nt.W k j * |nt.s j| else 0) := by
    intro j hj
    by_cases hu : fhat nt j = u
    · rw [if_pos ⟨hj, hu⟩, if_pos hu]
    · rw [if_neg (fun h => hu h.2), if_neg hu, mul_zero]
  have h : Omega nt k u =
      nt.W k P1 * (if nt.s P1 ≠ 0 ∧ fhat nt P1 = u then |nt.s P1| else 0) +
      nt.W k P2 * (if nt.s P2 ≠ 0 ∧ fhat nt P2 = u then |nt.s P2| else 0) +
      nt.W k N1 * (if nt.s N1 ≠ 0 ∧ fhat nt N1 = u then |nt.s N1| else 0) +
      nt.W k N2 * (if nt.s N2 ≠ 0 ∧ fhat nt N2 = u then |nt.s N2| else 0) :=
    sum_four73 d12 d13 d14 d23 d24 d34 (fun j g1 g2 g3 g4 => by
      show nt.W k j * (if nt.s j ≠ 0 ∧ fhat nt j = u then |nt.s j| else 0) = 0
      rw [if_neg (fun h => h.1 (hoff j g1 g2 g3 g4)), mul_zero])
  rw [h, e P1 h1, e P2 h2, e N1 h3, e N2 h4]

/-- A fiber sum as a sum over the four nonzero-sum rows. -/
lemma marg_four {nt : ZNet 4 7 3} {k : Fin 3} {P1 P2 N1 N2 : Fin 7} (d12 : P1 ≠ P2)
    (d13 : P1 ≠ N1) (d14 : P1 ≠ N2) (d23 : P2 ≠ N1) (d24 : P2 ≠ N2) (d34 : N1 ≠ N2)
    (hoff : ∀ j, j ≠ P1 → j ≠ P2 → j ≠ N1 → j ≠ N2 → nt.s j = 0)
    (h1 : nt.s P1 ≠ 0) (h2 : nt.s P2 ≠ 0) (h3 : nt.s N1 ≠ 0) (h4 : nt.s N2 ≠ 0)
    (y : Fin 4) (t : ℝ) :
    ∑ j, (if nt.s j ≠ 0 ∧ fhat nt j y = t then nt.W k j * |nt.s j| else 0) =
      (if fhat nt P1 y = t then nt.W k P1 * |nt.s P1| else 0) +
      (if fhat nt P2 y = t then nt.W k P2 * |nt.s P2| else 0) +
      (if fhat nt N1 y = t then nt.W k N1 * |nt.s N1| else 0) +
      (if fhat nt N2 y = t then nt.W k N2 * |nt.s N2| else 0) := by
  have e : ∀ j, nt.s j ≠ 0 →
      (if nt.s j ≠ 0 ∧ fhat nt j y = t then nt.W k j * |nt.s j| else 0) =
      (if fhat nt j y = t then nt.W k j * |nt.s j| else 0) := by
    intro j hj
    by_cases hu : fhat nt j y = t
    · rw [if_pos ⟨hj, hu⟩, if_pos hu]
    · rw [if_neg (fun h => hu h.2), if_neg hu]
  have h : ∑ j, (if nt.s j ≠ 0 ∧ fhat nt j y = t then nt.W k j * |nt.s j| else 0) =
      (if nt.s P1 ≠ 0 ∧ fhat nt P1 y = t then nt.W k P1 * |nt.s P1| else 0) +
      (if nt.s P2 ≠ 0 ∧ fhat nt P2 y = t then nt.W k P2 * |nt.s P2| else 0) +
      (if nt.s N1 ≠ 0 ∧ fhat nt N1 y = t then nt.W k N1 * |nt.s N1| else 0) +
      (if nt.s N2 ≠ 0 ∧ fhat nt N2 y = t then nt.W k N2 * |nt.s N2| else 0) :=
    sum_four73 d12 d13 d14 d23 d24 d34 (fun j g1 g2 g3 g4 => by
      show (if nt.s j ≠ 0 ∧ fhat nt j y = t then nt.W k j * |nt.s j| else 0) = 0
      rw [if_neg (fun h => h.1 (hoff j g1 g2 g3 g4))])
  rw [h, e P1 h1, e P2 h2, e N1 h3, e N2 h4]

/-! ## The grid theorem -/

/-- **Grid** (step `a5b`). At `z = 3`, if every class has the same coordinate `κ < 0` at the
index `o` of a frame pair `{o, x}` and the cross pairs `(x, y1)`, `(x, y2)` are free, then
`Ω_c` vanishes on every class. -/
theorem grid73 (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3) {o x y1 y2 : Fin 4}
    (hox : (o = p ∧ x = q) ∨ (o = q ∧ x = p) ∨ (o = r ∧ x = s) ∨ (o = s ∧ x = r)) (hy : y1 ≠ y2 ∧ y1 ≠ o ∧ y1 ≠ x ∧ y2 ≠ o ∧ y2 ≠ x)
    {κ : ℝ} (hκ : κ < 0) (hcom : ∀ j, net.val.toZ.s j ≠ 0 → fhat net.val.toZ j o = κ)
    (hf1 : WipNormal73z2.C73.FreePair net.val.toZ x y1 o y2) (hf2 : WipNormal73z2.C73.FreePair net.val.toZ x y2 o y1) : CorrZero73 net c := by
  obtain ⟨hy12, hy1o, hy1x, hy2o, hy2x⟩ := hy
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, hTc, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  have hox' : o ≠ x := ox_ne hpq hrs hox
  -- the fiber sums along `y'` (classes all have `o`-coordinate `κ`)
  have marg : ∀ y y' : Fin 4, y ≠ y' → y ≠ o → y ≠ x → y' ≠ o → y' ≠ x →
      WipNormal73z2.C73.FreePair net.val.toZ x y o y' → ∀ t : ℝ,
      ∑ j, (if net.val.toZ.s j ≠ 0 ∧ fhat net.val.toZ j y' = t then
        net.val.toZ.W c j * |net.val.toZ.s j| else 0) = 0 := by
    intro y y' hyy hyo hyx hy'o hy'x hf t
    obtain ⟨a, b, ha, hb, hab, hao, hay, hbo, hby, hoy, hfab⟩ :=
      ox_pair hpq hpr hps hqr hqs hrs hox hyy hyo hyx hy'o hy'x hf
    obtain ⟨v, hvo, hvy⟩ : ∃ v : Point 4, v o = κ ∧ v y' = t :=
      ⟨fun i => if i = o then κ else t, if_pos rfl, if_neg hy'o⟩
    have hv := visible73 hR hnp ha hb hab hao hay hbo hby hoy hfab v (by rw [hvo]; exact hκ)
    classical
    rw [Finset.sum_filter] at hv
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hv
    have e : InFib net.val.toZ v o y' j ↔
        (net.val.toZ.s j ≠ 0 ∧ fhat net.val.toZ j y' = t) := by
      unfold InFib
      rw [hvo, hvy]
      constructor
      · rintro ⟨h1, -, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨h1, hcom j h1, h3⟩
    by_cases h : net.val.toZ.s j ≠ 0 ∧ fhat net.val.toZ j y' = t
    · rw [if_pos h, if_pos (e.2 h)]
    · rw [if_neg h, if_neg (fun h' => h (e.1 h'))]
  have mY := marg y1 y2 hy12 hy1o hy1x hy2o hy2x hf1
  have mX := marg y2 y1 hy12.symm hy2o hy2x hy1o hy1x hf2
  have htot := total_of_marg mX
  -- the four nonzero-sum rows
  obtain ⟨P1, P2, N1, N2, hP12, hN12, sP1, sP2, sN1, sN2, hcov, qq, hqp, hqn⟩ :=
    z3_crossing net hz
  have d13 : P1 ≠ N1 := fun e => by rw [e] at sP1; linarith
  have d14 : P1 ≠ N2 := fun e => by rw [e] at sP1; linarith
  have d23 : P2 ≠ N1 := fun e => by rw [e] at sP2; linarith
  have d24 : P2 ≠ N2 := fun e => by rw [e] at sP2; linarith
  have hoff : ∀ j, j ≠ P1 → j ≠ P2 → j ≠ N1 → j ≠ N2 → net.val.toZ.s j = 0 := by
    intro j h1 h2 h3 h4
    by_contra hs
    rcases hcov j hs with e | e | e | e
    · exact h1 e
    · exact h2 e
    · exact h3 e
    · exact h4 e
  -- `τ_c = ω_P1 + ω_P2`
  have hT : net.val.toZ.W c P1 * |net.val.toZ.s P1| + net.val.toZ.W c P2 * |net.val.toZ.s P2| =
      0 := by
    have e : net.val.toZ.Tp c =
        net.val.toZ.W c P1 * pick (net.val.toZ.s P1) (net.val.toZ.s P1) 0 +
        net.val.toZ.W c P2 * pick (net.val.toZ.s P2) (net.val.toZ.s P2) 0 +
        net.val.toZ.W c N1 * pick (net.val.toZ.s N1) (net.val.toZ.s N1) 0 +
        net.val.toZ.W c N2 * pick (net.val.toZ.s N2) (net.val.toZ.s N2) 0 :=
      sum_four73 hP12 d13 d14 d23 d24 hN12 (fun j h1 h2 h3 h4 => by
        show net.val.toZ.W c j * pick (net.val.toZ.s j) (net.val.toZ.s j) 0 = 0
        rw [pick_zero (hoff j h1 h2 h3 h4), mul_zero])
    rw [pick_pos sP1, pick_pos sP2, pick_neg sN1, pick_neg sN2, hTc] at e
    rw [abs_of_pos sP1, abs_of_pos sP2]
    linarith
  -- total weight zero
  have hT2 : net.val.toZ.W c P1 * |net.val.toZ.s P1| + net.val.toZ.W c P2 * |net.val.toZ.s P2| +
      net.val.toZ.W c N1 * |net.val.toZ.s N1| + net.val.toZ.W c N2 * |net.val.toZ.s N2| = 0 := by
    have e : (∑ j, (if net.val.toZ.s j ≠ 0 then net.val.toZ.W c j * |net.val.toZ.s j| else 0)) =
        (if net.val.toZ.s P1 ≠ 0 then net.val.toZ.W c P1 * |net.val.toZ.s P1| else 0) +
        (if net.val.toZ.s P2 ≠ 0 then net.val.toZ.W c P2 * |net.val.toZ.s P2| else 0) +
        (if net.val.toZ.s N1 ≠ 0 then net.val.toZ.W c N1 * |net.val.toZ.s N1| else 0) +
        (if net.val.toZ.s N2 ≠ 0 then net.val.toZ.W c N2 * |net.val.toZ.s N2| else 0) :=
      sum_four73 hP12 d13 d14 d23 d24 hN12 (fun j h1 h2 h3 h4 => by
        show (if net.val.toZ.s j ≠ 0 then net.val.toZ.W c j * |net.val.toZ.s j| else 0) = 0
        rw [if_neg (fun h => h (hoff j h1 h2 h3 h4))])
    rw [if_pos sP1.ne', if_pos sP2.ne', if_pos sN1.ne, if_pos sN2.ne, htot] at e
    linarith
  have hP2 : net.val.toZ.W c P2 * |net.val.toZ.s P2| =
      -(net.val.toZ.W c P1 * |net.val.toZ.s P1|) := by linarith
  have hN2 : net.val.toZ.W c N2 * |net.val.toZ.s N2| =
      -(net.val.toZ.W c N1 * |net.val.toZ.s N1|) := by linarith
  have MF := marg_four (k := c) hP12 d13 d14 d23 d24 hN12 hoff sP1.ne' sP2.ne' sN1.ne sN2.ne
  have hX := fun t => (MF y1 t).symm.trans (mX t)
  have hY := fun t => (MF y2 t).symm.trans (mY t)
  simp only [hP2, hN2] at hX hY
  -- the crossing point
  obtain ⟨A, B, -, -, hAB, hq⟩ := hqp
  obtain ⟨A', B', -, -, hAB', hq'⟩ := hqn
  have hqq := hq.trans hq'.symm
  have hx : A * fhat net.val.toZ P1 y1 + B * fhat net.val.toZ P2 y1 =
      A' * fhat net.val.toZ N1 y1 + B' * fhat net.val.toZ N2 y1 := congrFun hqq y1
  have hyy : A * fhat net.val.toZ P1 y2 + B * fhat net.val.toZ P2 y2 =
      A' * fhat net.val.toZ N1 y2 + B' * fhat net.val.toZ N2 y2 := congrFun hqq y2
  have H := marg2 hX hY hAB hAB' hx hyy
  -- equal coordinates at `y1`, `y2` mean equal classes
  have peq : ∀ j k, net.val.toZ.s j ≠ 0 → net.val.toZ.s k ≠ 0 →
      fhat net.val.toZ j y1 = fhat net.val.toZ k y1 → fhat net.val.toZ j y2 = fhat net.val.toZ k y2 →
      fhat net.val.toZ j = fhat net.val.toZ k := by
    intro j k hj hk e1 e2
    refine pt_eq3 hox' hy1o.symm hy2o.symm hy1x.symm hy2x.symm hy12 ?_ ?_ e1 e2
    · rw [sum_fhat _ j hj, sum_fhat _ k hk]
    · rw [hcom j hj, hcom k hk]
  intro j0 _hs0
  rw [omega_four hP12 d13 d14 d23 d24 hN12 hoff sP1.ne' sP2.ne' sN1.ne sN2.ne, hP2, hN2]
  rcases H with ⟨hPd, hNd⟩ | ⟨e1, e2, e3, e4, e5⟩ | ⟨e1, e2, e3, e4, e5⟩
  · have hP0 : (if fhat net.val.toZ P1 = fhat net.val.toZ j0 then
          net.val.toZ.W c P1 * |net.val.toZ.s P1| else 0) +
        (if fhat net.val.toZ P2 = fhat net.val.toZ j0 then
          -(net.val.toZ.W c P1 * |net.val.toZ.s P1|) else 0) = 0 := by
      rcases hPd with h | ⟨h1, h2⟩
      · rw [h]
        split_ifs <;> ring
      · rw [peq P1 P2 sP1.ne' sP2.ne' h1 h2]
        split_ifs <;> ring
    have hN0 : (if fhat net.val.toZ N1 = fhat net.val.toZ j0 then
          net.val.toZ.W c N1 * |net.val.toZ.s N1| else 0) +
        (if fhat net.val.toZ N2 = fhat net.val.toZ j0 then
          -(net.val.toZ.W c N1 * |net.val.toZ.s N1|) else 0) = 0 := by
      rcases hNd with h | ⟨h1, h2⟩
      · rw [h]
        split_ifs <;> ring
      · rw [peq N1 N2 sN1.ne sN2.ne h1 h2]
        split_ifs <;> ring
    linarith
  · rw [peq N1 P1 sN1.ne sP1.ne' e1 e3, peq N2 P2 sN2.ne sP2.ne' e2 e4, e5]
    split_ifs <;> ring
  · rw [peq N1 P2 sN1.ne sP2.ne' e1 e3, peq N2 P1 sN2.ne sP1.ne' e2 e4, e5]
    split_ifs <;> ring

/-! ## All classes lie in a plane -/

/-- At `z = 3` all classes lie in the plane through the crossing point spanned by
`u_P1 - u_P2` and `u_N1 - u_N2`. -/
theorem z3_plane (net : ExactFiber 4 7 3)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3) :
    ∃ q D1 D2 : Point 4, ∀ j, net.val.toZ.s j ≠ 0 →
      ∃ a b : ℝ, ∀ i, fhat net.val.toZ j i = q i + a * D1 i + b * D2 i := by
  obtain ⟨p1, p2, n1, n2, -, -, -, -, -, -, hcov, q, hqp, hqn⟩ := z3_crossing net hz
  obtain ⟨A, B, -, -, hAB, hq⟩ := hqp
  obtain ⟨A', B', -, -, hAB', hq'⟩ := hqn
  have hqi : ∀ i, q i = A * fhat net.val.toZ p1 i + B * fhat net.val.toZ p2 i :=
    fun i => (congrFun hq i).symm
  have hqi' : ∀ i, q i = A' * fhat net.val.toZ n1 i + B' * fhat net.val.toZ n2 i :=
    fun i => (congrFun hq' i).symm
  refine ⟨q, fhat net.val.toZ p1 - fhat net.val.toZ p2, fhat net.val.toZ n1 - fhat net.val.toZ n2,
    fun j hj => ?_⟩
  rcases hcov j hj with h | h | h | h <;> rw [h]
  · refine ⟨B, 0, fun i => ?_⟩
    simp only [Pi.sub_apply]
    rw [hqi i]
    linear_combination (-fhat net.val.toZ p1 i) * hAB
  · refine ⟨-A, 0, fun i => ?_⟩
    simp only [Pi.sub_apply]
    rw [hqi i]
    linear_combination (-fhat net.val.toZ p2 i) * hAB
  · refine ⟨0, B', fun i => ?_⟩
    simp only [Pi.sub_apply]
    rw [hqi' i]
    linear_combination (-fhat net.val.toZ n1 i) * hAB'
  · refine ⟨0, -A', fun i => ?_⟩
    simp only [Pi.sub_apply]
    rw [hqi' i]
    linear_combination (-fhat net.val.toZ n2 i) * hAB'

/-- At `z = 3` any three class differences are linearly dependent. -/
theorem z3_dep (net : ExactFiber 4 7 3)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3) :
    ∀ j0 j1 j2 j3 : Fin 7, net.val.toZ.s j0 ≠ 0 → net.val.toZ.s j1 ≠ 0 →
      net.val.toZ.s j2 ≠ 0 → net.val.toZ.s j3 ≠ 0 →
      ∃ c1 c2 c3 : ℝ, ¬ (c1 = 0 ∧ c2 = 0 ∧ c3 = 0) ∧ ∀ i,
        c1 * (fhat net.val.toZ j1 i - fhat net.val.toZ j0 i) +
          c2 * (fhat net.val.toZ j2 i - fhat net.val.toZ j0 i) +
          c3 * (fhat net.val.toZ j3 i - fhat net.val.toZ j0 i) = 0 := by
  obtain ⟨q, D1, D2, hpl⟩ := z3_plane net hz
  intro j0 j1 j2 j3 h0 h1 h2 h3
  obtain ⟨a0, b0, e0⟩ := hpl j0 h0
  obtain ⟨a1, b1, e1⟩ := hpl j1 h1
  obtain ⟨a2, b2, e2⟩ := hpl j2 h2
  obtain ⟨a3, b3, e3⟩ := hpl j3 h3
  obtain ⟨c1, c2, c3, hc, ha, hb⟩ :=
    dep2 (a1 - a0) (a2 - a0) (a3 - a0) (b1 - b0) (b2 - b0) (b3 - b0)
  refine ⟨c1, c2, c3, hc, fun i => ?_⟩
  rw [e0 i, e1 i, e2 i, e3 i]
  linear_combination (D1 i) * ha + (D2 i) * hb

/-! ## Links and the shared coordinate -/

/-- **Link** (contrapositive of `visible_kill`). -/
lemma link73 {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    {a b c' d' : Fin 4} (ha : a = p ∨ a = q) (hb : b = r ∨ b = s) (hab : a ≠ b) (hac : a ≠ c')
    (had : a ≠ d') (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (hfree : WipNormal73z2.C73.FreePair net.val.toZ a b c' d') {j0 : Fin 7}
    (hs0 : net.val.toZ.s j0 ≠ 0) (hΩ : Omega net.val.toZ c (fhat net.val.toZ j0) ≠ 0)
    (hv : fhat net.val.toZ j0 c' < 0 ∨ fhat net.val.toZ j0 d' < 0) :
    ∃ j, net.val.toZ.s j ≠ 0 ∧ fhat net.val.toZ j c' = fhat net.val.toZ j0 c' ∧
      fhat net.val.toZ j d' = fhat net.val.toZ j0 d' ∧ fhat net.val.toZ j ≠ fhat net.val.toZ j0 := by
  by_contra hno
  push_neg at hno
  exact hΩ (visible_kill hR hnp ha hb hab hac had hbc hbd hcd hfree hs0 hv hno)

/-- **Shared coordinate.** If `v = u_j0` has partners along `(x, y1)` and `(x, y2)` (agreeing
with `v` at `o, y2`, resp. `o, y1`), then every class has the coordinate `v_o`. -/
lemma share73 {nt : ZNet 4 7 3}
    (hdep : ∀ j0 j1 j2 j3 : Fin 7, nt.s j0 ≠ 0 → nt.s j1 ≠ 0 → nt.s j2 ≠ 0 → nt.s j3 ≠ 0 →
      ∃ c1 c2 c3 : ℝ, ¬ (c1 = 0 ∧ c2 = 0 ∧ c3 = 0) ∧ ∀ i,
        c1 * (fhat nt j1 i - fhat nt j0 i) + c2 * (fhat nt j2 i - fhat nt j0 i) +
          c3 * (fhat nt j3 i - fhat nt j0 i) = 0)
    {o x y1 y2 : Fin 4} (hox : o ≠ x) (hoy1 : o ≠ y1) (hoy2 : o ≠ y2) (hxy1 : x ≠ y1)
    (hxy2 : x ≠ y2) (hy12 : y1 ≠ y2) {j0 j1 j2 : Fin 7} (hs0 : nt.s j0 ≠ 0) (hs1 : nt.s j1 ≠ 0)
    (hs2 : nt.s j2 ≠ 0)
    (h1o : fhat nt j1 o = fhat nt j0 o) (h1y : fhat nt j1 y2 = fhat nt j0 y2)
    (h1 : fhat nt j1 ≠ fhat nt j0)
    (h2o : fhat nt j2 o = fhat nt j0 o) (h2y : fhat nt j2 y1 = fhat nt j0 y1)
    (h2 : fhat nt j2 ≠ fhat nt j0) :
    ∀ j, nt.s j ≠ 0 → fhat nt j o = fhat nt j0 o := by
  have hsum : ∀ j k, nt.s j ≠ 0 → nt.s k ≠ 0 → ∑ i, fhat nt j i = ∑ i, fhat nt k i := by
    intro j k hj hk
    rw [sum_fhat nt j hj, sum_fhat nt k hk]
  have k1 : fhat nt j1 y1 ≠ fhat nt j0 y1 := fun e =>
    h1 (pt_eq3 hox hoy1 hoy2 hxy1 hxy2 hy12 (hsum j1 j0 hs1 hs0) h1o e h1y)
  have k2 : fhat nt j2 y2 ≠ fhat nt j0 y2 := fun e =>
    h2 (pt_eq3 hox hoy1 hoy2 hxy1 hxy2 hy12 (hsum j2 j0 hs2 hs0) h2o h2y e)
  intro j hs
  obtain ⟨c1, c2, c3, hc, hcomb⟩ := hdep j0 j1 j2 j hs0 hs1 hs2 hs
  have eo := hcomb o
  have e1 := hcomb y1
  have e2 := hcomb y2
  simp only [h1o, h2o, sub_self, mul_zero, zero_add] at eo
  simp only [h2y, sub_self, mul_zero, add_zero] at e1
  simp only [h1y, sub_self, mul_zero, zero_add] at e2
  by_cases hc3 : c3 = 0
  · exfalso
    simp only [hc3, zero_mul, add_zero] at e1 e2
    have hc1 : c1 = 0 := (mul_eq_zero.1 e1).resolve_right (sub_ne_zero.2 k1)
    have hc2 : c2 = 0 := (mul_eq_zero.1 e2).resolve_right (sub_ne_zero.2 k2)
    exact hc ⟨hc1, hc2, hc3⟩
  · exact sub_eq_zero.1 ((mul_eq_zero.1 eo).resolve_left hc3)

/-- **Two links close.** At `z = 3`, if `u_j0` is negative at the index `o` of a frame pair
`{o, x}` and the cross pairs `(x, y1)`, `(x, y2)` are free, then `Ω_c(u_j0) = 0`. -/
theorem corr_of_links (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3) {o x y1 y2 : Fin 4}
    (hox : (o = p ∧ x = q) ∨ (o = q ∧ x = p) ∨ (o = r ∧ x = s) ∨ (o = s ∧ x = r))
    (hy : y1 ≠ y2 ∧ y1 ≠ o ∧ y1 ≠ x ∧ y2 ≠ o ∧ y2 ≠ x)
    (hf1 : WipNormal73z2.C73.FreePair net.val.toZ x y1 o y2)
    (hf2 : WipNormal73z2.C73.FreePair net.val.toZ x y2 o y1) {j0 : Fin 7}
    (hs0 : net.val.toZ.s j0 ≠ 0) (hneg : fhat net.val.toZ j0 o < 0) :
    Omega net.val.toZ c (fhat net.val.toZ j0) = 0 := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  have hy' := hy
  obtain ⟨hy12, hy1o, hy1x, hy2o, hy2x⟩ := hy'
  have hox' : o ≠ x := ox_ne hpq hrs hox
  by_contra hΩ
  obtain ⟨a, b, ha, hb, hab, hao, hay, hbo, hby, hoy, hfab⟩ :=
    ox_pair hpq hpr hps hqr hqs hrs hox hy12 hy1o hy1x hy2o hy2x hf1
  obtain ⟨j1, hs1, h1o, h1y, h1⟩ :=
    link73 hR hnp ha hb hab hao hay hbo hby hoy hfab hs0 hΩ (Or.inl hneg)
  obtain ⟨a', b', ha', hb', hab', hao', hay', hbo', hby', hoy', hfab'⟩ :=
    ox_pair hpq hpr hps hqr hqs hrs hox hy12.symm hy2o hy2x hy1o hy1x hf2
  obtain ⟨j2, hs2, h2o, h2y, h2⟩ :=
    link73 hR hnp ha' hb' hab' hao' hay' hbo' hby' hoy' hfab' hs0 hΩ (Or.inl hneg)
  have hshare := share73 (z3_dep net hz) hox' hy1o.symm hy2o.symm hy1x.symm hy2x.symm hy12
    hs0 hs1 hs2 h1o h1y h1 h2o h2y h2
  exact hΩ (grid73 net hR hnp hz hox hy hneg hshare hf1 hf2 j0 hs0)

/-! ## The step theorems -/

/-- **No root** (step `a5b`). At `z = 3` with all four cross pairs free, `Ω_c` vanishes on every
class. -/
theorem z3_noroot (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3)
    (hfree : WipNormal73z2.C73.FreePair net.val.toZ p r q s ∧ WipNormal73z2.C73.FreePair net.val.toZ p s q r ∧ WipNormal73z2.C73.FreePair net.val.toZ q r p s ∧ WipNormal73z2.C73.FreePair net.val.toZ q s p r) : CorrZero73 net c := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  obtain ⟨f1, f2, f3, f4⟩ := hfree
  intro j0 hs0
  obtain ⟨i, hi⟩ : ∃ i, fhat net.val.toZ j0 i < 0 := by
    by_contra hno
    push_neg at hno
    have h1 := sum_fhat net.val.toZ j0 hs0
    have h2 : 0 ≤ ∑ i, fhat net.val.toZ j0 i := Finset.sum_nonneg fun i _ => hno i
    linarith
  rcases cover4 p q r s hpq hpr hps hqr hqs hrs i with h | h | h | h <;> rw [h] at hi
  · exact corr_of_links net hR hnp hz (Or.inl ⟨rfl, rfl⟩)
      ⟨hrs, hpr.symm, hqr.symm, hps.symm, hqs.symm⟩ f3 f4 hs0 hi
  · exact corr_of_links net hR hnp hz (Or.inr (Or.inl ⟨rfl, rfl⟩))
      ⟨hrs, hqr.symm, hpr.symm, hqs.symm, hps.symm⟩ f1 f2 hs0 hi
  · exact corr_of_links net hR hnp hz (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      ⟨hpq, hpr, hps, hqr, hqs⟩ (freePair_swap34.1 (freePair_swap12.1 f2))
      (freePair_swap34.1 (freePair_swap12.1 f4)) hs0 hi
  · exact corr_of_links net hR hnp hz (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      ⟨hpq, hps, hpr, hqs, hqr⟩ (freePair_swap34.1 (freePair_swap12.1 f1))
      (freePair_swap34.1 (freePair_swap12.1 f3)) hs0 hi

/-- **One root** (step `a5b`). At `z = 3` with the root `(p, r)`, every class with `Ω_c ≠ 0`
is nonnegative at `p` and at `r`. -/
theorem z3_root_reduce (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 3) (hroot : ¬ WipNormal73z2.C73.FreePair net.val.toZ p r q s) :
    ∀ j, net.val.toZ.s j ≠ 0 → Omega net.val.toZ c (fhat net.val.toZ j) ≠ 0 → 0 ≤ fhat net.val.toZ j p ∧ 0 ≤ fhat net.val.toZ j r := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR'
  obtain ⟨f2, f3, f4⟩ := roots_z3 hR hnp hz hroot
  intro j hs hΩ
  by_contra hneg
  rw [not_and_or, not_le, not_le] at hneg
  rcases hneg with h | h
  · exact hΩ (corr_of_links net hR hnp hz (Or.inl ⟨rfl, rfl⟩)
      ⟨hrs, hpr.symm, hqr.symm, hps.symm, hqs.symm⟩ f3 f4 hs h)
  · exact hΩ (corr_of_links net hR hnp hz (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      ⟨hpq, hpr, hps, hqr, hqs⟩ (freePair_swap34.1 (freePair_swap12.1 f2))
      (freePair_swap34.1 (freePair_swap12.1 f4)) hs h)

end MaxCaterpillar.Fiber.WipRelay73

#print axioms MaxCaterpillar.Fiber.WipRelay73.grid73
#print axioms MaxCaterpillar.Fiber.WipRelay73.z3_noroot
#print axioms MaxCaterpillar.Fiber.WipRelay73.z3_root_reduce
