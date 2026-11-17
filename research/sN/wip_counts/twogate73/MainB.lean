import research.sN.wip_counts.twogate73.C2Main
import research.sN.wip_counts.z5.OG2

/-! # twogate73 / MainB: the main case `|κ| = 1` with `m` in frame-hinge form is impossible

Step `b2_cases`, case lemma. `MainCase` (`C2Main.lean`) splits its branch `|κ| = 1` into
(a) `Gp_m ≠ 0` at a generic point of a free cross wall, and
(b) `|d_m| Gp_m = Expn 0 γ'` with `γ' = 0` at the vertices of every free cross wall.
`mainB_false`: branch (b) contradicts the genuine two-gate end (`Gp_m` of both signs).

Tool (`Gp_even`): the far field `Gp_k` of any bias-free network is a linear function plus a
sum of hinges `σ(a·x)`, so `Gp_k(x) - Gp_k(-x)` is linear and the second difference
`Gp_k(y+w) + Gp_k(y-w) - 2 Gp_k(y)` is the same at `y` and at `-y`. Taking this difference of
the `+∞` identity `max = d_n Gp_n + d_m σ(Gp_m) + d_c σ(Gp_c)` at `y` and at `-y` eliminates
the always-active neuron `n`, whose hinges are unknown.

Hand proof of (b). At a free wall `(c',d',a',b')` the vertex conditions leave
`|d_m| Gp_m = g₁ σ(x_c' - x_a') + g₂ σ(x_d' - x_b')` and
`d_c Gp_c = κ (max(x_c',x_a') - max(x_d',x_b')) + h₁ σ(x_c' - x_a') + h₂ σ(x_d' - x_b')`;
`Gp_m` of both signs forces `g₁ g₂ < 0`. At `y = (x_c', x_a', x_d', x_b') =
(|g₂|, 0, T + |g₁|, T)` (`T` large) and `w = δ e_c'`, the function `σ(Gp_m)` has second
difference `|g₁| δ / |d_m|` at `y` (its zero set `g₁ u + g₂ v = 0` passes through `y`) and `0` at
`-y` (where `Gp_m ≡ 0`), while `max` and `σ(Gp_c)` are affine near `y` and near `-y`
(`core_B`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)

variable {N h₁ h₂ : ℕ}

/-! ## Even second differences of far fields -/

lemma pick_even (s a b : ℝ) :
    pick s (a + b) (relu (a + b)) + pick s (a - b) (relu (a - b)) - 2 * pick s a (relu a) =
      pick s (-a + b) (relu (-a + b)) + pick s (-a - b) (relu (-a - b)) -
        2 * pick s (-a) (relu (-a)) := by
  have e1 := relu_sub_relu_neg (a + b)
  have e2 := relu_sub_relu_neg (a - b)
  have e3 := relu_sub_relu_neg a
  have n1 : -(a + b) = -a - b := by ring
  have n2 : -(a - b) = -a + b := by ring
  rw [n1] at e1
  rw [n2] at e2
  unfold pick
  split_ifs <;> linarith

lemma sum_second (f g k : Fin h₁ → ℝ) :
    (∑ j, f j) + (∑ j, g j) - 2 * (∑ j, k j) = ∑ j, (f j + g j - 2 * k j) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-- **Even second differences.** The second difference of a far field `Gp_k` is the same at
`y` and at `-y` (its odd part is linear). -/
theorem Gp_even (nt : ZNet N h₁ h₂) (k : Fin h₂) (y w : Point N) :
    nt.Gp k (y + w) + nt.Gp k (y - w) - 2 * nt.Gp k y =
      nt.Gp k (-y + w) + nt.Gp k (-y - w) - 2 * nt.Gp k (-y) := by
  unfold ZNet.Gp
  simp only [lin_add_right, lin_sub_right, lin_neg_right]
  rw [sum_second, sum_second]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := pick_even (nt.s j) (lin (nt.A j) y) (lin (nt.A j) w)
  linear_combination nt.W k j * h

/-! ## Elementary facts -/

lemma relu_add_relu_neg' (t : ℝ) : relu t + relu (-t) = |t| := by
  rcases le_total 0 t with h | h
  · rw [relu_of_nonneg h, relu_of_nonpos (by linarith), abs_of_nonneg h]
    ring
  · rw [relu_of_nonpos h, relu_of_nonneg (by linarith), abs_of_nonpos h]
    ring

lemma relu2_zero (P e : ℝ) (h : |e| < |P|) : relu (P + e) + relu (P - e) - 2 * relu P = 0 := by
  rcases lt_or_le 0 P with hP | hP
  · rw [abs_of_pos hP] at h
    have h1 := (abs_lt.1 h).1
    have h2 := (abs_lt.1 h).2
    rw [relu_of_nonneg (by linarith), relu_of_nonneg (by linarith), relu_of_nonneg hP.le]
    ring
  · rw [abs_of_nonpos hP] at h
    have h1 := (abs_lt.1 h).1
    have h2 := (abs_lt.1 h).2
    rw [relu_of_nonpos (by linarith), relu_of_nonpos (by linarith), relu_of_nonpos hP]
    ring

/-- The point with coordinates `α, β, γ, ε` at `c', a', d', b'`. -/
noncomputable def pt4 (c' a' d' : Fin 4) (α β γ ε : ℝ) : Point 4 :=
  fun i => if i = c' then α else if i = a' then β else if i = d' then γ else ε

/-! ## The core computation -/

/-- **Core of branch (b).** Abstract form: an identity
`max = d_n G_n + d_m σ(G_m) + d_c σ(G_c)` with `G_n` of even second differences,
`-d_m G_m = g₁ σ(x_c' - x_a') + g₂ σ(x_d' - x_b')` with `g₁ g₂ < 0`, and
`d_c G_c = κ (max(x_c',x_a') - max(x_d',x_b')) + h₁ σ(x_c' - x_a') + h₂ σ(x_d' - x_b')`
with `κ ≠ 0` is impossible. -/
theorem core_B {c' a' d' b' : Fin 4} (hca : c' ≠ a') (hcd : c' ≠ d') (hcb : c' ≠ b')
    (had : a' ≠ d') (hab : a' ≠ b') (hdb : d' ≠ b')
    (Gn Gm Gc : Point 4 → ℝ) (dn dm dc κ g1 g2 h1 h2 : ℝ)
    (hdm : dm < 0) (hdc : 0 < dc) (hκ : κ ≠ 0) (hg : g1 * g2 < 0)
    (hid : ∀ x : Point 4, max (max (x c') (x a')) (max (x d') (x b')) =
      dn * Gn x + dm * relu (Gm x) + dc * relu (Gc x))
    (hev : ∀ y w : Point 4,
      Gn (y + w) + Gn (y - w) - 2 * Gn y = Gn (-y + w) + Gn (-y - w) - 2 * Gn (-y))
    (hm : ∀ x : Point 4, -dm * Gm x = g1 * relu (x c' - x a') + g2 * relu (x d' - x b'))
    (hc : ∀ x : Point 4, dc * Gc x = κ * (max (x c') (x a') - max (x d') (x b')) +
      h1 * relu (x c' - x a') + h2 * relu (x d' - x b')) : False := by
  -- the identity with explicit gates
  have hid' : ∀ x : Point 4, max (max (x c') (x a')) (max (x d') (x b')) =
      dn * Gn x - relu (g1 * relu (x c' - x a') + g2 * relu (x d' - x b')) +
        relu (κ * (max (x c') (x a') - max (x d') (x b')) + h1 * relu (x c' - x a') +
          h2 * relu (x d' - x b')) := by
    intro x
    rw [hid x, ← hm x, ← hc x, relu_mul_pos (neg_pos.2 hdm), relu_mul_pos hdc]
    ring
  -- parameters
  have hg1 : g1 ≠ 0 := fun h => by rw [h, zero_mul] at hg; exact lt_irrefl _ hg
  have hg2 : g2 ≠ 0 := fun h => by rw [h, mul_zero] at hg; exact lt_irrefl _ hg
  obtain ⟨G1, hG1⟩ : ∃ G1, G1 = |g1| := ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ G2, G2 = |g2| := ⟨_, rfl⟩
  have hG1p : 0 < G1 := by rw [hG1]; exact abs_pos.2 hg1
  have hG2p : 0 < G2 := by rw [hG2]; exact abs_pos.2 hg2
  have hcancel : g1 * G2 + g2 * G1 = 0 := by
    rcases lt_or_gt_of_ne hg1 with h | h
    · have h' : 0 < g2 := by
        by_contra hn
        push_neg at hn
        nlinarith
      rw [hG1, hG2, abs_of_neg h, abs_of_pos h']
      ring
    · have h' : g2 < 0 := by
        by_contra hn
        push_neg at hn
        nlinarith
      rw [hG1, hG2, abs_of_pos h, abs_of_neg h']
      ring
  obtain ⟨K, hK⟩ : ∃ K, K = |κ| := ⟨_, rfl⟩
  have hKp : 0 < K := by rw [hK]; exact abs_pos.2 hκ
  obtain ⟨H, hH⟩ : ∃ H, H = 1 + |h1| * G2 + |h2| * G1 := ⟨_, rfl⟩
  have hHp : 1 ≤ H := by
    rw [hH]
    have := mul_nonneg (abs_nonneg h1) hG2p.le
    have := mul_nonneg (abs_nonneg h2) hG1p.le
    linarith
  obtain ⟨T, hT⟩ : ∃ T, T = G1 + G2 + H / K := ⟨_, rfl⟩
  have hHK : 0 < H / K := div_pos (by linarith) hKp
  have hTK : K * (T - G1 - G2) = H := by
    rw [hT, show G1 + G2 + H / K - G1 - G2 = H / K by ring]
    exact mul_div_cancel' H hKp.ne'
  have hL : 0 < K + |h1| + 1 := by have := abs_nonneg h1; linarith
  obtain ⟨μ0, hμ0⟩ : ∃ μ0, μ0 = min G2 (1 / (K + |h1| + 1)) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = μ0 / 2 := ⟨_, rfl⟩
  have hμp : 0 < μ0 := by rw [hμ0]; exact lt_min hG2p (one_div_pos.2 hL)
  have hδp : 0 < δ := by rw [hδ]; exact half_pos hμp
  have hδG : δ < G2 := by
    have : μ0 ≤ G2 := by rw [hμ0]; exact min_le_left _ _
    rw [hδ]
    linarith
  have hδL : (K + |h1| + 1) * δ ≤ 1 / 2 := by
    have h1' : μ0 ≤ 1 / (K + |h1| + 1) := by rw [hμ0]; exact min_le_right _ _
    have h2' : (K + |h1| + 1) * μ0 ≤ 1 :=
      calc (K + |h1| + 1) * μ0 ≤ (K + |h1| + 1) * (1 / (K + |h1| + 1)) :=
            mul_le_mul_of_nonneg_left h1' hL.le
        _ = 1 := mul_one_div_cancel hL.ne'
    rw [hδ, show (K + |h1| + 1) * (μ0 / 2) = ((K + |h1| + 1) * μ0) / 2 by ring]
    linarith
  have hδHK : δ < H / K := by
    rw [lt_div_iff hKp]
    have h5 : K * δ ≤ (K + |h1| + 1) * δ :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg h1]) hδp.le
    rw [mul_comm]
    linarith only [h5, hδL, hHp]
  -- the coordinates of the test points
  have ptc : ∀ α β γ ε : ℝ, pt4 c' a' d' α β γ ε c' = α := fun α β γ ε => by
    simp [pt4]
  have pta : ∀ α β γ ε : ℝ, pt4 c' a' d' α β γ ε a' = β := fun α β γ ε => by
    simp [pt4, hca.symm]
  have ptd : ∀ α β γ ε : ℝ, pt4 c' a' d' α β γ ε d' = γ := fun α β γ ε => by
    simp [pt4, hcd.symm, had.symm]
  have ptb : ∀ α β γ ε : ℝ, pt4 c' a' d' α β γ ε b' = ε := fun α β γ ε => by
    simp [pt4, hcb.symm, hab.symm, hdb.symm]
  have e1 : pt4 c' a' d' G2 0 (T + G1) T + pt4 c' a' d' δ 0 0 0 =
      pt4 c' a' d' (G2 + δ) 0 (T + G1) T := by
    funext i; simp only [pt4, Pi.add_apply]; split_ifs <;> ring
  have e2 : pt4 c' a' d' G2 0 (T + G1) T - pt4 c' a' d' δ 0 0 0 =
      pt4 c' a' d' (G2 - δ) 0 (T + G1) T := by
    funext i; simp only [pt4, Pi.sub_apply]; split_ifs <;> ring
  have e4 : -pt4 c' a' d' G2 0 (T + G1) T + pt4 c' a' d' δ 0 0 0 =
      pt4 c' a' d' (-G2 + δ) 0 (-(T + G1)) (-T) := by
    funext i; simp only [pt4, Pi.add_apply, Pi.neg_apply]; split_ifs <;> ring
  have e5 : -pt4 c' a' d' G2 0 (T + G1) T - pt4 c' a' d' δ 0 0 0 =
      pt4 c' a' d' (-G2 - δ) 0 (-(T + G1)) (-T) := by
    funext i; simp only [pt4, Pi.sub_apply, Pi.neg_apply]; split_ifs <;> ring
  have e6 : -pt4 c' a' d' G2 0 (T + G1) T = pt4 c' a' d' (-G2) 0 (-(T + G1)) (-T) := by
    funext i; simp only [pt4, Pi.neg_apply]; split_ifs <;> ring
  have E := hev (pt4 c' a' d' G2 0 (T + G1) T) (pt4 c' a' d' δ 0 0 0)
  rw [e1, e2, e4, e5, e6] at E
  have E' : dn * Gn (pt4 c' a' d' (G2 + δ) 0 (T + G1) T) +
      dn * Gn (pt4 c' a' d' (G2 - δ) 0 (T + G1) T) -
      2 * (dn * Gn (pt4 c' a' d' G2 0 (T + G1) T)) =
      dn * Gn (pt4 c' a' d' (-G2 + δ) 0 (-(T + G1)) (-T)) +
      dn * Gn (pt4 c' a' d' (-G2 - δ) 0 (-(T + G1)) (-T)) -
      2 * (dn * Gn (pt4 c' a' d' (-G2) 0 (-(T + G1)) (-T))) := by
    linear_combination dn * E
  have hTp : G1 + G2 < T := by rw [hT]; linarith only [hHK]
  -- evaluations at `y`, `y ± w`
  have I1 := hid' (pt4 c' a' d' (G2 + δ) 0 (T + G1) T)
  have I2 := hid' (pt4 c' a' d' (G2 - δ) 0 (T + G1) T)
  have I3 := hid' (pt4 c' a' d' G2 0 (T + G1) T)
  simp only [ptc, pta, ptd, ptb] at I1 I2 I3
  have m1 : max (G2 + δ) 0 = G2 + δ := max_eq_left (by linarith only [hG2p, hδp])
  have m2 : max (G2 - δ) 0 = G2 - δ := max_eq_left (by linarith only [hδG])
  have m3 : max G2 0 = G2 := max_eq_left hG2p.le
  have mB : max (T + G1) T = T + G1 := max_eq_left (by linarith only [hG1p])
  have M1 : max (G2 + δ) (T + G1) = T + G1 :=
    max_eq_right (by linarith only [hT, hδHK, hG1p])
  have M2 : max (G2 - δ) (T + G1) = T + G1 :=
    max_eq_right (by linarith only [hT, hδp, hHK, hG1p])
  have M3 : max G2 (T + G1) = T + G1 := max_eq_right (by linarith only [hTp, hG1p])
  have r1 : relu (G2 + δ - 0) = G2 + δ := by rw [sub_zero]; exact relu_of_nonneg (by linarith only [hG2p, hδp])
  have r2 : relu (G2 - δ - 0) = G2 - δ := by rw [sub_zero]; exact relu_of_nonneg (by linarith only [hδG])
  have r3 : relu (G2 - 0) = G2 := by rw [sub_zero]; exact relu_of_nonneg hG2p.le
  have rB : relu (T + G1 - T) = G1 := by
    rw [show T + G1 - T = G1 by ring]
    exact relu_of_nonneg hG1p.le
  rw [m1, mB, M1, r1, rB] at I1
  rw [m2, mB, M2, r2, rB] at I2
  rw [m3, mB, M3, r3, rB] at I3
  obtain ⟨P, hP⟩ : ∃ P, P = κ * (G2 - (T + G1)) + h1 * G2 + h2 * G1 := ⟨_, rfl⟩
  have c1 : κ * (G2 + δ - (T + G1)) + h1 * (G2 + δ) + h2 * G1 = P + (κ + h1) * δ := by
    rw [hP]; ring
  have c2 : κ * (G2 - δ - (T + G1)) + h1 * (G2 - δ) + h2 * G1 = P - (κ + h1) * δ := by
    rw [hP]; ring
  have c3 : κ * (G2 - (T + G1)) + h1 * G2 + h2 * G1 = P := hP.symm
  have q1 : g1 * (G2 + δ) + g2 * G1 = g1 * δ := by linear_combination hcancel
  have q2 : g1 * (G2 - δ) + g2 * G1 = -(g1 * δ) := by linear_combination hcancel
  have q3 : g1 * G2 + g2 * G1 = 0 := hcancel
  rw [c1, q1] at I1
  rw [c2, q2] at I2
  rw [c3, q3] at I3
  -- the gate `c` is affine near `y`
  have hPbig : 1 ≤ |P| := by
    have ha : H ≤ |κ * (T + G1 - G2)| := by
      rw [abs_mul, ← hK, abs_of_pos (by linarith only [hTp, hG1p] : 0 < T + G1 - G2)]
      have h8 : K * (T - G1 - G2) ≤ K * (T + G1 - G2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hG1p]) hKp.le
      linarith only [h8, hTK]
    have hb : |h1 * G2 + h2 * G1| ≤ H - 1 := by
      calc |h1 * G2 + h2 * G1| ≤ |h1 * G2| + |h2 * G1| := abs_add _ _
        _ = |h1| * G2 + |h2| * G1 := by
          rw [abs_mul, abs_mul, abs_of_pos hG2p, abs_of_pos hG1p]
        _ = H - 1 := by rw [hH]; ring
    have hPe : P = -(κ * (T + G1 - G2) - (h1 * G2 + h2 * G1)) := by rw [hP]; ring
    have hab' := abs_sub_abs_le_abs_sub (κ * (T + G1 - G2)) (h1 * G2 + h2 * G1)
    rw [hPe, abs_neg]
    linarith only [hab', ha, hb]
  have hsmall : |(κ + h1) * δ| < |P| := by
    have h3 : |κ + h1| ≤ K + |h1| + 1 := by
      have h6 := abs_add κ h1
      rw [← hK] at h6
      linarith only [h6]
    have h7 : |(κ + h1) * δ| ≤ (K + |h1| + 1) * δ := by
      rw [abs_mul, abs_of_pos hδp]
      exact mul_le_mul_of_nonneg_right h3 hδp.le
    linarith only [h7, hδL, hPbig]
  have hC := relu2_zero P ((κ + h1) * δ) hsmall
  have hM : relu (g1 * δ) + relu (-(g1 * δ)) = G1 * δ := by
    rw [relu_add_relu_neg', abs_mul, abs_of_pos hδp, ← hG1]
  have hR0 : relu (0 : ℝ) = 0 := relu_of_nonneg le_rfl
  rw [hR0] at I3
  -- evaluations at `-y`, `-y ± w`
  have J1 := hid' (pt4 c' a' d' (-G2 + δ) 0 (-(T + G1)) (-T))
  have J2 := hid' (pt4 c' a' d' (-G2 - δ) 0 (-(T + G1)) (-T))
  have J3 := hid' (pt4 c' a' d' (-G2) 0 (-(T + G1)) (-T))
  simp only [ptc, pta, ptd, ptb] at J1 J2 J3
  have n1 : max (-G2 + δ) 0 = 0 := max_eq_right (by linarith only [hδG])
  have n2 : max (-G2 - δ) 0 = 0 := max_eq_right (by linarith only [hG2p, hδp])
  have n3 : max (-G2) 0 = 0 := max_eq_right (by linarith only [hG2p])
  have nB : max (-(T + G1)) (-T) = -T := max_eq_right (by linarith only [hG1p])
  have N0 : max (0 : ℝ) (-T) = 0 := max_eq_left (by linarith only [hTp, hG1p, hG2p])
  have s1 : relu (-G2 + δ - 0) = 0 := relu_of_nonpos (by linarith only [hδG])
  have s2 : relu (-G2 - δ - 0) = 0 := relu_of_nonpos (by linarith only [hG2p, hδp])
  have s3 : relu (-G2 - 0) = 0 := relu_of_nonpos (by linarith only [hG2p])
  have sB : relu (-(T + G1) - -T) = 0 := relu_of_nonpos (by linarith only [hG1p])
  rw [n1, nB, N0, s1, sB] at J1
  rw [n2, nB, N0, s2, sB] at J2
  rw [n3, nB, N0, s3, sB] at J3
  simp only [mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_neg, sub_neg_eq_add,
    hR0] at J1 J2 J3
  -- second differences at `y` and at `-y`
  have key : G1 * δ = 0 := by linarith only [I1, I2, I3, J1, J2, J3, E', hC, hM]
  have : 0 < G1 * δ := mul_pos hG1p hδp
  linarith only [key, this]

/-! ## Branch (b) of the main case -/

lemma crossTuple_ne {p q r s c' d' a' b' : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (h : CrossTuple p q r s c' d' a' b') :
    c' ≠ a' ∧ c' ≠ d' ∧ c' ≠ b' ∧ a' ≠ d' ∧ a' ≠ b' ∧ d' ≠ b' := by
  obtain ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := h <;> rw [h1, h2, h3, h4]
  · exact ⟨hpq, hpr, hps, hqr, hqs, hrs⟩
  · exact ⟨hpq, hps, hpr, hqs, hqr, hrs.symm⟩
  · exact ⟨hpq.symm, hqr, hqs, hpr, hps, hrs⟩
  · exact ⟨hpq.symm, hqs, hqr, hps, hpr, hrs.symm⟩

/-- `Expn` near a free wall: with `γ c' = γ d' = 0` only the hinges `σ(x_c' - x_a')`,
`σ(x_d' - x_b')` remain. -/
lemma expn_ct {p q r s c' d' a' b' : Fin 4} (h : CrossTuple p q r s c' d' a' b') (κ : ℝ)
    (γ : Fin 4 → ℝ) (hc : γ c' = 0) (hd : γ d' = 0) (x : Point 4) :
    Expn p q r s κ γ x = κ * (max (x c') (x a') - max (x d') (x b')) +
      γ a' * relu (x c' - x a') + γ b' * relu (x d' - x b') := by
  unfold Expn
  obtain ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := h <;> rw [h1] at hc <;> rw [h3] at hd <;>
    rw [h1, h2, h3, h4, hc, hd]
  · ring
  · rw [max_comm (x s) (x r)]; ring
  · rw [max_comm (x q) (x p)]; ring
  · rw [max_comm (x q) (x p), max_comm (x s) (x r)]; ring

/-- **Case lemma: branch (b) of the main case is impossible.** Far-field identity at `+∞`,
`d_c Gp_c = Expn κ γ` with `κ ≠ 0`, `|d_m| Gp_m = Expn 0 γ'`, both `γ` and `γ'` vanishing at the
vertices of every free cross wall, and some cross wall free: then `Gp_m` does not take both
signs. (In `MainCase` these are the clauses of branch `|κ| = 1`, alternative (b).) -/
theorem mainB_false (nt : ZNet 4 h₁ 3) {n m c : Fin 3} {p q r s : Fin 4} (hpq : p ≠ q)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hdm : nt.d m < 0) (hdc : 0 < nt.d c)
    (hid : ∀ x : Point 4, Maximum 4 x =
      nt.d n * nt.Gp n x + nt.d m * relu (nt.Gp m x) + nt.d c * relu (nt.Gp c x))
    (hneg : ∃ x : Point 4, nt.Gp m x < 0) (hpos : ∃ x : Point 4, 0 < nt.Gp m x)
    {κ : ℝ} (hκ : κ ≠ 0)
    (hfree : ∃ c' d' a' b', CrossTuple p q r s c' d' a' b' ∧ FreePair nt a' b' c' d')
    (hcf : ∀ x : Point 4, nt.d c * nt.Gp c x =
      Expn p q r s κ (fun y => nt.d c * nt.Gp c (-unitVec y)) x)
    (hcv : ∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' → FreePair nt a' b' c' d' →
      nt.Gp c (-unitVec c') = 0 ∧ nt.Gp c (-unitVec d') = 0)
    (hmf : ∀ x : Point 4, -nt.d m * nt.Gp m x =
      Expn p q r s 0 (fun y => -nt.d m * nt.Gp m (-unitVec y)) x)
    (hmv : ∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' → FreePair nt a' b' c' d' →
      nt.Gp m (-unitVec c') = 0 ∧ nt.Gp m (-unitVec d') = 0) : False := by
  obtain ⟨c', d', a', b', hct, hfp⟩ := hfree
  obtain ⟨hca, hcd, hcb, had, hab, hdb⟩ := crossTuple_ne hpq hpr hps hqr hqs hrs hct
  obtain ⟨hc1, hc2⟩ := hcv c' d' a' b' hct hfp
  obtain ⟨hm1, hm2⟩ := hmv c' d' a' b' hct hfp
  set γc : Fin 4 → ℝ := fun y => nt.d c * nt.Gp c (-unitVec y)
  set γm : Fin 4 → ℝ := fun y => -nt.d m * nt.Gp m (-unitVec y)
  have hγc1 : γc c' = 0 := by
    show nt.d c * nt.Gp c (-unitVec c') = 0
    rw [hc1, mul_zero]
  have hγc2 : γc d' = 0 := by
    show nt.d c * nt.Gp c (-unitVec d') = 0
    rw [hc2, mul_zero]
  have hγm1 : γm c' = 0 := by
    show -nt.d m * nt.Gp m (-unitVec c') = 0
    rw [hm1, mul_zero]
  have hγm2 : γm d' = 0 := by
    show -nt.d m * nt.Gp m (-unitVec d') = 0
    rw [hm2, mul_zero]
  have hmx : ∀ x : Point 4, -nt.d m * nt.Gp m x =
      γm a' * relu (x c' - x a') + γm b' * relu (x d' - x b') := by
    intro x
    rw [hmf x, expn_ct hct 0 γm hγm1 hγm2 x]
    ring
  have hg : γm a' * γm b' < 0 := by
    by_contra hcon
    push_neg at hcon
    have hdm' : 0 < -nt.d m := neg_pos.2 hdm
    rcases mul_nonneg_iff.1 hcon with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨x, hx⟩ := hneg
      have e := hmx x
      have r1 := mul_nonneg h1 (relu_nonneg (x c' - x a'))
      have r2 := mul_nonneg h2 (relu_nonneg (x d' - x b'))
      have := mul_neg_of_pos_of_neg hdm' hx
      linarith
    · obtain ⟨x, hx⟩ := hpos
      have e := hmx x
      have r1 := mul_nonpos_of_nonpos_of_nonneg h1 (relu_nonneg (x c' - x a'))
      have r2 := mul_nonpos_of_nonpos_of_nonneg h2 (relu_nonneg (x d' - x b'))
      have := mul_pos hdm' hx
      linarith
  refine core_B hca hcd hcb had hab hdb (nt.Gp n) (nt.Gp m) (nt.Gp c) (nt.d n) (nt.d m) (nt.d c)
    κ (γm a') (γm b') (γc a') (γc b') hdm hdc hκ hg ?_ (fun y w => Gp_even nt n y w) hmx ?_
  · intro x
    rw [← WipZ5.max4_pqrs c' a' d' b' hca hcd hcb had hab hdb x]
    exact hid x
  · intro x
    rw [hcf x, expn_ct hct κ γc hγc1 hγc2 x]

end MaxCaterpillar.Fiber.WipTwoGate73

#print axioms MaxCaterpillar.Fiber.WipTwoGate73.mainB_false
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.Gp_even
