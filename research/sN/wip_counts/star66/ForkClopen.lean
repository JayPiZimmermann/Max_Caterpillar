import research.sN.wip_counts.star66.ForkExact
import research.sN.wip_counts.sep66.SepClopen

/-! # The inward forks with `κ < 1` form a clopen, symmetry-invariant set

`setLF h₂ = {net ∈ ExactFiber 4 6 h₂ | LowForkForm net}`.

* closed: it is the set of exact networks whose permuted first matrix lies in the closed cone
  `ConeFL` (fork cone with nonnegative apex entry of the fourth row); at the boundary `κ = 1`
  two first rows become positively proportional, which exactness forbids (`lowFork_of_coneFL`);
* open: its complement is the paired-or-mixed set together with the exact networks in the
  star, star-nonroot and high-fork (`κ ≥ 1`) cones; none of these has the invariant `Inv`
  (a first row with four nonzero entries, positive in the column of a single-column row),
  which every `LowForkForm` matrix has;
* invariant under the generating symmetries.

Consequence `component_ne_of_lowFork`: a low-fork network and a network without a low-fork
first layer lie in different components of the symmetry quotient. The low forks do not meet
the star sector: the star branches are never in this component.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace MaxCaterpillar.Fiber.WipStar66

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber MaxCaterpillar.Fiber.WipSep66
  MaxCaterpillar.Fiber.Count65

variable {h₂ : ℕ}

/-! ## The invariant `Inv` -/

/-- Some first row has four nonzero entries and is positive in the column in which another
first row is supported alone. -/
def Inv (B : Mat) : Prop :=
  ∃ j : Fin 6, ∃ c : Fin 4, (∀ i, B j i ≠ 0) ∧ 0 < B j c ∧
    ∃ k : Fin 6, k ≠ j ∧ B k c ≠ 0 ∧ ∀ i, i ≠ c → B k i = 0

theorem Inv.of_SP {A B : Mat} (hAB : SP A B) (h : Inv B) : Inv A := by
  obtain ⟨s, hs, p, q, hA⟩ := hAB
  obtain ⟨j, c, hrow, hpos, k, hkj, hkc, hkz⟩ := h
  refine ⟨p.symm j, q.symm c, ?_, ?_, p.symm k, ?_, ?_, ?_⟩
  · intro i
    rw [hA, p.apply_symm_apply]
    exact mul_ne_zero (ne_of_gt (hs _)) (hrow _)
  · rw [hA, p.apply_symm_apply, q.apply_symm_apply]
    exact mul_pos (hs _) hpos
  · intro he
    exact hkj (p.symm.injective he)
  · rw [hA, p.apply_symm_apply, q.apply_symm_apply]
    exact mul_ne_zero (ne_of_gt (hs _)) hkc
  · intro i hi
    rw [hA, p.apply_symm_apply, hkz (q i) (fun he => hi (by rw [← he, q.symm_apply_apply])),
      mul_zero]

theorem not_inv_of_zero_entries (B : Mat) (h : ∀ j, j ≠ 3 → ∃ i, B j i = 0)
    (h3 : ∃ i, B 3 i = 0) : ¬ Inv B := by
  rintro ⟨j, c, hrow, _, _⟩
  by_cases hj : j = 3
  · subst hj
    obtain ⟨i, hi⟩ := h3
    exact hrow i hi
  · obtain ⟨i, hi⟩ := h j hj
    exact hrow i hi

theorem fin6_cases' (P : Fin 6 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) : ∀ j, P j := by
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem not_inv_of_coneS {B : Mat} (h : ConeS B) : ¬ Inv B := by
  have e := coneS_ent h
  apply not_inv_of_zero_entries
  · refine fin6_cases' _ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hj
    · exact ⟨2, (e 0 2).trans rfl⟩
    · exact ⟨0, (e 1 0).trans rfl⟩
    · exact ⟨0, (e 2 0).trans rfl⟩
    · exact absurd rfl hj
    · exact ⟨0, (e 4 0).trans rfl⟩
    · exact ⟨0, (e 5 0).trans rfl⟩
  · exact ⟨3, (e 3 3).trans rfl⟩

theorem not_inv_of_coneSN {B : Mat} (h : ConeSN B) : ¬ Inv B := by
  have e := coneSN_ent h
  apply not_inv_of_zero_entries
  · refine fin6_cases' _ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hj
    · exact ⟨1, (e 0 1).trans rfl⟩
    · exact ⟨0, (e 1 0).trans rfl⟩
    · exact ⟨0, (e 2 0).trans rfl⟩
    · exact absurd rfl hj
    · exact ⟨0, (e 4 0).trans rfl⟩
    · exact ⟨0, (e 5 0).trans rfl⟩
  · exact ⟨2, (e 3 2).trans rfl⟩

/-- The high fork cone: fork cone with nonpositive apex entry of the fourth row (`κ ≥ 1`). -/
def ConeFH (B : Mat) : Prop := ConeF B ∧ B 3 2 ≤ 0

/-- The low fork cone: fork cone with nonnegative apex entry of the fourth row (`κ ≤ 1`). -/
def ConeFL (B : Mat) : Prop := ConeF B ∧ 0 ≤ B 3 2

theorem isClosed_coneFH : IsClosed {B : Mat | ConeFH B} :=
  isClosed_coneF.inter (isClosed_le (cont_ent 3 2) continuous_const)

theorem isClosed_coneFL : IsClosed {B : Mat | ConeFL B} :=
  isClosed_coneF.inter (isClosed_le continuous_const (cont_ent 3 2))

theorem not_inv_of_coneFH {B : Mat} (h : ConeFH B) (hne : ∀ j, B j ≠ 0) : ¬ Inv B := by
  obtain ⟨p0, p1, _, _, p23, _⟩ := coneF_pos h.1 hne
  have e := coneF_ent h.1
  have e01 : B 0 1 = 0 := (e 0 1).trans rfl
  have e02 : B 0 2 = -B 0 0 := (e 0 2).trans rfl
  have e10 : B 1 0 = 0 := (e 1 0).trans rfl
  have e12 : B 1 2 = -B 1 1 := (e 1 2).trans rfl
  have e22 : B 2 2 = 0 := (e 2 2).trans rfl
  have e23 : B 2 3 = -B 2 0 + -B 2 1 := (e 2 3).trans rfl
  have e40 : B 4 0 = 0 := (e 4 0).trans rfl
  have e41 : B 4 1 = 0 := (e 4 1).trans rfl
  have e43 : B 4 3 = 0 := (e 4 3).trans rfl
  have e50 : B 5 0 = 0 := (e 5 0).trans rfl
  have e51 : B 5 1 = 0 := (e 5 1).trans rfl
  have e53 : B 5 3 = 0 := (e 5 3).trans rfl
  rintro ⟨j, c, hrow, hpos, k, hkj, hkc, hkz⟩
  -- the row with four nonzero entries is the fourth one
  have hj : j = 3 := by
    revert hrow
    revert j
    refine fin6_cases' _ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro _ _ hrow
    · exact absurd e01 (hrow 1)
    · exact absurd e10 (hrow 0)
    · exact absurd e22 (hrow 2)
    · rfl
    · exact absurd e40 (hrow 0)
    · exact absurd e50 (hrow 0)
  subst hj
  -- a single-column first row lies in the apex column
  have hc : c = 2 := by
    fin_cases k
    · by_contra hc2
      have h0 : B 0 2 = 0 := hkz 2 (Ne.symm hc2)
      rw [e02] at h0
      linarith
    · by_contra hc2
      have h1 : B 1 2 = 0 := hkz 2 (Ne.symm hc2)
      rw [e12] at h1
      linarith
    · by_contra hc2
      have h3 : B 2 3 = 0 := by
        by_contra h3
        have hc3 : c = 3 := by
          by_contra hc3
          exact h3 (hkz 3 (Ne.symm hc3))
        subst hc3
        have h20 : B 2 0 = 0 := hkz 0 (by decide)
        have h21 : B 2 1 = 0 := hkz 1 (by decide)
        rw [e23, h20, h21] at h3
        exact h3 (by ring)
      rw [e23] at h3
      linarith
    · exact absurd rfl hkj
    · by_contra hc2
      fin_cases c
      · exact hkc e40
      · exact hkc e41
      · exact hc2 rfl
      · exact hkc e43
    · by_contra hc2
      fin_cases c
      · exact hkc e50
      · exact hkc e51
      · exact hc2 rfl
      · exact hkc e53
  subst hc
  linarith [h.2]

/-! ## Membership in the cones -/

theorem lowFork_coneFL (net : Network 4 6 h₂) (h : LowForkForm net) :
    ∃ p q, ConeFL (permNet net p q).W₁ := by
  obtain ⟨α, β, κ, hα, hβ, hαβ, hκ, hκ1, s, hs, p, q, hW⟩ := h
  have hακ : α ≤ κ := le_trans (le_max_left _ _) hκ
  have hβκ : β ≤ κ := le_trans (le_max_right _ _) hκ
  refine ⟨p.symm, q.symm, ?_⟩
  have hB : (permNet net p.symm q.symm).W₁ =
      fun j i => (fun j => s (p.symm j)) j * tplF 1 1 α β α β κ 1 1 j i := by
    funext j i
    rw [permNet_W₁, hW, p.apply_symm_apply, q.apply_symm_apply, forkTemplate_eq α β κ hαβ]
  rw [hB, scaled_tplF]
  have h3 := hs (p.symm 3)
  refine ⟨coneF_tpl _ _ _ _ _ _ _ _ _ (hs _).le (hs _).le (mul_nonneg (hs _).le hα.le)
    (mul_nonneg (hs _).le hβ.le) (mul_nonneg h3.le hα.le) (mul_nonneg h3.le hβ.le)
    (mul_le_mul_of_nonneg_left hακ h3.le) (mul_le_mul_of_nonneg_left hβκ h3.le) (by ring)
    (hs _).le (hs _).le, ?_⟩
  show (0 : ℝ) ≤ s (p.symm 3) * α + s (p.symm 3) * β - s (p.symm 3) * κ
  have : s (p.symm 3) * α + s (p.symm 3) * β - s (p.symm 3) * κ = s (p.symm 3) * (1 - κ) := by
    rw [← hαβ]
    ring
  rw [this]
  exact mul_nonneg h3.le (by linarith)

theorem highFork_coneFH (net : Network 4 6 h₂) (h : ForkForm net) (hn : ¬ LowForkForm net) :
    ∃ p q, ConeFH (permNet net p q).W₁ := by
  obtain ⟨α, β, κ, hα, hβ, hαβ, hκ, hκ1, s, hs, p, q, hW⟩ := h
  have hκ1' : 1 < κ := by
    rcases lt_or_gt_of_ne hκ1 with hl | hg
    · exact absurd ⟨α, β, κ, hα, hβ, hαβ, hκ, hl, s, hs, p, q, hW⟩ hn
    · exact hg
  have hακ : α ≤ κ := le_trans (le_max_left _ _) hκ
  have hβκ : β ≤ κ := le_trans (le_max_right _ _) hκ
  refine ⟨p.symm, q.symm, ?_⟩
  have hB : (permNet net p.symm q.symm).W₁ =
      fun j i => (fun j => s (p.symm j)) j * tplF 1 1 α β α β κ 1 1 j i := by
    funext j i
    rw [permNet_W₁, hW, p.apply_symm_apply, q.apply_symm_apply, forkTemplate_eq α β κ hαβ]
  rw [hB, scaled_tplF]
  have h3 := hs (p.symm 3)
  refine ⟨coneF_tpl _ _ _ _ _ _ _ _ _ (hs _).le (hs _).le (mul_nonneg (hs _).le hα.le)
    (mul_nonneg (hs _).le hβ.le) (mul_nonneg h3.le hα.le) (mul_nonneg h3.le hβ.le)
    (mul_le_mul_of_nonneg_left hακ h3.le) (mul_le_mul_of_nonneg_left hβκ h3.le) (by ring)
    (hs _).le (hs _).le, ?_⟩
  show s (p.symm 3) * α + s (p.symm 3) * β - s (p.symm 3) * κ ≤ 0
  have : s (p.symm 3) * α + s (p.symm 3) * β - s (p.symm 3) * κ = s (p.symm 3) * (1 - κ) := by
    rw [← hαβ]
    ring
  rw [this]
  exact mul_nonpos_of_nonneg_of_nonpos h3.le (by linarith)

/-- `LowForkForm` transfers along a positive row scaling and permutations. -/
theorem LowForkForm.of_SP {net net' : Network 4 6 h₂} (hSP : SP net.W₁ net'.W₁)
    (h : LowForkForm net') : LowForkForm net := by
  obtain ⟨α, β, κ, hα, hβ, hαβ, hκ, hκ1, h⟩ := h
  exact ⟨α, β, κ, hα, hβ, hαβ, hκ, hκ1, SP.trans' hSP h⟩

theorem inv_of_lowFork (net : Network 4 6 h₂) (h : LowForkForm net) : Inv net.W₁ := by
  obtain ⟨α, β, κ, hα, hβ, hαβ, hκ, hκ1, hSP⟩ := h
  have hακ : α ≤ κ := le_trans (le_max_left _ _) hκ
  apply Inv.of_SP hSP
  rw [forkTemplate_eq α β κ hαβ]
  refine ⟨3, 2, ?_, ?_, 4, by decide, ?_, ?_⟩
  · intro i
    fin_cases i
    · show -α ≠ 0
      intro he
      linarith
    · show -β ≠ 0
      intro he
      linarith
    · show α + β - κ ≠ 0
      intro he
      linarith
    · show κ ≠ 0
      intro he
      linarith
  · show 0 < α + β - κ
    linarith
  · show (1 : ℝ) ≠ 0
    norm_num
  · intro i hi
    fin_cases i
    · rfl
    · rfl
    · exact absurd rfl hi
    · rfl

theorem not_lowFork_of_inv (net : Network 4 6 h₂) (p : Equiv.Perm (Fin 6))
    (q : Equiv.Perm (Fin 4)) (h : ¬ Inv (permNet net p q).W₁) : ¬ LowForkForm net := by
  intro hL
  apply h
  have hSP := (SP_permNet net p q).symm
  exact Inv.of_SP hSP (inv_of_lowFork net hL)

/-- An exact network whose permuted first matrix lies in the low fork cone is a low fork. -/
theorem lowFork_of_coneFL (net : Network 4 6 h₂) (hnet : ∀ x, net.eval x = Maximum 4 x)
    (p : Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 4)) (h : ConeFL (permNet net p q).W₁) :
    LowForkForm net := by
  set B := (permNet net p q).W₁ with hBdef
  have hex := permNet_exact net hnet p q
  have hne : ∀ j, B j ≠ 0 := rows_ne_of_exact _ hex
  obtain ⟨p0, p1, p4, p5, pS, pv3⟩ := coneF_pos h.1 hne
  obtain ⟨_, _, hu0, hu1, hv0, hv1, hv3a, hv3b, hprop, _, _, hrow⟩ := h.1
  have e32 : B 3 2 = -B 3 0 + -B 3 1 - B 3 3 :=
    (congrFun (congrFun hrow 3) 2).trans rfl
  have h32 := h.2
  -- abbreviations
  set u0 := -B 2 0 with hu0d
  set u1 := -B 2 1 with hu1d
  set v0 := -B 3 0 with hv0d
  set v1 := -B 3 1 with hv1d
  set v3 := B 3 3
  have hS : 0 < u0 + u1 := pS
  have hT : 0 < v0 + v1 := by linarith
  have hprop' : v0 * u1 = v1 * u0 := by
    rw [hu0d, hu1d, hv0d, hv1d]
    linarith [hprop]
  have hSne : u0 + u1 ≠ 0 := ne_of_gt hS
  have hTne : v0 + v1 ≠ 0 := ne_of_gt hT
  have hv0v3 : v0 ≤ v3 := hv3a
  have hv1v3 : v1 ≤ v3 := hv3b
  have hTv3 : v3 ≤ v0 + v1 := by linarith
  set α := u0 / (u0 + u1) with hαd
  set β := u1 / (u0 + u1) with hβd
  set κ := v3 / (v0 + v1) with hκd
  have hαβ : α + β = 1 := by
    rw [hαd, hβd, ← add_div, div_self hSne]
  have hv0α : v0 = (v0 + v1) * α := by
    rw [hαd]
    field_simp
    linarith [hprop']
  have hv1β : v1 = (v0 + v1) * β := by
    rw [hβd]
    field_simp
    linarith [hprop']
  have hv3κ : v3 = (v0 + v1) * κ := by
    rw [hκd, mul_div_cancel' _ hTne]
  have hu0α : u0 = (u0 + u1) * α := by
    rw [hαd, mul_div_cancel' _ hSne]
  have hu1β : u1 = (u0 + u1) * β := by
    rw [hβd, mul_div_cancel' _ hSne]
  have hακ : α ≤ κ := by
    have : (v0 + v1) * α ≤ (v0 + v1) * κ := by rw [← hv0α, ← hv3κ]; exact hv0v3
    exact le_of_mul_le_mul_left this hT
  have hβκ : β ≤ κ := by
    have : (v0 + v1) * β ≤ (v0 + v1) * κ := by rw [← hv1β, ← hv3κ]; exact hv1v3
    exact le_of_mul_le_mul_left this hT
  have hκle : κ ≤ 1 := by
    have : (v0 + v1) * κ ≤ (v0 + v1) * 1 := by rw [← hv3κ, mul_one]; exact hTv3
    exact le_of_mul_le_mul_left this hT
  -- `κ = 1` would make the third and fourth rows positively proportional
  have hκ1 : κ < 1 := by
    rcases lt_or_eq_of_le hκle with hl | heq
    · exact hl
    · exfalso
      have hv3T : v3 = v0 + v1 := by rw [hv3κ, heq, mul_one]
      have hc : 0 < (v0 + v1) / (u0 + u1) := div_pos hT hS
      apply (permNet net p q).first_rows_not_pos_proportional_of_max4_six hex
        (j := 3) (k := 2) (by decide) hc
      funext i
      have r3 := congrFun (congrFun hrow 3) i
      have r2 := congrFun (congrFun hrow 2) i
      rw [Pi.smul_apply, smul_eq_mul]
      change B 3 i = (v0 + v1) / (u0 + u1) * B 2 i
      rw [r3, r2]
      fin_cases i
      · show -v0 = (v0 + v1) / (u0 + u1) * -u0
        field_simp
        linarith [hprop']
      · show -v1 = (v0 + v1) / (u0 + u1) * -u1
        field_simp
        linarith [hprop']
      · show v0 + v1 - v3 = (v0 + v1) / (u0 + u1) * 0
        rw [mul_zero, hv3T]
        ring
      · show v3 = (v0 + v1) / (u0 + u1) * (u0 + u1)
        rw [hv3T]
        field_simp
  have hα0 : 0 ≤ α := by
    rw [hαd]
    exact div_nonneg hu0 hS.le
  have hβ0 : 0 ≤ β := by
    rw [hβd]
    exact div_nonneg hu1 hS.le
  have hα : 0 < α := by
    rcases lt_or_eq_of_le hα0 with h' | h'
    · exact h'
    · exfalso
      linarith
  have hβ : 0 < β := by
    rcases lt_or_eq_of_le hβ0 with h' | h'
    · exact h'
    · exfalso
      have ha1 : α = 1 := by linarith
      linarith
  -- the frame
  let s : Fin 6 → ℝ := ![B 0 0, B 1 1, u0 + u1, v0 + v1, B 4 2, -B 5 2]
  have hs : ∀ j, 0 < s j := by
    refine fin6_cases' _ ?_ ?_ ?_ ?_ ?_ ?_
    · exact p0
    · exact p1
    · exact hS
    · exact hT
    · exact p4
    · show 0 < -B 5 2
      linarith
  have hBeq : ∀ j i, B j i = s j * tplF 1 1 α β α β κ 1 1 j i := by
    intro j i
    have hsc := congrFun (congrFun (scaled_tplF s α β κ) j) i
    rw [hsc, congrFun (congrFun hrow j) i]
    have e2a : s 2 * α = u0 := by
      show (u0 + u1) * α = u0
      exact hu0α.symm
    have e2b : s 2 * β = u1 := by
      show (u0 + u1) * β = u1
      exact hu1β.symm
    have e3a : s 3 * α = v0 := by
      show (v0 + v1) * α = v0
      exact hv0α.symm
    have e3b : s 3 * β = v1 := by
      show (v0 + v1) * β = v1
      exact hv1β.symm
    have e3k : s 3 * κ = v3 := by
      show (v0 + v1) * κ = v3
      exact hv3κ.symm
    rw [e2a, e2b, e3a, e3b, e3k]
    rfl
  refine ⟨α, β, κ, hα, hβ, hαβ, max_le hακ hβκ, hκ1, fun j => s (p.symm j),
    fun j => hs _, p.symm, q.symm, fun j i => ?_⟩
  have := hBeq (p.symm j) (q.symm i)
  rw [hBdef, permNet_W₁, p.apply_symm_apply, q.apply_symm_apply] at this
  rw [this, forkTemplate_eq α β κ hαβ]

/-! ## Clopen -/

def setLF (h₂ : ℕ) : Set (ExactFiber 4 6 h₂) := {net | LowForkForm net.val}

theorem setLF_eq (h₂ : ℕ) : setLF h₂ = ⋃ p : Equiv.Perm (Fin 6), ⋃ q : Equiv.Perm (Fin 4),
    {net : ExactFiber 4 6 h₂ | ConeFL (permNet net.val p q).W₁} := by
  ext net
  simp only [setLF, Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · intro h
    exact lowFork_coneFL net.val h
  · rintro ⟨p, q, hc⟩
    exact lowFork_of_coneFL net.val net.property p q hc

theorem isClosed_setLF (h₂ : ℕ) : IsClosed (setLF h₂) := by
  rw [setLF_eq]
  apply isClosed_iUnion_of_finite
  intro p
  apply isClosed_iUnion_of_finite
  intro q
  exact isClosed_coneFL.preimage (continuous_permW₁ p q)

theorem setLF_compl (h₂ : ℕ) : (setLF h₂)ᶜ = setPM h₂ ∪
    ⋃ p : Equiv.Perm (Fin 6), ⋃ q : Equiv.Perm (Fin 4),
      {net : ExactFiber 4 6 h₂ | ConeS (permNet net.val p q).W₁ ∨
        ConeSN (permNet net.val p q).W₁ ∨ ConeFH (permNet net.val p q).W₁} := by
  ext net
  simp only [setLF, setPM, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_union,
    Set.mem_iUnion]
  constructor
  · intro hn
    rcases inX_or_inPM net.val net.property with hX | hP
    · right
      rcases hX with hS | hSN | hF
      · obtain ⟨p, q, hc⟩ := coneS_of_starForm net.val hS
        exact ⟨p, q, Or.inl hc⟩
      · obtain ⟨p, q, hc⟩ := coneSN_of_snForm net.val hSN
        exact ⟨p, q, Or.inr (Or.inl hc)⟩
      · obtain ⟨p, q, hc⟩ := highFork_coneFH net.val hF hn
        exact ⟨p, q, Or.inr (Or.inr hc)⟩
    · left
      exact hP
  · rintro (hP | ⟨p, q, hc⟩) hL
    · exact inX_inPM_disjoint net.val ⟨Or.inr (Or.inr hL.forkForm), hP⟩
    · have hne := rows_ne_of_exact _ (permNet_exact net.val net.property p q)
      rcases hc with hc | hc | hc
      · exact not_lowFork_of_inv net.val p q (not_inv_of_coneS hc) hL
      · exact not_lowFork_of_inv net.val p q (not_inv_of_coneSN hc) hL
      · exact not_lowFork_of_inv net.val p q (not_inv_of_coneFH hc hne) hL

theorem isClosed_setLF_compl (h₂ : ℕ) : IsClosed (setLF h₂)ᶜ := by
  rw [setLF_compl]
  refine (isClosed_setPM h₂).union ?_
  apply isClosed_iUnion_of_finite
  intro p
  apply isClosed_iUnion_of_finite
  intro q
  simp only [Set.setOf_or]
  exact (isClosed_coneS.preimage (continuous_permW₁ p q)).union
    ((isClosed_coneSN.preimage (continuous_permW₁ p q)).union
      (isClosed_coneFH.preimage (continuous_permW₁ p q)))

/-- **The low forks form a clopen subset of the exact fiber, for every second width.** -/
theorem isClopen_setLF (h₂ : ℕ) : IsClopen (setLF h₂) :=
  ⟨isClosed_compl_iff.mp (isClosed_setLF_compl h₂), isClosed_setLF h₂⟩

/-! ## Symmetry invariance -/

theorem lowFork_iff_of_SP {a b : Network 4 6 h₂} (hab : SP a.W₁ b.W₁) (hba : SP b.W₁ a.W₁) :
    LowForkForm a ↔ LowForkForm b :=
  ⟨fun h => LowForkForm.of_SP hba h, fun h => LowForkForm.of_SP hab h⟩

theorem setLF_symmetryInvariant (h₂ : ℕ) : SymmetryInvariant (setLF h₂) := by
  apply symmetryInvariant_of_step
  intro a b hab
  change LowForkForm a.val ↔ LowForkForm b.val
  cases hab with
  | first s hs =>
    apply lowFork_iff_of_SP
    · exact ⟨fun j => 1 / s j, fun j => one_div_pos.mpr (hs j), Equiv.refl _, Equiv.refl _,
        fun j i => by
          change a.val.W₁ j i = 1 / s j * (s j * a.val.W₁ j i)
          field_simp [ne_of_gt (hs j)]
          ring⟩
    · exact ⟨s, hs, Equiv.refl _, Equiv.refl _, fun j i => rfl⟩
  | second s hs =>
    exact Iff.rfl
  | hidden p q =>
    apply lowFork_iff_of_SP
    · exact ⟨fun _ => 1, fun _ => one_pos, p.symm, Equiv.refl _, fun j i => by
        change a.val.W₁ j i = 1 * a.val.W₁ (p (p.symm j)) i
        rw [p.apply_symm_apply, one_mul]⟩
    · exact ⟨fun _ => 1, fun _ => one_pos, p, Equiv.refl _, fun j i => by
        change a.val.W₁ (p j) i = 1 * a.val.W₁ (p j) i
        rw [one_mul]⟩
  | input p =>
    apply lowFork_iff_of_SP
    · exact ⟨fun _ => 1, fun _ => one_pos, Equiv.refl _, p.symm, fun j i => by
        change a.val.W₁ j i = 1 * a.val.W₁ j (p (p.symm i))
        rw [p.apply_symm_apply, one_mul]⟩
    · exact ⟨fun _ => 1, fun _ => one_pos, Equiv.refl _, p, fun j i => by
        change a.val.W₁ j (p i) = 1 * a.val.W₁ j (p i)
        rw [one_mul]⟩

/-! ## Separation of components -/

/-- **A low-fork network and a network without a low-fork first layer lie in different
connected components of the symmetry quotient, for every second width.** -/
theorem component_ne_of_lowFork (a b : ExactFiber 4 6 h₂) (ha : LowForkForm a.val)
    (hb : ¬ LowForkForm b.val) :
    (ConnectedComponents.mk (quotientMk a) :
      ConnectedComponents (SymmetryQuotient 4 6 h₂)) ≠
      ConnectedComponents.mk (quotientMk b) := by
  intro hab
  have hsat : ∀ x y, quotientMk x = quotientMk y → (x ∈ setLF h₂ ↔ y ∈ setLF h₂) :=
    fun x y hxy => setLF_symmetryInvariant h₂ x y ((quotientMk_eq_iff x y).mp hxy)
  have hQ : IsClopen (quotientMk '' setLF h₂) :=
    isClopen_image_of_saturated quotientMk_quotientMap hsat (isClopen_setLF h₂)
  have hcc := hQ.connectedComponent_subset (x := quotientMk a) ⟨a, ha, rfl⟩
  have hbmem : quotientMk b ∈ connectedComponent (quotientMk a) := by
    rw [ConnectedComponents.coe_eq_coe] at hab
    rw [hab]
    exact mem_connectedComponent
  obtain ⟨c, hc, hcb⟩ := hcc hbmem
  exact hb ((hsat c b hcb).mp hc)

/-- A star first layer is never a low fork. -/
theorem not_lowFork_of_starForm (net : Network 4 6 h₂) (h : StarForm net) :
    ¬ LowForkForm net := by
  obtain ⟨p, q, hc⟩ := coneS_of_starForm net h
  exact not_lowFork_of_inv net p q (not_inv_of_coneS hc)

end MaxCaterpillar.Fiber.WipStar66
