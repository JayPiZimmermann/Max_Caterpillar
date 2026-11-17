import research.sN.wip_counts.code73.PermA

/-! # Hidden permutations negating a code row or swapping the code pairs -/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipCode73

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber BigOperators

/-! ## Hidden permutations -/

lemma net_ext (n n' : Network 4 7 3) (h1 : n.W₁ = n'.W₁) (h2 : n.b₁ = n'.b₁)
    (h3 : n.W₂ = n'.W₂) (h4 : n.b₂ = n'.b₂) (h5 : n.w₃ = n'.w₃) (h6 : n.b₃ = n'.b₃) :
    n = n' := by
  cases n
  cases n'
  simp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6
  rfl

theorem qc_eq_of_perm (net net' : ExactFiber 4 7 3) (p : Equiv.Perm (Fin 7))
    (h : permuteHidden net.val p (Equiv.refl _) = net'.val) : qc net = qc net' := by
  have hs := quotientMk_eq_of_step (SymmetryStep.hidden net p (Equiv.refl _))
  have e : permuteHiddenFiber p (Equiv.refl _) net = net' := Subtype.ext h
  unfold qc
  rw [hs, e]

lemma perm_p7_W₂ (U U' : Code) (α β α' β' : ℝ) (r r' : Point 4) (g h : Fin 7 → ℝ)
    (p : Equiv.Perm (Fin 7)) (hc : (fun j => cmp α β (p j)) = cmp α' β') :
    (permuteHidden (p7 U α β r g h) p (Equiv.refl _)).W₂ =
      (p7 U' α' β' r' (fun j => g (p j)) (fun j => h (p j))).W₂ := by
  funext k j
  fin_cases k
  · show g (p j) = g (p j)
    rfl
  · show h (p j) = h (p j)
    rfl
  · show cmp α β (p j) = cmp α' β' j
    rw [← hc]

lemma perm_p7 (U U' : Code) (α β α' β' : ℝ) (r : Point 4) (g h : Fin 7 → ℝ)
    (p : Equiv.Perm (Fin 7)) (hc : (fun j => cmp α β (p j)) = cmp α' β')
    (hw : (fun j => rows U r (p j)) = rows U' r) :
    permuteHidden (p7 U α β r g h) p (Equiv.refl _) =
      p7 U' α' β' r (fun j => g (p j)) (fun j => h (p j)) := by
  refine net_ext _ _ ?_ ?_ (perm_p7_W₂ U U' α β α' β' r r g h p hc) ?_ ?_ ?_
  · show (fun j => rows U r (p j)) = rows U' r
    exact hw
  · funext j
    show (0 : Fin 7 → ℝ) (p j) = (0 : Fin 7 → ℝ) j
    rfl
  · funext k
    show (0 : Fin 3 → ℝ) k = (0 : Fin 3 → ℝ) k
    rfl
  · funext k
    show (![1, -1, 1] : Fin 3 → ℝ) k = (![1, -1, 1] : Fin 3 → ℝ) k
    rfl
  · show (0 : ℝ) = 0
    rfl

/-- Transport of the base identity along a hidden permutation, via exactness. -/
lemma baseId_perm {U U' : Code} {α β α' β' : ℝ} {r : Point 4} {g h : Fin 7 → ℝ}
    (p : Equiv.Perm (Fin 7)) (hc : (fun j => cmp α β (p j)) = cmp α' β')
    (hw : (fun j => rows U r (p j)) = rows U' r) (hd : Dual U α β) (hd' : Dual U' α' β')
    (hb : BaseId U r g h) : BaseId U' r (fun j => g (p j)) (fun j => h (p j)) := by
  apply baseId_of_exact hd'
  intro x
  rw [← perm_p7 U U' α β α' β' r g h p hc hw, permuteHidden_eval]
  exact p7_exact hd hb x

theorem qc_perm {U U' : Code} {α β α' β' : ℝ} {r : Point 4} {g h : Fin 7 → ℝ}
    (p : Equiv.Perm (Fin 7)) (hc : (fun j => cmp α β (p j)) = cmp α' β')
    (hw : (fun j => rows U r (p j)) = rows U' r) (hd : Dual U α β) (hd' : Dual U' α' β')
    (hb : BaseId U r g h) (hb' : BaseId U' r (fun j => g (p j)) (fun j => h (p j))) :
    qc (P U α β r g h hd hb) = qc (P U' α' β' r (fun j => g (p j)) (fun j => h (p j)) hd' hb') :=
  qc_eq_of_perm _ _ p (perm_p7 U U' α β α' β' r g h p hc hw)

lemma baseId_p23 {U : Code} {r : Point 4} {g h : Fin 7 → ℝ} (hdet : cdet U ≠ 0)
    (hb : BaseId U r g h) : BaseId (neg0 U) r (fun j => g (p23 j)) (fun j => h (p23 j)) :=
  baseId_perm p23 (cmp_p23 _ _) (rows_p23 U r) (dual_kap hdet) (dual_neg0 (dual_kap hdet)) hb

lemma baseId_p45 {U : Code} {r : Point 4} {g h : Fin 7 → ℝ} (hdet : cdet U ≠ 0)
    (hb : BaseId U r g h) : BaseId (neg1 U) r (fun j => g (p45 j)) (fun j => h (p45 j)) :=
  baseId_perm p45 (cmp_p45 _ _) (rows_p45 U r) (dual_kap hdet) (dual_neg1 (dual_kap hdet)) hb

lemma baseId_pSw {U : Code} {r : Point 4} {g h : Fin 7 → ℝ} (hdet : cdet U ≠ 0)
    (hb : BaseId U r g h) : BaseId (swp U) r (fun j => g (pSw j)) (fun j => h (pSw j)) :=
  baseId_perm pSw (cmp_pSw _ _) (rows_pSw U r) (dual_kap hdet) (dual_swp (dual_kap hdet)) hb

theorem qc_p23 {U : Code} {α β : ℝ} {r : Point 4} {g h : Fin 7 → ℝ} (hd : Dual U α β)
    (hb : BaseId U r g h) (hb' : BaseId (neg0 U) r (fun j => g (p23 j)) (fun j => h (p23 j))) :
    qc (P U α β r g h hd hb) = qc (P (neg0 U) (-α) β r _ _ (dual_neg0 hd) hb') :=
  qc_perm p23 (cmp_p23 _ _) (rows_p23 U r) hd (dual_neg0 hd) hb hb'

theorem qc_p45 {U : Code} {α β : ℝ} {r : Point 4} {g h : Fin 7 → ℝ} (hd : Dual U α β)
    (hb : BaseId U r g h) (hb' : BaseId (neg1 U) r (fun j => g (p45 j)) (fun j => h (p45 j))) :
    qc (P U α β r g h hd hb) = qc (P (neg1 U) α (-β) r _ _ (dual_neg1 hd) hb') :=
  qc_perm p45 (cmp_p45 _ _) (rows_p45 U r) hd (dual_neg1 hd) hb hb'

theorem qc_pSw {U : Code} {α β : ℝ} {r : Point 4} {g h : Fin 7 → ℝ} (hd : Dual U α β)
    (hb : BaseId U r g h) (hb' : BaseId (swp U) r (fun j => g (pSw j)) (fun j => h (pSw j))) :
    qc (P U α β r g h hd hb) = qc (P (swp U) β α r _ _ (dual_swp hd) hb') :=
  qc_perm pSw (cmp_pSw _ _) (rows_pSw U r) hd (dual_swp hd) hb hb'

end MaxCaterpillar.Fiber.WipCode73
