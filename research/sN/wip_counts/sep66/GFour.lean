import research.sN.wip_counts.sep66.GRoots
import research.sN.wip_counts.sep66.GForms
import MaxCaterpillar.Fiber.Count65.FourRootClassification

/-! # The four-root stratum for an arbitrary second width

Generalization of `RootNetworkData`, `RootNetworkBridge`, `FourRootCompletion`,
`TwoInvariantPairing.PairedWallForm` and `four_root_first_matrix_cases` from
`Network 4 6 5` to `Network 4 6 h₂`.  Nothing here uses the second width.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MaxCaterpillar.Fiber.WipSep66

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Count65
open MaxCaterpillar.Fiber.Count65.RootFrames

variable {h₂ : ℕ}

theorem network_four_invariant_root_dataG (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hcard : (invRows net).card = 4)
    (hroot : ∀ j, (∑ i, net.W₁ j i) = 0 → IsCoordinateRoot (net.W₁ j)) :
    ∃ e : Fin 4 ≃ invRows net,
      ∃ r : Fin 4 → Root, ∃ s : Fin 4 → ℝ,
        (∀ j, (r j).1 ≠ (r j).2) ∧ (∀ j, 0 < s j) ∧
        (∀ j, net.W₁ (e j).val = s j • row (r j)) ∧
        ((Finset.univ.image r).card = 4 ∧ NoLoops (Finset.univ.image r) ∧
          CoversTriples (Finset.univ.image r) ∧ Factors (Finset.univ.image r)) := by
  classical
  obtain ⟨e, ell, Phi, hf, _, _, _, hsum, hcover, _⟩ :=
    four_feature_factorizationG net hnet hcard
  have hr : ∀ j : Fin 4, ∃ p : Root, p.1 ≠ p.2 ∧
      ∃ c : ℝ, 0 < c ∧ net.W₁ (e j).val = c • row p :=
    fun j => hroot (e j).val (hsum j)
  choose r hloop s hs hrows using hr
  refine ⟨e, r, s, hloop, hs, hrows, ?_⟩
  apply scaled_root_frame_properties (fun j => net.W₁ (e j).val) ell Phi hf hcover
    r s hloop hs hrows
  intro j k hjk c hc
  apply net.first_rows_not_pos_proportional_of_max4_six hnet _ hc
  intro he
  exact hjk (e.injective (Subtype.ext he))

theorem network_four_root_directionsG (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hcard : (invRows net).card = 4)
    (hroot : ∀ j, (∑ i, net.W₁ j i) = 0 →
      (nonzeroCoordinates (net.W₁ j)).card = 2) :
    ∃ q : Equiv.Perm (Fin 4),
      (∀ j, (∑ i, net.W₁ j i) = 0 →
        ∃ a ∈ pairedFrame q, ∃ c : ℝ, 0 < c ∧ net.W₁ j = c • row a) ∨
      (∀ j, (∑ i, net.W₁ j i) = 0 →
        ∃ a ∈ starFrame q, ∃ c : ℝ, 0 < c ∧ net.W₁ j = c • row a) := by
  classical
  obtain ⟨e, r, s, hl, hs, hr, hc, hn, hcov, hf⟩ :=
    network_four_invariant_root_dataG net hnet hcard
      (fun j hj => positive_root_of_support_two _ hj (hroot j hj))
  obtain ⟨p, hp, hpF⟩ := four_roots_normal_form _ hc hn hcov hf
  let q : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective p ⟨hp, Finite.surjective_of_injective hp⟩
  have hcover : ∀ j, (∑ i, net.W₁ j i) = 0 →
      ∃ a ∈ Finset.univ.image r, ∃ c : ℝ, 0 < c ∧ net.W₁ j = c • row a := by
    intro j hj
    have hjm : j ∈ invRows net := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    obtain ⟨k, hk⟩ := e.surjective ⟨j, hjm⟩
    have hkv : (e k).val = j := congrArg Subtype.val hk
    refine ⟨r k, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, s k, hs k, ?_⟩
    rw [← hkv]
    exact hr k
  refine ⟨q, ?_⟩
  rcases hpF with hpaired | hstar
  · left
    simpa only [hpaired] using hcover
  · right
    simpa only [hstar] using hcover

/-- All four-root star dictionaries complete to the star endpoint `r = 1`. -/
theorem star_form_of_root_frameG (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hcard : (invRows net).card = 4) (q : Equiv.Perm (Fin 4))
    (hroots : ∀ j, (∑ i, net.W₁ j i) = 0 →
      ∃ a ∈ starFrame q, ∃ c : ℝ, 0 < c ∧ net.W₁ j = c • row a) :
    StarForm net := by
  classical
  have hf3 : (3 : Fin 4).val = 3 := rfl
  let x : Point 4 := fun i => if i=q 2 then 0 else if i=q 0 then -2 else -1
  have htop : x (q 2) = Maximum 4 x := by
    have hx : x (q 2) = 0 := by simp [x]
    have hm : Maximum 4 x = 0 := Maximum_eq_of x 0 (q 2) hx (by
      intro i
      dsimp [x]
      split_ifs <;> norm_num)
    rw [hx,hm]
  have hinactive : ∀ j, (∑ i, net.W₁ j i) = 0 → lin (net.W₁ j) x < 0 := by
    intro j hj
    obtain ⟨a,ha,c,hc,he⟩ := hroots j hj
    rw [he,lin_smul_left]
    apply mul_neg_of_pos_of_neg hc
    simp only [starFrame,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;>
      rw [lin_row] <;>
      simp only [x,q.injective.eq_iff] <;>
      norm_num [Fin.ext_iff,hf3]
  obtain ⟨p,n,cp,cm,hpn,hcp,hcm,hp,hn,hother⟩ :=
    FrameTransport.coordinate_carrier_completion net hnet hcard (q 2) x htop hinactive
  let A : Fin 6 → Point 4 := fun j i => Star65.firstRows 1 j (q.symm i)
  have hA0 : A 0 = row (q 0,q 1) := by
    funext i
    obtain ⟨k,rfl⟩ := q.surjective i
    fin_cases k <;> norm_num [A,Star65.firstRows,row,q.injective.eq_iff,Fin.ext_iff,hf3] <;> rfl
  have hA1 : A 1 = row (q 1,q 2) := by
    funext i
    obtain ⟨k,rfl⟩ := q.surjective i
    fin_cases k <;> norm_num [A,Star65.firstRows,row,q.injective.eq_iff,Fin.ext_iff,hf3] <;> rfl
  have hA2 : A 2 = row (q 3,q 2) := by
    funext i
    obtain ⟨k,rfl⟩ := q.surjective i
    fin_cases k <;> norm_num [A,Star65.firstRows,row,q.injective.eq_iff,Fin.ext_iff,hf3] <;> rfl
  have hA3 : A 3 = row (q 0,q 2) := by
    funext i
    obtain ⟨k,rfl⟩ := q.surjective i
    fin_cases k <;> norm_num [A,Star65.firstRows,row,q.injective.eq_iff,Fin.ext_iff,hf3] <;> rfl
  have hF4 : Star65.firstRows 1 4 = ![0,0,1,0] := rfl
  have hF5 : Star65.firstRows 1 5 = ![0,0,-1,0] := rfl
  have hA4 : A 4 = unitVec (q 2) := by
    funext i
    change Star65.firstRows 1 4 (q.symm i) = _
    rw [hF4]
    obtain ⟨k,rfl⟩ := q.surjective i
    fin_cases k <;> norm_num [unitVec,q.injective.eq_iff,Fin.ext_iff,hf3]
  have hA5 : A 5 = -unitVec (q 2) := by
    funext i
    change Star65.firstRows 1 5 (q.symm i) = _
    rw [hF5]
    obtain ⟨k,rfl⟩ := q.surjective i
    fin_cases k <;> norm_num [unitVec,q.injective.eq_iff,Fin.ext_iff,hf3]
  have hcover : ∀ j, ∃ k, ∃ c : ℝ, 0 < c ∧ net.W₁ j = c • A k := by
    intro j
    by_cases hj : (∑ i, net.W₁ j i) = 0
    · obtain ⟨a,ha,c,hc,he⟩ := hroots j hj
      simp only [starFrame,Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨0,c,hc,he.trans (congrArg (fun v => c • v) hA0.symm)⟩
      · exact ⟨1,c,hc,he.trans (congrArg (fun v => c • v) hA1.symm)⟩
      · exact ⟨2,c,hc,he.trans (congrArg (fun v => c • v) hA2.symm)⟩
      · exact ⟨3,c,hc,he.trans (congrArg (fun v => c • v) hA3.symm)⟩
    · by_cases hjp : j=p
      · subst j
        exact ⟨4,cp,hcp,hp.trans (congrArg (fun v => cp • v) hA4.symm)⟩
      · have hjn : j=n := by
          by_contra hne
          exact hj ((hother j).mpr ⟨hjp,hne⟩)
        subst j
        exact ⟨5,cm,hcm,hn.trans (congrArg (fun v => cm • v) hA5.symm)⟩
  obtain ⟨s,hs,P,hrows⟩ := first_matrix_of_positive_ray_cover net hnet A hcover
  refine ⟨1,by norm_num,by norm_num,s,hs,P,q.symm,?_⟩
  intro j i
  exact congrFun (hrows j) i

/-- The paired-wall four-root frame completes to the paired first matrix. -/
theorem pairedForm_of_four_invariant_paired_frameG
    (net : Network 4 6 h₂) (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hcard : (Finset.univ.filter fun j => (∑ i, net.W₁ j i) = 0).card = 4)
    (q : Equiv.Perm (Fin 4))
    (hroots : ∀ j, (∑ i, net.W₁ j i) = 0 →
      ∃ r ∈ RootFrames.pairedFrame (q : Fin 4 → Fin 4),
        ∃ c : ℝ, 0 < c ∧ net.W₁ j = c • RootFrames.row r) :
    PairedForm net := by
  classical
  obtain ⟨p,n,t,hpn,ht,hp,hn,hnp,hother⟩ :=
    max4_four_invariant_rows_have_opposite_carriers net hnet hcard
  have hplane := paired_wall_actual_carrier_plane net hnet hcard q hroots
  let A : ℝ := net.W₁ p (q 1)
  let B : ℝ := net.W₁ p (q 3)
  let M : Fin 6 → Point 4 := fun j i => pairedRows A B 1 (-1) j (q.symm i)
  have hf3 : (3 : Fin 4).val = 3 := rfl
  have pullback (r : Fin 6) (a b : Fin 4)
      (hr : pairedRows A B 1 (-1) r = RootFrames.row (a,b)) :
      M r = RootFrames.row (q a,q b) := by
    funext i
    obtain ⟨k,rfl⟩ := q.surjective i
    simp only [M,Equiv.symm_apply_apply,hr,RootFrames.row,q.injective.eq_iff]
  have hmodel₀ : M 0 = RootFrames.row (q 0,q 1) := by
    apply pullback
    change ![(1:ℝ),-1,0,0] = RootFrames.row (0,1)
    funext i
    fin_cases i <;> norm_num [RootFrames.row,Fin.ext_iff,hf3,Fin.coe_ofNat_eq_mod,
      Fin.ofNat,Fin.ofNat',Fin.ofNat'']
  have hmodel₁ : M 1 = RootFrames.row (q 2,q 3) := by
    apply pullback
    change ![(0:ℝ),0,1,-1] = RootFrames.row (2,3)
    funext i
    fin_cases i <;> norm_num [RootFrames.row,Fin.ext_iff,hf3,Fin.coe_ofNat_eq_mod,
      Fin.ofNat,Fin.ofNat',Fin.ofNat'']
  have hmodel₄ : M 4 = RootFrames.row (q 1,q 3) := by
    apply pullback
    change ![(0:ℝ),1,0,-1] = RootFrames.row (1,3)
    funext i
    fin_cases i <;> norm_num [RootFrames.row,Fin.ext_iff,hf3,Fin.coe_ofNat_eq_mod,
      Fin.ofNat,Fin.ofNat',Fin.ofNat'']
  have hmodel₅ : M 5 = RootFrames.row (q 3,q 1) := by
    apply pullback
    change ![(0:ℝ),-1,0,-(-1)] = RootFrames.row (3,1)
    funext i
    fin_cases i <;> norm_num [RootFrames.row,Fin.ext_iff,hf3,Fin.coe_ofNat_eq_mod,
      Fin.ofNat,Fin.ofNat',Fin.ofNat'']
  have hrow₂ : pairedRows A B 1 (-1) 2 = ![0,A,0,B] := rfl
  have hrow₃ : pairedRows A B 1 (-1) 3 = ![0,-A,0,-B] := rfl
  have hcarrier : net.W₁ p = M 2 := by
    funext i
    obtain ⟨k,rfl⟩ := q.surjective i
    simp only [M,Equiv.symm_apply_apply,hrow₂]
    fin_cases k
    · change net.W₁ p (q 0) = 0
      exact hplane p (ne_of_gt hp) (q 0)
        (q.injective.ne (by decide)) (q.injective.ne (by decide))
    · rfl
    · change net.W₁ p (q 2) = 0
      exact hplane p (ne_of_gt hp) (q 2)
        (q.injective.ne (by decide)) (q.injective.ne (by decide))
    · rfl
  have hnegative : net.W₁ n = t • M 3 := by
    rw [hnp,hcarrier]
    funext i
    obtain ⟨k,rfl⟩ := q.surjective i
    simp only [Pi.smul_apply,smul_eq_mul,M,Equiv.symm_apply_apply,hrow₂,hrow₃]
    fin_cases k
    · change (-t) * 0 = t * 0
      ring
    · change (-t) * A = t * (-A)
      ring
    · change (-t) * 0 = t * 0
      ring
    · change (-t) * B = t * (-B)
      ring
  have hsum : (∑ i, net.W₁ p i) = A + B := by
    rw [← Fintype.sum_equiv q (fun i => net.W₁ p (q i)) (net.W₁ p) (fun _ => rfl)]
    have hp₀ := hplane p (ne_of_gt hp) (q 0)
      (q.injective.ne (by decide)) (q.injective.ne (by decide))
    have hp₂ := hplane p (ne_of_gt hp) (q 2)
      (q.injective.ne (by decide)) (q.injective.ne (by decide))
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change net.W₁ p (q 0) + (net.W₁ p (q 1) + (net.W₁ p (q 2) + net.W₁ p (q 3))) = A + B
    simp [hp₀,hp₂,A,B]
  have hdet : A * (-1) - B * 1 ≠ 0 := by
    rw [hsum] at hp
    nlinarith only [hp]
  have hcover : ∀ j, ∃ k, ∃ c : ℝ, 0 < c ∧ net.W₁ j = c • M k := by
    intro j
    by_cases hj : (∑ i, net.W₁ j i) = 0
    · obtain ⟨r,hr,c,hc,he⟩ := hroots j hj
      simp only [RootFrames.pairedFrame,Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨0,c,hc,by rw [hmodel₀]; exact he⟩
      · exact ⟨1,c,hc,by rw [hmodel₁]; exact he⟩
      · exact ⟨4,c,hc,by rw [hmodel₄]; exact he⟩
      · exact ⟨5,c,hc,by rw [hmodel₅]; exact he⟩
    · by_cases hjp : j = p
      · subst j
        exact ⟨2,1,one_pos,by simpa using hcarrier⟩
      · have hjn : j = n := by
          by_contra hjn
          exact hj (hother j hjp hjn)
        subst j
        exact ⟨3,t,ht,hnegative⟩
  obtain ⟨s,hs,e,he⟩ := first_matrix_of_positive_ray_cover net hnet M hcover
  refine ⟨A,B,1,-1,hdet,s,hs,e,q.symm,?_⟩
  intro j i
  exact congrFun (he j) i

/-- Four actual invariant coordinate-difference rows: paired sector or star endpoint
(any second width). -/
theorem four_root_formsG (net : Network 4 6 h₂)
    (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hcard : (invRows net).card = 4)
    (hroot : ∀ j, (∑ i, net.W₁ j i) = 0 →
      (nonzeroCoordinates (net.W₁ j)).card = 2) :
    PairedForm net ∨ StarForm net := by
  obtain ⟨q, hpaired | hstar⟩ := network_four_root_directionsG net hnet hcard hroot
  · exact Or.inl (pairedForm_of_four_invariant_paired_frameG net hnet hcard q hpaired)
  · exact Or.inr (star_form_of_root_frameG net hnet hcard q hstar)

#print axioms four_root_formsG
end MaxCaterpillar.Fiber.WipSep66
