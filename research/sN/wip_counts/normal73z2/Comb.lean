import MaxCaterpillar.Frontier.Basic

/-! # A finite cancellation lemma for the cross tie cones

Points `v` of `ℝ⁴` with coordinate sum `-1`, indexed by a perfect matching `{p,q}, {r,s}`
(the cross pairs are `{p,r}, {p,s}, {q,r}, {q,s}`). `Partner S v c d` says: if `v` has a
negative coordinate at `c` or `d`, then another point of `S` has the same coordinates at `c`
and `d`. If every point of `S` has partners for all four cross pairs, `S` has at most five
points and at most three of them are outer (`v p ≠ 0` or `v r ≠ 0`), then `S` is empty
(`comb_empty`). An inner point forces six distinct points; an outer-only `S` forces a third
point to coincide with the first.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipNormal73z2

open MaxCaterpillar.Frontier

/-- The partner property of `v ∈ S` for the coordinate pair `c, d`. -/
def Partner (S : Finset (Point 4)) (v : Point 4) (c d : Fin 4) : Prop :=
  v c < 0 ∨ v d < 0 → ∃ w ∈ S, w ≠ v ∧ w c = v c ∧ w d = v d

lemma pt_ext (p q r s : Fin 4) (hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s)
    {v w : Point 4} (h1 : v p = w p) (h2 : v q = w q) (h3 : v r = w r)
    (h4 : v s = w s) : v = w := by
  funext i
  rcases hcov i with rfl | rfl | rfl | rfl <;> assumption

lemma ne_of_coord {v w : Point 4} (i : Fin 4) (h : v i ≠ w i) : v ≠ w := by
  rintro rfl
  exact h rfl

lemma card_six (S : Finset (Point 4)) (a b c d e f : Point 4) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) (hf : f ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    6 ≤ S.card := by
  classical
  have hsub : ({a, b, c, d, e, f} : Finset (Point 4)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have h6 : ({a, b, c, d, e, f} : Finset (Point 4)).card = 6 := by
    rw [Finset.card_insert_of_not_mem (by simp [hab, hac, had, hae, haf]),
      Finset.card_insert_of_not_mem (by simp [hbc, hbd, hbe, hbf]),
      Finset.card_insert_of_not_mem (by simp [hcd, hce, hcf]),
      Finset.card_insert_of_not_mem (by simp [hde, hdf]),
      Finset.card_doubleton hef]
  rw [← h6]
  exact Finset.card_le_of_subset hsub

/-- An inner point (zero `p` and `r` coordinates) forces six distinct points. -/
lemma comb_inner (p q r s : Fin 4) (hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s)
    (S : Finset (Point 4)) (hsum : ∀ v ∈ S, v p + v q + v r + v s = -1)
    (hP : ∀ v ∈ S, Partner S v p r ∧ Partner S v p s ∧ Partner S v q r ∧ Partner S v q s)
    (hcard : S.card ≤ 5) (I : Point 4) (hI : I ∈ S) (hIp : I p = 0) (hIr : I r = 0) :
    False := by
  have sI := hsum I hI
  -- partner of `I` for `{q,s}`
  obtain ⟨Q, hQ, hQI, hQq, hQs⟩ := (hP I hI).2.2.2
    (by by_contra h; push_neg at h; linarith [h.1, h.2])
  have sQ := hsum Q hQ
  have hQp : Q p ≠ 0 := by
    intro h0
    apply hQI
    exact pt_ext p q r s hcov (by rw [h0, hIp]) hQq (by linarith) hQs
  -- partner of `Q` for `{p,r}`
  obtain ⟨R, hR, hRQ, hRp, hRr⟩ := (hP Q hQ).1
    (by rcases lt_or_gt_of_ne hQp with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith))
  have sR := hsum R hR
  have hRqs : ¬ (R q = I q ∧ R s = I s) := by
    rintro ⟨h1, h2⟩
    exact hRQ (pt_ext p q r s hcov hRp (by rw [h1, hQq]) hRr (by rw [h2, hQs]))
  -- partner of `R` for `{q,s}`
  obtain ⟨U, hU, hUR, hUq, hUs⟩ := (hP R hR).2.2.2
    (by by_contra h; push_neg at h; linarith [h.1, h.2])
  have hIQ : I ≠ Q := fun h => hQI h.symm
  have hIR : I ≠ R := by
    intro h; apply hQp; rw [← hRp, ← h, hIp]
  have hIU : I ≠ U := by
    intro h; apply hRqs; rw [← hUq, ← hUs, ← h]; exact ⟨rfl, rfl⟩
  have hQR : Q ≠ R := fun h => hRQ h.symm
  have hQU : Q ≠ U := by
    intro h; apply hRqs; rw [← hUq, ← hUs, ← h, hQq, hQs]; exact ⟨rfl, rfl⟩
  have hRU : R ≠ U := fun h => hUR h.symm
  rcases lt_or_le (I q) 0 with hIq | hIq
  · -- partner of `I` for `{q,r}`
    obtain ⟨T, hT, hTI, hTq, hTr⟩ := (hP I hI).2.2.1 (Or.inl hIq)
    have sT := hsum T hT
    have hTp : T p ≠ 0 := by
      intro h0
      apply hTI
      exact pt_ext p q r s hcov (by rw [h0, hIp]) hTq hTr (by linarith)
    obtain ⟨V, hV, hVT, hVq, hVs⟩ := (hP T hT).2.2.2 (Or.inl (by rw [hTq]; exact hIq))
    have hTs : T s ≠ I s := by
      intro h; apply hTp; linarith
    refine absurd (card_six S I Q R T U V hI hQ hR hT hU hV hIQ hIR (fun h => hTI h.symm) hIU
      ?_ hQR ?_ hQU ?_ ?_ hRU ?_ ?_ (fun h => hVT h.symm) ?_) (not_le.2 (Nat.lt_succ_of_le hcard))
    · intro h; apply hTs; rw [← hVs, ← h]
    · intro h; apply hQp; have := congrFun h r; rw [hTr] at this; linarith
    · intro h; apply hTs; rw [← hVs, ← h, hQs]
    · intro h; apply hQp; have := congrFun h r; rw [hTr, hRr] at this; linarith
    · intro h
      apply hTs
      have e1 : R q = I q := by rw [h, hVq, hTq]
      have e2 : R s = T s := by rw [h, hVs]
      linarith
    · intro h
      apply hRqs
      have e1 : R q = I q := by rw [← hUq, ← h, hTq]
      exact ⟨e1, by linarith⟩
    · intro h
      apply hTs
      have e1 : R q = I q := by rw [← hUq, h, hVq, hTq]
      have e2 : R s = T s := by rw [← hUs, h, hVs]
      linarith
  · have hIs : I s < 0 := by linarith
    -- partner of `I` for `{p,s}`
    obtain ⟨T, hT, hTI, hTp, hTs⟩ := (hP I hI).2.1 (Or.inr hIs)
    have sT := hsum T hT
    have hTr : T r ≠ 0 := by
      intro h0
      apply hTI
      exact pt_ext p q r s hcov hTp (by linarith) (by rw [h0, hIr]) hTs
    obtain ⟨V, hV, hVT, hVq, hVs⟩ := (hP T hT).2.2.2 (Or.inr (by rw [hTs]; exact hIs))
    have hTq : T q ≠ I q := by
      intro h; apply hTr; linarith
    refine absurd (card_six S I Q R T U V hI hQ hR hT hU hV hIQ hIR (fun h => hTI h.symm) hIU
      ?_ hQR ?_ hQU ?_ ?_ hRU ?_ ?_ (fun h => hVT h.symm) ?_) (not_le.2 (Nat.lt_succ_of_le hcard))
    · intro h; apply hTq; rw [← hVq, ← h]
    · intro h; apply hQp; rw [h, hTp, hIp]
    · intro h; apply hTq; rw [← hVq, ← h, hQq]
    · intro h; apply hQp; rw [← hRp, h, hTp, hIp]
    · intro h
      apply hTq
      have e1 : R q = T q := by rw [h, hVq]
      have e2 : R s = I s := by rw [h, hVs, hTs]
      linarith
    · intro h
      apply hRqs
      have e2 : R s = I s := by rw [← hUs, ← h, hTs]
      exact ⟨by linarith, e2⟩
    · intro h
      apply hTq
      have e1 : R q = T q := by rw [← hUq, h, hVq]
      have e2 : R s = I s := by rw [← hUs, h, hVs, hTs]
      linarith

/-- An outer-only set with at most three points cannot satisfy the partner property at a
negative coordinate `c` (partners through `d1` and through `d2`). -/
lemma comb_outer_aux (S : Finset (Point 4)) (c c' d1 d2 : Fin 4) (h1 : c ≠ c') (h2 : c ≠ d1)
    (h3 : c ≠ d2) (h4 : c' ≠ d1) (h5 : c' ≠ d2) (h6 : d1 ≠ d2)
    (hcov4 : ∀ i : Fin 4, i = c ∨ i = c' ∨ i = d1 ∨ i = d2)
    (hsum : ∀ v ∈ S, v c + v c' + v d1 + v d2 = -1) (hcard : S.card ≤ 3)
    (hPX : ∀ v ∈ S, v c < 0 → ∃ w ∈ S, w ≠ v ∧ w c = v c ∧ w d1 = v d1)
    (hPY : ∀ v ∈ S, v c < 0 → ∃ w ∈ S, w ≠ v ∧ w c = v c ∧ w d2 = v d2)
    (v : Point 4) (hv : v ∈ S) (hvc : v c < 0) : False := by
  classical
  obtain ⟨X, hX, hXv, hXc, hXd1⟩ := hPX v hv hvc
  obtain ⟨Y, hY, hYv, hYc, hYd2⟩ := hPY v hv hvc
  have sv := hsum v hv
  have sX := hsum X hX
  have sY := hsum Y hY
  have hXd2 : X d2 ≠ v d2 := by
    intro e
    exact hXv (pt_ext c c' d1 d2 hcov4 hXc (by linarith) hXd1 e)
  have hXY : X ≠ Y := by
    intro e
    apply hXd2
    rw [e, hYd2]
  have hS : S = {v, X, Y} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_not_mem (by simp [Ne.symm hXv, Ne.symm hYv]),
        Finset.card_doubleton hXY]
      exact hcard
  obtain ⟨Z, hZ, hZX, hZc, hZd2⟩ := hPY X hX (by rw [hXc]; exact hvc)
  rw [hS] at hZ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
  rcases hZ with rfl | rfl | rfl
  · exact hXd2 hZd2.symm
  · exact hZX rfl
  · exact hXd2 (by rw [← hZd2, hYd2])

/-- **The finite cancellation lemma.** -/
theorem comb_empty (p q r s : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) (hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s)
    (S : Finset (Point 4)) (hsum : ∀ v ∈ S, v p + v q + v r + v s = -1)
    (hP : ∀ v ∈ S, Partner S v p r ∧ Partner S v p s ∧ Partner S v q r ∧ Partner S v q s)
    (hcard : S.card ≤ 5)
    (hout : (S.filter fun v => ¬ (v p = 0 ∧ v r = 0)).card ≤ 3) : S = ∅ := by
  classical
  by_contra hne
  obtain ⟨v, hv⟩ := Finset.nonempty_of_ne_empty hne
  have hall : ∀ w ∈ S, ¬ (w p = 0 ∧ w r = 0) := fun w hw hin =>
    comb_inner p q r s hcov S hsum hP hcard w hw hin.1 hin.2
  have hfil : (S.filter fun v => ¬ (v p = 0 ∧ v r = 0)) = S :=
    Finset.filter_true_of_mem hall
  rw [hfil] at hout
  have sv := hsum v hv
  have hcov' : ∀ (a b c d : Fin 4), (a = p ∧ b = q ∧ c = r ∧ d = s) ∨
      (a = q ∧ b = p ∧ c = r ∧ d = s) ∨ (a = r ∧ b = s ∧ c = p ∧ d = q) ∨
      (a = s ∧ b = r ∧ c = p ∧ d = q) → ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d := by
    intro a b c d hh i
    rcases hh with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ <;> rcases hcov i with rfl | rfl | rfl | rfl <;> simp
  rcases lt_or_le (v p) 0 with h0 | h0
  · refine comb_outer_aux S p q r s hpq hpr hps hqr hqs hrs
      (hcov' p q r s (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) hsum hout
      (fun w hw hc => ?_) (fun w hw hc => ?_) v hv h0
    · exact (hP w hw).1 (Or.inl hc)
    · exact (hP w hw).2.1 (Or.inl hc)
  rcases lt_or_le (v q) 0 with h1 | h1
  · refine comb_outer_aux S q p r s hpq.symm hqr hqs hpr hps hrs
      (hcov' q p r s (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
      (fun w hw => by linarith [hsum w hw]) hout
      (fun w hw hc => ?_) (fun w hw hc => ?_) v hv h1
    · exact (hP w hw).2.2.1 (Or.inl hc)
    · exact (hP w hw).2.2.2 (Or.inl hc)
  rcases lt_or_le (v r) 0 with h2 | h2
  · refine comb_outer_aux S r s p q hrs hpr.symm hqr.symm hps.symm hqs.symm hpq
      (hcov' r s p q (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))
      (fun w hw => by linarith [hsum w hw]) hout
      (fun w hw hc => ?_) (fun w hw hc => ?_) v hv h2
    · obtain ⟨u, hu, hne', e1, e2⟩ := (hP w hw).1 (Or.inr hc)
      exact ⟨u, hu, hne', e2, e1⟩
    · obtain ⟨u, hu, hne', e1, e2⟩ := (hP w hw).2.2.1 (Or.inr hc)
      exact ⟨u, hu, hne', e2, e1⟩
  rcases lt_or_le (v s) 0 with h3 | h3
  · refine comb_outer_aux S s r p q hrs.symm hps.symm hqs.symm hpr.symm hqr.symm hpq
      (hcov' s r p q (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))))
      (fun w hw => by linarith [hsum w hw]) hout
      (fun w hw hc => ?_) (fun w hw hc => ?_) v hv h3
    · obtain ⟨u, hu, hne', e1, e2⟩ := (hP w hw).2.1 (Or.inr hc)
      exact ⟨u, hu, hne', e2, e1⟩
    · obtain ⟨u, hu, hne', e1, e2⟩ := (hP w hw).2.2.2 (Or.inr hc)
      exact ⟨u, hu, hne', e2, e1⟩
  linarith


end MaxCaterpillar.Fiber.WipNormal73z2
