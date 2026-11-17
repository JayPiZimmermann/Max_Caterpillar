import research.sN.wip_counts.twogate73.Classify

/-! # twogate73 / C2Psi: the exceptional far-field functions (step `b1_classify`, 2nd attempt)

Labels `i, i'` (the frame pair `{p,q}`) and `j, j'` (the frame pair `{r,s}`). The four cross
walls are `Wa = {x_i' = x_j' ≥ x_i, x_j}`, `Wb = {x_i = x_j ≥ x_i', x_j'}`,
`Wc = {x_i = x_j' ≥ x_i', x_j}`, `Wd = {x_i' = x_j ≥ x_i, x_j'}`.

* `hook i j j' = σ(x_i - x_j) - σ(x_j' - x_j)` (case E1: `hook i j j'` and `hook i' j' j`
  vanish on `Wc` and `Wd`);
* `psiA i' j j' θ = σ(x_i' + θ x_j - (1+θ) x_j') - (1+θ) σ(x_j - x_j')` (case E2a, `θ > 0`);
* `psiB i i' j j' θ = σ(x_i' - θ x_i - (1-θ) x_j') - θ σ(x_i' - x_i) - (1-θ) σ(x_j - x_j')`
  (case E2b, `0 < θ < 1`);
* `psiC i i' j j' ρ = σ(x_i - x_j - ρ (x_i' - x_j')) - σ(x_i - x_j) - ρ σ(x_i - x_i')`
  (case E3, `ρ > 0`).

E2a, E2b, E3 vanish on the closed walls `Wa`, `Wc`, `Wd`. The `shift` lemmas give the slope
across each wall: the value at `y + ε e_a'` for a point `y` of the open wall with top pair
`{a', b'}`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber

lemma sh_self (x : Point 4) (u : Fin 4) (ε : ℝ) : (x + ε • unitVec u) u = x u + ε := by
  simp [unitVec]

lemma sh_ne (x : Point 4) {u v : Fin 4} (h : v ≠ u) (ε : ℝ) : (x + ε • unitVec u) v = x v := by
  simp [unitVec, h]

/-! ## E1 -/

/-- `σ(x_i - x_j) - σ(x_j' - x_j)`. -/
noncomputable def hook (i j j' : Fin 4) (x : Point 4) : ℝ := relu (x i - x j) - relu (x j' - x j)

lemma hook_zero1 {i j j' : Fin 4} {x : Point 4} (h1 : x i = x j') (h2 : x j ≤ x i) :
    hook i j j' x = 0 := by
  unfold hook
  rw [relu_of_nonneg (show (0:ℝ) ≤ x i - x j by linarith),
    relu_of_nonneg (show (0:ℝ) ≤ x j' - x j by linarith), h1]
  ring

lemma hook_zero2 {i j j' : Fin 4} {x : Point 4} (h1 : x i ≤ x j) (h2 : x j' ≤ x j) :
    hook i j j' x = 0 := by
  unfold hook
  rw [relu_of_nonpos (show x i - x j ≤ 0 by linarith),
    relu_of_nonpos (show x j' - x j ≤ 0 by linarith)]
  ring

lemma hook_shift_self {i j j' : Fin 4} (hij : i ≠ j) (hij' : i ≠ j') {x : Point 4}
    (h1 : x i = x j') (h2 : x j ≤ x i) {ε : ℝ} (hε : 0 ≤ ε) :
    hook i j j' (x + ε • unitVec i) = ε := by
  unfold hook
  rw [sh_self, sh_ne _ hij.symm, sh_ne _ hij'.symm,
    relu_of_nonneg (show (0:ℝ) ≤ x i + ε - x j by linarith),
    relu_of_nonneg (show (0:ℝ) ≤ x j' - x j by linarith), h1]
  ring

lemma hook_shift_other {i j j' u : Fin 4} (hi : i ≠ u) (hj : j ≠ u) (hj' : j' ≠ u)
    (x : Point 4) (ε : ℝ) : hook i j j' (x + ε • unitVec u) = hook i j j' x := by
  unfold hook
  rw [sh_ne _ hi, sh_ne _ hj, sh_ne _ hj']

lemma hook_diag (i j j' : Fin 4) (t : ℝ) : hook i j j' (diag t) = 0 := by
  unfold hook diag
  simp only [sub_self, relu_of_nonpos (le_refl (0:ℝ))]

/-! ## E2a -/

/-- `σ(x_i' + θ x_j - (1+θ) x_j') - (1+θ) σ(x_j - x_j')`. -/
noncomputable def psiA (i' j j' : Fin 4) (θ : ℝ) (x : Point 4) : ℝ :=
  relu (x i' + θ * x j - (1 + θ) * x j') - (1 + θ) * relu (x j - x j')

lemma psiA_zero_a {i' j j' : Fin 4} {θ : ℝ} (hθ : 0 ≤ θ) {x : Point 4} (h1 : x i' = x j')
    (h2 : x j ≤ x i') : psiA i' j j' θ x = 0 := by
  unfold psiA
  have : θ * (x j - x i') ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ (by linarith)
  rw [relu_of_nonpos (show x i' + θ * x j - (1 + θ) * x j' ≤ 0 by rw [← h1]; linarith),
    relu_of_nonpos (show x j - x j' ≤ 0 by linarith)]
  ring

lemma psiA_zero_c {i' j j' : Fin 4} {θ : ℝ} (hθ : 0 ≤ θ) {x : Point 4} (h1 : x i' ≤ x j')
    (h2 : x j ≤ x j') : psiA i' j j' θ x = 0 := by
  unfold psiA
  have : θ * (x j - x j') ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ (by linarith)
  rw [relu_of_nonpos (show x i' + θ * x j - (1 + θ) * x j' ≤ 0 by linarith),
    relu_of_nonpos (show x j - x j' ≤ 0 by linarith)]
  ring

lemma psiA_zero_d {i' j j' : Fin 4} {θ : ℝ} (hθ : 0 ≤ θ) {x : Point 4} (h1 : x i' = x j)
    (h2 : x j' ≤ x j) : psiA i' j j' θ x = 0 := by
  unfold psiA
  have : 0 ≤ (1 + θ) * (x j - x j') := mul_nonneg (by linarith) (by linarith)
  rw [relu_of_nonneg (show (0:ℝ) ≤ x i' + θ * x j - (1 + θ) * x j' by rw [h1]; linarith),
    relu_of_nonneg (show (0:ℝ) ≤ x j - x j' by linarith), h1]
  ring

lemma psiA_shift_a {i' j j' : Fin 4} (hij : i' ≠ j) (hij' : i' ≠ j') {θ : ℝ} (hθ : 0 < θ)
    {x : Point 4} (h1 : x i' = x j') (h2 : x j < x i') {ε : ℝ} (hε : 0 ≤ ε)
    (hεθ : ε ≤ θ * (x i' - x j)) : psiA i' j j' θ (x + ε • unitVec i') = 0 := by
  unfold psiA
  rw [sh_self, sh_ne _ hij.symm, sh_ne _ hij'.symm,
    relu_of_nonpos (show x i' + ε + θ * x j - (1 + θ) * x j' ≤ 0 by rw [← h1]; nlinarith),
    relu_of_nonpos (show x j - x j' ≤ 0 by linarith)]
  ring

lemma psiA_shift_d {i' j j' : Fin 4} (hij : i' ≠ j) (hij' : i' ≠ j') {θ : ℝ} (hθ : 0 ≤ θ)
    {x : Point 4} (h1 : x i' = x j) (h2 : x j' ≤ x j) {ε : ℝ} (hε : 0 ≤ ε) :
    psiA i' j j' θ (x + ε • unitVec i') = ε := by
  unfold psiA
  have : 0 ≤ (1 + θ) * (x j - x j') := mul_nonneg (by linarith) (by linarith)
  rw [sh_self, sh_ne _ hij.symm, sh_ne _ hij'.symm,
    relu_of_nonneg (show (0:ℝ) ≤ x i' + ε + θ * x j - (1 + θ) * x j' by rw [h1]; linarith),
    relu_of_nonneg (show (0:ℝ) ≤ x j - x j' by linarith), h1]
  ring

lemma psiA_shift_other {i' j j' u : Fin 4} (hi : i' ≠ u) (hj : j ≠ u) (hj' : j' ≠ u) (θ : ℝ)
    (x : Point 4) (ε : ℝ) : psiA i' j j' θ (x + ε • unitVec u) = psiA i' j j' θ x := by
  unfold psiA
  rw [sh_ne _ hi, sh_ne _ hj, sh_ne _ hj']

lemma psiA_diag (i' j j' : Fin 4) (θ t : ℝ) : psiA i' j j' θ (diag t) = 0 := by
  unfold psiA diag
  rw [show t + θ * t - (1 + θ) * t = 0 by ring]
  simp only [sub_self, mul_zero, relu_of_nonpos (le_refl (0:ℝ))]

/-! ## E2b -/

/-- `σ(x_i' - θ x_i - (1-θ) x_j') - θ σ(x_i' - x_i) - (1-θ) σ(x_j - x_j')`. -/
noncomputable def psiB (i i' j j' : Fin 4) (θ : ℝ) (x : Point 4) : ℝ :=
  relu (x i' - θ * x i - (1 - θ) * x j') - θ * relu (x i' - x i) - (1 - θ) * relu (x j - x j')

lemma psiB_zero_a {i i' j j' : Fin 4} {θ : ℝ} (hθ : 0 ≤ θ) {x : Point 4} (h1 : x i' = x j')
    (h2 : x i ≤ x i') (h3 : x j ≤ x i') : psiB i i' j j' θ x = 0 := by
  unfold psiB
  have : 0 ≤ θ * (x i' - x i) := mul_nonneg hθ (by linarith)
  rw [relu_of_nonneg (show (0:ℝ) ≤ x i' - θ * x i - (1 - θ) * x j' by rw [← h1]; linarith),
    relu_of_nonneg (show (0:ℝ) ≤ x i' - x i by linarith),
    relu_of_nonpos (show x j - x j' ≤ 0 by linarith), ← h1]
  ring

lemma psiB_zero_c {i i' j j' : Fin 4} {θ : ℝ} {x : Point 4} (h1 : x i = x j')
    (h2 : x i' ≤ x i) (h3 : x j ≤ x i) : psiB i i' j j' θ x = 0 := by
  unfold psiB
  rw [relu_of_nonpos (show x i' - θ * x i - (1 - θ) * x j' ≤ 0 by rw [← h1]; linarith),
    relu_of_nonpos (show x i' - x i ≤ 0 by linarith),
    relu_of_nonpos (show x j - x j' ≤ 0 by linarith)]
  ring

lemma psiB_zero_d {i i' j j' : Fin 4} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {x : Point 4}
    (h1 : x i' = x j) (h2 : x i ≤ x j) (h3 : x j' ≤ x j) : psiB i i' j j' θ x = 0 := by
  unfold psiB
  have e1 : 0 ≤ θ * (x j - x i) := mul_nonneg hθ0 (by linarith)
  have e2 : 0 ≤ (1 - θ) * (x j - x j') := mul_nonneg (by linarith) (by linarith)
  rw [relu_of_nonneg (show (0:ℝ) ≤ x i' - θ * x i - (1 - θ) * x j' by rw [h1]; linarith),
    relu_of_nonneg (show (0:ℝ) ≤ x i' - x i by linarith),
    relu_of_nonneg (show (0:ℝ) ≤ x j - x j' by linarith), h1]
  ring

lemma psiB_shift_a {i i' j j' : Fin 4} (hi : i ≠ i') (hj : j ≠ i') (hj' : j' ≠ i') {θ : ℝ}
    (hθ0 : 0 ≤ θ) {x : Point 4} (h1 : x i' = x j') (h2 : x i ≤ x i') (h3 : x j ≤ x i')
    {ε : ℝ} (hε : 0 ≤ ε) : psiB i i' j j' θ (x + ε • unitVec i') = (1 - θ) * ε := by
  unfold psiB
  have : 0 ≤ θ * (x i' - x i) := mul_nonneg hθ0 (by linarith)
  rw [sh_self, sh_ne _ hi, sh_ne _ hj, sh_ne _ hj',
    relu_of_nonneg (show (0:ℝ) ≤ x i' + ε - θ * x i - (1 - θ) * x j' by rw [← h1]; linarith),
    relu_of_nonneg (show (0:ℝ) ≤ x i' + ε - x i by linarith),
    relu_of_nonpos (show x j - x j' ≤ 0 by linarith), ← h1]
  ring

lemma psiB_shift_c {i i' j j' : Fin 4} (hi' : i' ≠ i) (hj : j ≠ i) (hj' : j' ≠ i) {θ : ℝ}
    (hθ0 : 0 ≤ θ) {x : Point 4} (h1 : x i = x j') (h2 : x i' ≤ x i) (h3 : x j ≤ x i)
    {ε : ℝ} (hε : 0 ≤ ε) : psiB i i' j j' θ (x + ε • unitVec i) = 0 := by
  unfold psiB
  have : 0 ≤ θ * ε := mul_nonneg hθ0 hε
  rw [sh_self, sh_ne _ hi', sh_ne _ hj, sh_ne _ hj',
    relu_of_nonpos (show x i' - θ * (x i + ε) - (1 - θ) * x j' ≤ 0 by rw [← h1]; linarith),
    relu_of_nonpos (show x i' - (x i + ε) ≤ 0 by linarith),
    relu_of_nonpos (show x j - x j' ≤ 0 by linarith)]
  ring

lemma psiB_shift_d {i i' j j' : Fin 4} (hi : i ≠ i') (hj : j ≠ i') (hj' : j' ≠ i') {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {x : Point 4} (h1 : x i' = x j) (h2 : x i ≤ x j)
    (h3 : x j' ≤ x j) {ε : ℝ} (hε : 0 ≤ ε) :
    psiB i i' j j' θ (x + ε • unitVec i') = (1 - θ) * ε := by
  unfold psiB
  have e1 : 0 ≤ θ * (x j - x i) := mul_nonneg hθ0 (by linarith)
  have e2 : 0 ≤ (1 - θ) * (x j - x j') := mul_nonneg (by linarith) (by linarith)
  rw [sh_self, sh_ne _ hi, sh_ne _ hj, sh_ne _ hj',
    relu_of_nonneg (show (0:ℝ) ≤ x i' + ε - θ * x i - (1 - θ) * x j' by rw [h1]; linarith),
    relu_of_nonneg (show (0:ℝ) ≤ x i' + ε - x i by linarith),
    relu_of_nonneg (show (0:ℝ) ≤ x j - x j' by linarith), h1]
  ring

lemma psiB_diag (i i' j j' : Fin 4) (θ t : ℝ) : psiB i i' j j' θ (diag t) = 0 := by
  unfold psiB diag
  rw [show t - θ * t - (1 - θ) * t = 0 by ring]
  simp only [sub_self, mul_zero, relu_of_nonpos (le_refl (0:ℝ))]

/-! ## E3 -/

/-- `σ(x_i - x_j - ρ (x_i' - x_j')) - σ(x_i - x_j) - ρ σ(x_i - x_i')`. -/
noncomputable def psiC (i i' j j' : Fin 4) (ρ : ℝ) (x : Point 4) : ℝ :=
  relu (x i - x j - ρ * (x i' - x j')) - relu (x i - x j) - ρ * relu (x i - x i')

lemma psiC_zero_a {i i' j j' : Fin 4} {ρ : ℝ} {x : Point 4} (h1 : x i' = x j')
    (h2 : x i ≤ x i') : psiC i i' j j' ρ x = 0 := by
  unfold psiC
  rw [relu_of_nonpos (show x i - x i' ≤ 0 by linarith), h1]
  simp only [sub_self, mul_zero, sub_zero]

lemma psiC_zero_c {i i' j j' : Fin 4} {ρ : ℝ} (hρ : 0 ≤ ρ) {x : Point 4} (h1 : x i = x j')
    (h2 : x i' ≤ x i) (h3 : x j ≤ x i) : psiC i i' j j' ρ x = 0 := by
  unfold psiC
  have : 0 ≤ ρ * (x i - x i') := mul_nonneg hρ (by linarith)
  rw [relu_of_nonneg (show (0:ℝ) ≤ x i - x j - ρ * (x i' - x j') by rw [← h1]; nlinarith),
    relu_of_nonneg (show (0:ℝ) ≤ x i - x j by linarith),
    relu_of_nonneg (show (0:ℝ) ≤ x i - x i' by linarith), ← h1]
  ring

lemma psiC_zero_d {i i' j j' : Fin 4} {ρ : ℝ} (hρ : 0 ≤ ρ) {x : Point 4} (h1 : x i' = x j)
    (h2 : x i ≤ x j) (h3 : x j' ≤ x j) : psiC i i' j j' ρ x = 0 := by
  unfold psiC
  have : 0 ≤ ρ * (x j - x j') := mul_nonneg hρ (by linarith)
  rw [relu_of_nonpos (show x i - x j - ρ * (x i' - x j') ≤ 0 by rw [h1]; nlinarith),
    relu_of_nonpos (show x i - x j ≤ 0 by linarith),
    relu_of_nonpos (show x i - x i' ≤ 0 by linarith)]
  ring

lemma psiC_shift_a_pos {i i' j j' : Fin 4} (hi : i ≠ i') (hj : j ≠ i') (hj' : j' ≠ i') {ρ : ℝ}
    (hρ : 0 ≤ ρ) {x : Point 4} (h1 : x i' = x j') (h2 : x i ≤ x i') {ε : ℝ} (hε : 0 ≤ ε)
    (hερ : ρ * ε ≤ x i - x j) : psiC i i' j j' ρ (x + ε • unitVec i') = -ρ * ε := by
  unfold psiC
  have : 0 ≤ ρ * ε := mul_nonneg hρ hε
  rw [sh_self, sh_ne _ hi, sh_ne _ hj, sh_ne _ hj', h1,
    relu_of_nonneg (show (0:ℝ) ≤ x i - x j - ρ * (x j' + ε - x j') by linarith),
    relu_of_nonneg (show (0:ℝ) ≤ x i - x j by linarith),
    relu_of_nonpos (show x i - (x j' + ε) ≤ 0 by linarith)]
  ring

lemma psiC_shift_a_neg {i i' j j' : Fin 4} (hi : i ≠ i') (hj : j ≠ i') (hj' : j' ≠ i') {ρ : ℝ}
    (hρ : 0 ≤ ρ) {x : Point 4} (h1 : x i' = x j') (h2 : x i ≤ x i') (h3 : x i ≤ x j)
    {ε : ℝ} (hε : 0 ≤ ε) : psiC i i' j j' ρ (x + ε • unitVec i') = 0 := by
  unfold psiC
  have : 0 ≤ ρ * ε := mul_nonneg hρ hε
  rw [sh_self, sh_ne _ hi, sh_ne _ hj, sh_ne _ hj', h1,
    relu_of_nonpos (show x i - x j - ρ * (x j' + ε - x j') ≤ 0 by linarith),
    relu_of_nonpos (show x i - x j ≤ 0 by linarith),
    relu_of_nonpos (show x i - (x j' + ε) ≤ 0 by linarith)]
  ring

lemma psiC_shift_c {i i' j j' : Fin 4} (hi' : i' ≠ i) (hj : j ≠ i) (hj' : j' ≠ i) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {x : Point 4} (h1 : x i = x j') (h2 : x i' ≤ x i) (h3 : x j ≤ x i)
    {ε : ℝ} (hε : 0 ≤ ε) : psiC i i' j j' ρ (x + ε • unitVec i) = -ρ * ε := by
  unfold psiC
  have : 0 ≤ ρ * (x i - x i') := mul_nonneg hρ (by linarith)
  rw [sh_self, sh_ne _ hi', sh_ne _ hj, sh_ne _ hj',
    relu_of_nonneg (show (0:ℝ) ≤ x i + ε - x j - ρ * (x i' - x j') by rw [← h1]; nlinarith),
    relu_of_nonneg (show (0:ℝ) ≤ x i + ε - x j by linarith),
    relu_of_nonneg (show (0:ℝ) ≤ x i + ε - x i' by linarith), ← h1]
  ring

lemma psiC_shift_d {i i' j j' : Fin 4} (hi : i ≠ i') (hj : j ≠ i') (hj' : j' ≠ i') {ρ : ℝ}
    (hρ : 0 ≤ ρ) {x : Point 4} (h1 : x i' = x j) (h2 : x i ≤ x j) (h3 : x j' ≤ x j)
    {ε : ℝ} (hε : 0 ≤ ε) : psiC i i' j j' ρ (x + ε • unitVec i') = 0 := by
  unfold psiC
  have : 0 ≤ ρ * (x j + ε - x j') := mul_nonneg hρ (by linarith)
  rw [sh_self, sh_ne _ hi, sh_ne _ hj, sh_ne _ hj', h1,
    relu_of_nonpos (show x i - x j - ρ * (x j + ε - x j') ≤ 0 by linarith),
    relu_of_nonpos (show x i - x j ≤ 0 by linarith),
    relu_of_nonpos (show x i - (x j + ε) ≤ 0 by linarith)]
  ring

lemma psiC_diag (i i' j j' : Fin 4) (ρ t : ℝ) : psiC i i' j j' ρ (diag t) = 0 := by
  unfold psiC diag
  simp only [sub_self, mul_zero, relu_of_nonpos (le_refl (0:ℝ))]

end MaxCaterpillar.Fiber.WipTwoGate73
