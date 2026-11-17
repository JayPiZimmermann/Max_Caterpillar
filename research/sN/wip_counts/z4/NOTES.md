# z4: (7,3) with exactly four zero-sum first rows. NOT proved; no witness found
Residual unchanged: `cform4` (namespace `MaxCaterpillar.Fiber.WipZ4`, `CForm` verbatim). Notation as in
../cform34/NOTES.md (n, m, c; tau = Tp, beta = negIn.Tp; class u = fhat_j = -A_j/s_j, u.1 = -1, weight
Omega_k(u) = sum_{fhat_j = u} W_kj |s_j|; K+ = {u.x <= 0 for all classes}, where pre_k = Gp_k exactly).

## Kept Lean (compiled on a compute node 2026-11-12, EXIT=0, axioms [propext, Classical.choice, Quot.sound])
- Overlap.lean (sha256 2a85ff94...a4c): `no_dead_diag`, `breakpoints_overlap` (any widths): some positive-sum
  row breaks no later than some negative-sum row along x + t.1 (else two diagonal shifts share the first
  hidden state). Consumer: step F1 below.
- DiagKink.lean (sha256 d4c784c1...0ba): `diag_kink` (any widths): if no preactivation vanishes at y, then
  sum_k d_k [pre_k(y) > 0] sum_{j : A_j.y = 0} W_kj |s_j| = 0 (zero-sum rows drop out). Consumer: step F2.

## New route for the effective one-gate case (hand mathematics; replaces all -inf analysis)
F1 Collinear classes. At z = 4 `breakpoints_overlap` gives fhat_P in [fhat_N1, fhat_N2] for (1,4,2) and
   fhat_N in [fhat_P1, fhat_P2] for (2,4,1). So affinely independent classes (handover73 H7) never occur;
   all class hyperplanes contain a 2-plane L0; K+ = {u_a.x <= 0, u_b.x <= 0} has facets exactly on the two
   extreme classes; a third class is the minority-sign row (middle). Checked on all known examples.
F2 Facet balance. At y in the open K+-facet of an extreme class u (u.y = 0, other classes < 0) pre_k(y) =
   Gp_k(y) and `diag_kink` gives sum_k d_k J_k = 0, J_k = Omega_k(u)[Gp_k(y) > 0] if Gp_k(y) != 0. If
   Gp_k(y) = 0 the one-sided diagonal slopes are tau_k, tau_k - Omega_k(u), so J_k = s(tau_k) +
   s(Omega_k(u) - tau_k) (NOT formalized; occurs in exo w: m = s(-v) vanishes on its facet, J_m = J_n = 1).
F3 Effective one-gate +inf (tau_m != 0, or tau_m = 0 with Gp_m of one sign; Gp_m is translation invariant,
   so one sign on K+ means everywhere): `one_gate_comparator` gives d_c Gp_c = A - B. On K+: tau_m < 0:
   d_n Gp_n = B, |d_m| s(Gp_m) = s(-B); tau_m > 0: d_n s(-Gp_n) = |d_m| s(-Gp_m), d_n Gp_n + d_m Gp_m = B;
   tau_m = 0: Gp_n >= 0. Every open half-space of R^4/1 meets {A > B} and {A < B}, so the open facet meets
   {A = B} (= union of the cross tie walls) at y0 where A - B changes sign. Near a generic such y0 each of
   Gp_n, Gp_m is nonzero at y0, or 0 on the facet, or "locked" (= alpha (A - B) on the facet); the K+ sign
   relations force alpha = 0 in all three sub-cases. Test points y1, y2 near y0 on both sides of A = B
   then give Omega_c(u) = 0. Middle class: P in (1,4,2) has W_cP = 0 (tau_c = 0); N in (2,4,1) has
   Omega_c(N) = beta_c and c = A - B on H_N, and the H_N balance with -inf slope beta_m - beta_c = 1 gives
   beta_c = 0. Hence corr_c = 0, c = A - B: CForm. Role swaps and -inf two-gate ends with tau_m != 0 die here.
F4 (1,4,2) with private P (three classes): the H_P balance gives tau_m = 0 and n <= 0 on H_P, so
   s(c) - s(m) = max on H_P; with c = A - B this forces s(m) = -B on H_P (impossible). Such networks are
   never CForm up to symmetry, so they lie in R1 below or do not exist.

## Exact residual (what blocks cform4)
R1 Genuine two-gate +inf: tau_m = 0 and Gp_m changes sign. F2 still gives Omega_c(u) = 0 unless locked:
   near free cross walls in the facet Gp_m = k'(x_a - x_b), Gp_c = k(x_a - x_b), |k| = 1 + |k'|, k' != 0;
   then Omega_n(u) = 0 and Omega_c(u) = Omega_m(u) (same signs) or Omega_c = -Omega_m = -Omega_n. Even with
   corr_c = 0, Gp_c = lambda (A - B) with d_c lambda != 1 is not CForm. The fully proportional form
   c - m = A - B is impossible (s(n) < 0 forced at (-1,-1,-2,-2)). Needed: a classification of two-gate
   +inf identities with four zero-sum rows (wedge_zero: Gp_c = 0 on free cross wedges).
R2 Degenerate coincidences: a preactivation vanishing on an open piece of a class hyperplane (zero-case J of
   F2; in F3 the (2,4,1) middle class when beta_n = 0 != beta_c), and the star roots {01,23,02,03} when the
   facet half-space contains only the vertex ray -e_1: both adjacent quadrants of {A = B} lie on root planes,
   Gp_m kinks there and alpha = 0 is not forced (O3 of handover73).
Obstacle: scale, not a failed lemma. F3 needs test-point existence with genericity (one-parameter families
avoiding finitely many bad values, as in normal73z2/Kink.lean `fiber_cancel`) and the zero case of F2.

## Reusable (compiled, read-only)
z5/OG5 `one_gate_comparator`; archived r1_rows7_cert Wedge `wedge_zero`, Count4 matching roots;
normal73z2 Kink `tauf_shift`, `fhat`, `corr`, `preact_eq_Gp_corr`; arch/Ends `preact`, `Gp_sub_Gm`;
arch/Roles, arch/Strata; exits `WipZ5.exit_prop`, `exists_joined_hasRemovableNeuron`; pp73 consumes CForm.

## Reopening condition and order
A hand classification of R1 (or an exact network realising it, to be verified in Lean). Then formalize:
F2 zero case, F1 facet description (consumes `breakpoints_overlap`), F3 for both extreme classes (consumes
`diag_kink`, `one_gate_comparator`), the middle class, the CForm assembly (frame from the comparator kinks,
input permutation), then R1. F1-F3 should also cover z = 3 (two crossing class segments) with the same
facet argument; not checked.
