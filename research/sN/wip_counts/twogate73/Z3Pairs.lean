import research.sN.wip_counts.twogate73.Z4Unpaired
import research.sN.wip_counts.twogate73.Z4Paired
import research.sN.wip_counts.twogate73.Z3Unpaired

/-! # twogate73 / Z3Pairs: `z = 3` with two opposite pairs, and the wrapper `tcorr`

Step `b2m_z3_twopairs` of lane B.

* `z3_twopairs`: a role package `TRoles net n m c p q r s` with `NoProp`, three zero-sum rows and
  two opposite pairs of equal classes (`TwoPairs net`) has `CorrZero73 net c`.
* `tcorr`: `TRoles` + `NoProp` + `z ∈ {3, 4}` ⇒ `CorrZero73 net c`.

Route. Step `b2l` ported lane A's complete `z = 3` chain to `TRoles` (Z3Port.lean, `z3_corrT`:
`TRoles` + `NoProp` + `z = 3` ⇒ `CorrZero73 net c`, with no hypothesis on the pairs). So
`z3_twopairs` is `z3_corrT`; the hypothesis `TwoPairs net` is not needed. The step text's
class analysis (two mixed classes, `t_nolink` in the unlinked case, `t_facet_kill` or the `-∞`
end in the linked case) is contained in that chain (`grid73T`, `link73T`, `corr_of_linksT`, and the
root case through the `-∞` test `gm_testT`).

`tcorr` splits by the number of zero-sum rows: `z = 3` is `z3_corrT`; at `z = 4`, `PairZ net p q`
gives `z4_paired` (b2k) and `¬ PairZ net p q` is impossible by `z4_unpaired_false` (b2j).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber

/-- **`z = 3` with two opposite pairs: `Ω_c` vanishes on every class.** The pair hypothesis
`h2` is not used: `z3_corrT` covers every `z = 3` role package. -/
theorem z3_twopairs (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ) (hz : (Finset.univ.filter fun j => net.val.toZ.s j = 0).card = 3) (h2 : TwoPairs net) : WipRelay73.CorrZero73 net c := by
  clear h2
  exact z3_corrT net hR hnp hz

/-- **`CorrZero73` for every role package with three or four zero-sum rows.** -/
theorem tcorr (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ) (hz : (Finset.univ.filter fun j => net.val.toZ.s j = 0).card = 3 ∨ (Finset.univ.filter fun j => net.val.toZ.s j = 0).card = 4) : WipRelay73.CorrZero73 net c := by
  rcases hz with hz3 | hz4
  · exact z3_corrT net hR hnp hz3
  · by_cases hP : PairZ net p q
    · exact z4_paired net hR hnp hz4 hP
    · exact (z4_unpaired_false net hR hnp hz4 hP).elim

end MaxCaterpillar.Fiber.WipTwoGate73

#print axioms MaxCaterpillar.Fiber.WipTwoGate73.z3_twopairs
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.tcorr
