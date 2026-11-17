import research.sN.first_nine.ct.Flag
import research.sN.first_nine.ct.Sound
import research.sN.first_nine.ct.Supports
import research.sN.first_nine.ct.Profiles
import research.sN.first_nine.ct.Reduce
import research.sN.first_nine.ct.Bowtie

/-!
Final integration of the six-row classification.

Assembles the package theorems (Flag, Sound, Supports, Profiles, Reduce, Bowtie) exactly as
ct/Skeleton.lean does with its stubs.  Skeleton.lean must never be imported here.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Frontier.FirstNine.CT

theorem sixRowsClassification : SixRowsClassification := by
  intro ι _ r ell hcard h0 h3 h4 hF
  obtain ⟨R, ell', hR0, hRF, hfam, hback⟩ :=
    reduction supportClassification ι r ell hcard h0 h3 h4 hF
  exact hback (canonical (checkerSound flagCell) profilesChecked R ell' hR0 hRF hfam)

theorem coverCardGeFive : CoverCardGeFive := coverCard supportClassification

end MaxCaterpillar.Frontier.FirstNine.CT

#print axioms MaxCaterpillar.Frontier.FirstNine.CT.sixRowsClassification
#print axioms MaxCaterpillar.Frontier.FirstNine.CT.coverCardGeFive
