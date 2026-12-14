import Suite.FranklV22YZB22K4ActualContactStrip629To640
import Suite.FranklV22YZB22K4ActualContactStrip640To655
import Suite.FranklV22YZB22K4ActualContactStrip655To670
import Suite.FranklV22YZB22K4ActualContactStrip670To685
import Suite.FranklV22YZB22K4ActualContactStrip685To700

namespace FranklV22YZB22K4ActualContactEntireLow
open Set
open FranklV22YZB22Support (GH4)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)

/-- The literal original lower-calibration K4 contact window, including
all q subdivision seams, with no separate edge or curvature assumption. -/
theorem original_K4_entire_lower_contact {q p : ℝ}
    (Q : q∈Icc (0.629:ℝ) 0.700)
    (P : p∈Icc (q^2-0.055) (q^2+0.055)) :
    GH4 q p≤G sourceS q p := by
  by_cases A : q≤(0.640:ℝ)
  · exact FranklV22YZB22K4ActualContactStrip629To640.original_K4_contact_strip ⟨Q.1,A⟩ P
  by_cases B : q≤(0.655:ℝ)
  · exact FranklV22YZB22K4ActualContactStrip640To655.original_K4_contact_strip ⟨le_of_not_ge A,B⟩ P
  by_cases C : q≤(0.670:ℝ)
  · exact FranklV22YZB22K4ActualContactStrip655To670.original_K4_contact_strip ⟨le_of_not_ge B,C⟩ P
  by_cases D : q≤(0.685:ℝ)
  · exact FranklV22YZB22K4ActualContactStrip670To685.original_K4_contact_strip ⟨le_of_not_ge C,D⟩ P
  · exact FranklV22YZB22K4ActualContactStrip685To700.original_K4_contact_strip ⟨le_of_not_ge D,Q.2⟩ P

end FranklV22YZB22K4ActualContactEntireLow
#print axioms FranklV22YZB22K4ActualContactEntireLow.original_K4_entire_lower_contact
