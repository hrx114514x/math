import Suite.FranklV22YZB22K5ContactOuterFitSlabs
import Suite.FranklV22YZB22K5ActualContactStrip740To744
import Suite.FranklV22YZB22K5ActualContactStrip744To748
import Suite.FranklV22YZB22K5ActualContactStrip748To752
import Suite.FranklV22YZB22K5ActualContactStrip752To756
import Suite.FranklV22YZB22K5ActualContactStrip756To760
import Suite.FranklV22YZB22K5ActualContactStrip760To764
import Suite.FranklV22YZB22K5ActualContactStrip764To768
import Suite.FranklV22YZB22K5ActualContactStrip768To772
import Suite.FranklV22YZB22K5ActualContactStrip772To776
import Suite.FranklV22YZB22K5ActualContactStrip776To780

namespace FranklV22YZB22K5ActualContactWhole
open Set
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)

/-- Original K5 contact window on the full calibrated q domain, after
joining exact closed, bounded rational-enclosure certificates. -/
theorem original_K5_full_contact {q p : ℝ}
    (Q : q∈Icc (0.700:ℝ) 0.800) (P : p∈Icc (q^2-0.055) (q^2+0.055)) :
    GH5 q p≤G sourceS q p := by
  by_cases H0 : q≤(0.740:ℝ)
  · exact FranklV22YZB22K5ContactOuterFitSlabs.original_K5_lower_fit_contact_slab ⟨Q.1,H0⟩ P
  by_cases H1 : q≤(0.744:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip740To744.original_K5_contact_strip ⟨le_of_not_ge H0,H1⟩ P
  by_cases H2 : q≤(0.748:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip744To748.original_K5_contact_strip ⟨le_of_not_ge H1,H2⟩ P
  by_cases H3 : q≤(0.752:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip748To752.original_K5_contact_strip ⟨le_of_not_ge H2,H3⟩ P
  by_cases H4 : q≤(0.756:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip752To756.original_K5_contact_strip ⟨le_of_not_ge H3,H4⟩ P
  by_cases H5 : q≤(0.760:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip756To760.original_K5_contact_strip ⟨le_of_not_ge H4,H5⟩ P
  by_cases H6 : q≤(0.764:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip760To764.original_K5_contact_strip ⟨le_of_not_ge H5,H6⟩ P
  by_cases H7 : q≤(0.768:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip764To768.original_K5_contact_strip ⟨le_of_not_ge H6,H7⟩ P
  by_cases H8 : q≤(0.772:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip768To772.original_K5_contact_strip ⟨le_of_not_ge H7,H8⟩ P
  by_cases H9 : q≤(0.776:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip772To776.original_K5_contact_strip ⟨le_of_not_ge H8,H9⟩ P
  by_cases H10 : q≤(0.780:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip776To780.original_K5_contact_strip ⟨le_of_not_ge H9,H10⟩ P
  · exact FranklV22YZB22K5ContactOuterFitSlabs.original_K5_upper_fit_contact_slab ⟨le_of_not_ge H10,Q.2⟩ P

end FranklV22YZB22K5ActualContactWhole
#print axioms FranklV22YZB22K5ActualContactWhole.original_K5_full_contact
