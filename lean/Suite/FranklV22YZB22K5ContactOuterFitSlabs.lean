import Suite.FranklV22YZB22K5ActualContactLowerSlab
import Suite.FranklV22YZB22K5ActualContactStrip720To724
import Suite.FranklV22YZB22K5ActualContactStrip
import Suite.FranklV22YZB22K5ActualContactStrip726To730
import Suite.FranklV22YZB22K5ActualContactStrip730To734
import Suite.FranklV22YZB22K5ActualContactStrip734To738
import Suite.FranklV22YZB22K5ActualContactStrip738To740
import Suite.FranklV22YZB22K5ActualContactStrip780To784
import Suite.FranklV22YZB22K5ActualContactStrip784To788
import Suite.FranklV22YZB22K5ActualContactStrip788To792
import Suite.FranklV22YZB22K5ActualContactStrip792To796
import Suite.FranklV22YZB22K5ActualContactStrip796To800

namespace FranklV22YZB22K5ContactOuterFitSlabs
open Set
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)

theorem original_K5_lower_fit_contact_slab {q p : ℝ}
    (Q : q∈Icc (0.700:ℝ) 0.740)
    (P : p∈Icc (q^2-0.055) (q^2+0.055)) :
    GH5 q p≤G sourceS q p := by
  by_cases H0 : q≤(0.720:ℝ)
  · exact FranklV22YZB22K5ActualContactLowerSlab.original_K5_lower_contact_slab ⟨Q.1,H0⟩ P
  by_cases H1 : q≤(0.724:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip720To724.original_K5_contact_strip ⟨le_of_not_ge H0,H1⟩ P
  by_cases H2 : q≤(0.726:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip.original_K5_contact_strip ⟨le_of_not_ge H1,H2⟩ P
  by_cases H3 : q≤(0.730:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip726To730.original_K5_contact_strip ⟨le_of_not_ge H2,H3⟩ P
  by_cases H4 : q≤(0.734:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip730To734.original_K5_contact_strip ⟨le_of_not_ge H3,H4⟩ P
  by_cases H5 : q≤(0.738:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip734To738.original_K5_contact_strip ⟨le_of_not_ge H4,H5⟩ P
  · exact FranklV22YZB22K5ActualContactStrip738To740.original_K5_contact_strip ⟨le_of_not_ge H5,Q.2⟩ P
#print axioms original_K5_lower_fit_contact_slab

theorem original_K5_upper_fit_contact_slab {q p : ℝ}
    (Q : q∈Icc (0.780:ℝ) 0.800)
    (P : p∈Icc (q^2-0.055) (q^2+0.055)) :
    GH5 q p≤G sourceS q p := by
  by_cases H0 : q≤(0.784:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip780To784.original_K5_contact_strip ⟨Q.1,H0⟩ P
  by_cases H1 : q≤(0.788:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip784To788.original_K5_contact_strip ⟨le_of_not_ge H0,H1⟩ P
  by_cases H2 : q≤(0.792:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip788To792.original_K5_contact_strip ⟨le_of_not_ge H1,H2⟩ P
  by_cases H3 : q≤(0.796:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip792To796.original_K5_contact_strip ⟨le_of_not_ge H2,H3⟩ P
  · exact FranklV22YZB22K5ActualContactStrip796To800.original_K5_contact_strip ⟨le_of_not_ge H3,Q.2⟩ P
#print axioms original_K5_upper_fit_contact_slab

end FranklV22YZB22K5ContactOuterFitSlabs
