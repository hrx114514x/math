import Suite.FranklV22YZB22K5ActualContactStrip700To704
import Suite.FranklV22YZB22K5ActualContactStrip704To708
import Suite.FranklV22YZB22K5ActualContactStrip708To712
import Suite.FranklV22YZB22K5ActualContactStrip712To716
import Suite.FranklV22YZB22K5ActualContactStrip716To720

namespace FranklV22YZB22K5ActualContactLowerSlab
open Set
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)

theorem original_K5_lower_contact_slab {q p : ℝ}
    (Q : q∈Icc (0.700:ℝ) 0.720) (P : p∈Icc (q^2-0.055) (q^2+0.055)) :
    GH5 q p≤G sourceS q p := by
  by_cases A : q≤(0.704:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip700To704.original_K5_contact_strip ⟨Q.1,A⟩ P
  by_cases B : q≤(0.708:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip704To708.original_K5_contact_strip ⟨le_of_not_ge A,B⟩ P
  by_cases C : q≤(0.712:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip708To712.original_K5_contact_strip ⟨le_of_not_ge B,C⟩ P
  by_cases D : q≤(0.716:ℝ)
  · exact FranklV22YZB22K5ActualContactStrip712To716.original_K5_contact_strip ⟨le_of_not_ge C,D⟩ P
  · exact FranklV22YZB22K5ActualContactStrip716To720.original_K5_contact_strip ⟨le_of_not_ge D,Q.2⟩ P

end FranklV22YZB22K5ActualContactLowerSlab
#print axioms FranklV22YZB22K5ActualContactLowerSlab.original_K5_lower_contact_slab
