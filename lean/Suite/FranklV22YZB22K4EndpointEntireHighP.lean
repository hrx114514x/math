import Suite.FranklV22YZB22K4EndpointRight629To650
import Suite.FranklV22YZB22K4EndpointRight650To690
import Suite.FranklV22YZB22K4EndpointRight690To760
import Suite.FranklV22YZB22K4EndpointRight760To800

namespace FranklV22YZB22K4EndpointEntireHighP
open Set
open FranklV22YZB22Support (GH4)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)

/-- All calibrated q values in the actual upper p collar. This does not
assert the complementary K4/K5 regions or the distinct GH5 bound. -/
theorem original_K4_entire_high_p {p q : ℝ}
    (P : p∈Icc (0.999:ℝ) 1) (Q : q∈Icc (0.629:ℝ) 0.800) :
    GH4 q p<G sourceS q p := by
  by_cases A : q≤(0.650:ℝ)
  · exact FranklV22YZB22K4EndpointRight629To650.actual_K4_high_p P ⟨Q.1,A⟩
  by_cases B : q≤(0.690:ℝ)
  · exact FranklV22YZB22K4EndpointRight650To690.actual_K4_high_p P ⟨le_of_not_ge A,B⟩
  by_cases C : q≤(0.760:ℝ)
  · exact FranklV22YZB22K4EndpointRight690To760.actual_K4_high_p P ⟨le_of_not_ge B,C⟩
  · exact FranklV22YZB22K4EndpointRight760To800.actual_K4_high_p P ⟨le_of_not_ge C,Q.2⟩

end FranklV22YZB22K4EndpointEntireHighP
#print axioms FranklV22YZB22K4EndpointEntireHighP.original_K4_entire_high_p
