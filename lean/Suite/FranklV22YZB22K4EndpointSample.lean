import Suite.FranklV22YZB22K4Endpoint

namespace FranklV22YZB22K4EndpointSample
open Set FranklV22YZB22Support FranklV22YZB22K4Endpoint
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZIntervals (QInterval Holds)
def P : QInterval := ⟨0.999,1⟩
def Q : QInterval := ⟨0.650,0.65002⟩
theorem endpoint_cell_true : pass4 P Q=true := by native_decide
theorem actual_K4_endpoint_cell {p q : ℝ}
    (H : p∈Icc (0.999:ℝ) 1) (J : q∈Icc (0.650:ℝ) 0.65002) :
    GH4 q p < G sourceS q p := by
  have HP : Holds P p := by
    constructor
    · exact_mod_cast H.1
    · change p≤((1:ℚ):ℝ)
      exact_mod_cast H.2
  have HQ : Holds Q q := by
    constructor
    · exact_mod_cast J.1
    · exact_mod_cast J.2
  exact endpoint_certificate_sound endpoint_cell_true HP HQ
    ⟨(by norm_num : (0:ℝ)<0.999).trans_le H.1,H.2⟩
    ⟨(by norm_num : (0.629:ℝ)≤0.650).trans J.1,J.2.trans (by norm_num)⟩
end FranklV22YZB22K4EndpointSample
#print axioms FranklV22YZB22K4EndpointSample.actual_K4_endpoint_cell
