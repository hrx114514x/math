import Suite.FranklV22YZB22K4EndpointAdaptive

namespace FranklV22YZB22K4EndpointRight629To650
open Set
open FranklV22YZIntervals
open FranklV22YZB22Support (GH4)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZB22K4EndpointAdaptive (qCover qCover_sound)
set_option maxRecDepth 18000
set_option maxHeartbeats 0

def P : QInterval := ⟨0.999,1⟩
def Q : QInterval := ⟨0.629,0.650⟩
theorem checked : qCover P 8 Q=true := by native_decide

theorem actual_K4_high_p {p q : ℝ} (hp : p∈Icc (0.999:ℝ) 1)
    (hq : q∈Icc (0.629:ℝ) 0.650) :
    GH4 q p < G sourceS q p := by
  have HP : Holds P p := by simpa only [Holds,P,Rat.cast_ofScientific,Rat.cast_one] using hp
  have HQ : Holds Q q := by simpa only [Holds,Q,Rat.cast_ofScientific] using hq
  exact qCover_sound 8 HP HQ ⟨(by norm_num : (0:ℝ)<0.999).trans_le hp.1,hp.2⟩
    ⟨(by norm_num : (0.629:ℝ)≤0.629).trans hq.1,hq.2.trans (by norm_num)⟩ checked

end FranklV22YZB22K4EndpointRight629To650
#print axioms FranklV22YZB22K4EndpointRight629To650.actual_K4_high_p
