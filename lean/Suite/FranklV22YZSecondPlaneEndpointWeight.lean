import Suite.FranklV22YZEndpointCompact
import Suite.FranklV22YZAdaptiveSecondTier
namespace FranklV22YZSecondPlaneEndpointWeight
open FranklV22YZSecondTierBreakpoints FranklV22YZSecondTierPlaneSigns FranklV22YZEndpointCompact
noncomputable def bandWeight (x : ℝ) : ℚ := by
  classical
  exact ((FranklV22YZSecondTierBreakpoints.bands.filter (fun w=>decide ((w.cut:ℝ)≤x))).foldl (fun a w=>max a w.w) 0)
theorem actual_weight_matches (x : ℝ) :
    (bandWeight x:ℝ)=weight x := by
  classical
  unfold bandWeight weight FranklV22YZSecondTierBreakpoints.bands
  simp only [List.filter_cons,List.filter_nil,Weight.cut,Weight.w]
  push_cast
  by_cases A : x<(1/2)
  · norm_num [A, show ¬((1/2):ℝ)≤x by linarith,show ¬((11/20):ℝ)≤x by linarith,show ¬((59/100):ℝ)≤x by linarith,
      show ¬((31/50):ℝ)≤x by linarith,show ¬((33/50):ℝ)≤x by linarith,show ¬((69/100):ℝ)≤x by linarith,show ¬((177/250):ℝ)≤x by linarith]
  by_cases B : x<(11/20)
  · have LA : (1/2)≤x := le_of_not_gt A
    norm_num [A,B,LA,show ¬((11/20):ℝ)≤x by linarith,show ¬((59/100):ℝ)≤x by linarith,
      show ¬((31/50):ℝ)≤x by linarith,show ¬((33/50):ℝ)≤x by linarith,show ¬((69/100):ℝ)≤x by linarith,show ¬((177/250):ℝ)≤x by linarith]
  by_cases C : x<(59/100)
  · have LB : (11/20)≤x := le_of_not_gt B
    norm_num [A,B,C,LB,show ((1/2):ℝ)≤x by linarith,show ¬((59/100):ℝ)≤x by linarith,
      show ¬((31/50):ℝ)≤x by linarith,show ¬((33/50):ℝ)≤x by linarith,show ¬((69/100):ℝ)≤x by linarith,show ¬((177/250):ℝ)≤x by linarith]
  by_cases D : x<(31/50)
  · have LC : (59/100)≤x := le_of_not_gt C
    norm_num [A,B,C,D,LC,show ((1/2):ℝ)≤x by linarith,show ((11/20):ℝ)≤x by linarith,
      show ¬((31/50):ℝ)≤x by linarith,show ¬((33/50):ℝ)≤x by linarith,show ¬((69/100):ℝ)≤x by linarith,show ¬((177/250):ℝ)≤x by linarith]
  by_cases E : x<(33/50)
  · have LD : (31/50)≤x := le_of_not_gt D
    norm_num [A,B,C,D,E,LD,show ((1/2):ℝ)≤x by linarith,show ((11/20):ℝ)≤x by linarith,show ((59/100):ℝ)≤x by linarith,
      show ¬((33/50):ℝ)≤x by linarith,show ¬((69/100):ℝ)≤x by linarith,show ¬((177/250):ℝ)≤x by linarith]
  by_cases F : x<(69/100)
  · have LE : (33/50)≤x := le_of_not_gt E
    norm_num [A,B,C,D,E,F,LE,show ((1/2):ℝ)≤x by linarith,show ((11/20):ℝ)≤x by linarith,show ((59/100):ℝ)≤x by linarith,
      show ((31/50):ℝ)≤x by linarith,show ¬((69/100):ℝ)≤x by linarith,show ¬((177/250):ℝ)≤x by linarith]
  by_cases G : x<(177/250)
  · have LF : (69/100)≤x := le_of_not_gt F
    norm_num [A,B,C,D,E,F,G,LF,show ((1/2):ℝ)≤x by linarith,show ((11/20):ℝ)≤x by linarith,show ((59/100):ℝ)≤x by linarith,
      show ((31/50):ℝ)≤x by linarith,show ((33/50):ℝ)≤x by linarith,show ¬((177/250):ℝ)≤x by linarith]
  · have LG : (177/250)≤x := le_of_not_gt G
    norm_num [A,B,C,D,E,F,G,LG,show ((1/2):ℝ)≤x by linarith,show ((11/20):ℝ)≤x by linarith,show ((59/100):ℝ)≤x by linarith,
      show ((31/50):ℝ)≤x by linarith,show ((33/50):ℝ)≤x by linarith,show ((69/100):ℝ)≤x by linarith]
#print axioms actual_weight_matches
end FranklV22YZSecondPlaneEndpointWeight
