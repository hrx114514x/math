import Suite.FranklV22YZB22K5UpperCurvatureTo70

namespace FranklV22YZB22K5UpperCurvatureQ725To750
open Real Set
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZB22K5UpperCurvatureTo70 (cover cover_sound from_upper_curvature)
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)

def Ubox : QInterval := ⟨0.700,0.837⟩
def Qbox : QInterval := ⟨0.725,0.750⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem exact_curvature_cert : cover 11 Ubox Qbox=true := by native_decide

theorem actual_K5_upper_curvature_band {p q : ℝ}
    (Q : q∈Icc (0.725:ℝ) 0.750) (P : p∈Icc (q^2) 0.70) :
    GH5 q p≤G sourceS q p := by
  have Q0 : q∈Icc (0.700:ℝ) 0.800 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  refine from_upper_curvature Q0 P ?_
  intro z Z
  have t : 0≤q := by linarith [Q0.1]
  have X : 0<z := (sq_pos_of_pos (by linarith [Q0.1] : 0<q)).trans_le Z.1
  have L : q≤√z := by simpa only [sqrt_sq t] using sqrt_le_sqrt Z.1
  have V : √z∈Ioo (0:ℝ) 1 :=
    ⟨sqrt_pos.mpr X,by simpa using sqrt_lt_sqrt X.le (Z.2.trans_lt (by norm_num : (0.70:ℝ)<1))⟩
  have A : √z≤(0.837:ℝ) := by
    have T := sqrt_le_sqrt (Z.2.trans (by norm_num : (0.70:ℝ)≤0.837^2))
    rwa [sqrt_sq (by norm_num : 0≤(0.837:ℝ))] at T
  have HU : Holds Ubox (√z) := ⟨by exact_mod_cast Q0.1.trans L,by exact_mod_cast A⟩
  have HQ : Holds Qbox q := ⟨by exact_mod_cast Q.1,by exact_mod_cast Q.2⟩
  have R : (√z)^2≤(0.70:ℝ) := (sq_sqrt X.le).le.trans Z.2
  exact (by simpa only [sq_sqrt X.le] using (cover_sound 11 HU HQ V Q0 L R exact_curvature_cert).le)

end FranklV22YZB22K5UpperCurvatureQ725To750
#print axioms FranklV22YZB22K5UpperCurvatureQ725To750.actual_K5_upper_curvature_band
