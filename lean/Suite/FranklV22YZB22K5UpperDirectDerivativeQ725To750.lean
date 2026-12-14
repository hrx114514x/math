import Suite.FranklV22YZB22K5UpperDirectDerivative

namespace FranklV22YZB22K5UpperDirectDerivativeQ725To750
open Real Set
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZB22K5UpperDirectDerivative (cover cover_sound)
open FranklV22YZB22K5UpperDerivative (extend_to_80)
open FranklV22YZB22K5EntropyContact (GH5 remD)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)

def Ubox : QInterval := ⟨0.836,0.895⟩
def Qbox : QInterval := ⟨0.725,0.750⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem exact_derivative_cert : cover 12 Ubox Qbox=true := by native_decide

theorem actual_K5_upper_derivative_lb {p q : ℝ}
    (Q : q∈Icc (0.725:ℝ) 0.750) (P : p∈Icc (0.70:ℝ) 0.80) :
    0<remD q p := by
  have Q0 : q∈Icc (0.700:ℝ) 0.800 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have X : 0<p := (by norm_num : (0:ℝ)<0.70).trans_le P.1
  have A : (0.836:ℝ)≤√p := by
    have T := sqrt_le_sqrt ((by norm_num : (0.836:ℝ)^2≤0.70).trans P.1)
    rwa [sqrt_sq (by norm_num : 0≤(0.836:ℝ))] at T
  have B : √p≤(0.895:ℝ) := by
    have T := sqrt_le_sqrt (P.2.trans (by norm_num : (0.80:ℝ)≤0.895^2))
    rwa [sqrt_sq (by norm_num : 0≤(0.895:ℝ))] at T
  have V : √p∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr X,B.trans_lt (by norm_num)⟩
  have HU : Holds Ubox (√p) := ⟨by exact_mod_cast A,by exact_mod_cast B⟩
  have HQ : Holds Qbox q := ⟨by exact_mod_cast Q.1,by exact_mod_cast Q.2⟩
  exact (by simpa only [sq_sqrt X.le] using cover_sound 12 HU HQ V Q0 exact_derivative_cert)

theorem actual_K5_upper_extend_to_80 {p q : ℝ}
    (Q : q∈Icc (0.725:ℝ) 0.750) (P : p∈Icc (0.70:ℝ) 0.80) 
    (A : GH5 q 0.70≤G sourceS q 0.70) : GH5 q p≤G sourceS q p :=
  extend_to_80 ⟨by linarith [Q.1],by linarith [Q.2]⟩ P A
    (fun _ H => (actual_K5_upper_derivative_lb Q H).le)

end FranklV22YZB22K5UpperDirectDerivativeQ725To750
#print axioms FranklV22YZB22K5UpperDirectDerivativeQ725To750.actual_K5_upper_derivative_lb
#print axioms FranklV22YZB22K5UpperDirectDerivativeQ725To750.actual_K5_upper_extend_to_80
