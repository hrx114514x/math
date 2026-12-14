import Suite.FranklV22YZB22K5RationalTrialCover
namespace FranklV22YZB22K5LowerExactP180To300Q725To750
open Set
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB22K5RationalTrialCover (cover exact_cover)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)

def trials : List ℚ := [0.719, 0.735, 0.703, 0.746, 0.689, 0.758]
def Pbox : QInterval := ⟨0.18,0.30⟩
def Qbox : QInterval := ⟨0.725,0.750⟩
set_option maxRecDepth 15500 in
set_option maxHeartbeats 0 in
theorem exact_lower_band : cover trials 12 Pbox Qbox=true := by native_decide

theorem actual_K5_lower_trial_band {p q : ℝ}
    (P : p∈Icc (0.18:ℝ) 0.30) (Q : q∈Icc (0.725:ℝ) 0.750) :
    GH5 q p<G sourceS q p ∧ p<q^2-0.055 := by
  have HP : Holds Pbox p := ⟨by exact_mod_cast P.1,by exact_mod_cast P.2⟩
  have HQ : Holds Qbox q := ⟨by exact_mod_cast Q.1,by exact_mod_cast Q.2⟩
  have PR : p∈Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.18).trans_le P.1,P.2.trans_lt (by norm_num)⟩
  have QR : q∈Icc (0.700:ℝ) 0.800 :=
    ⟨(by norm_num : (0.700:ℝ)≤0.725).trans Q.1,Q.2.trans (by norm_num)⟩
  have Hq : (0.725:ℝ)^2≤q^2 :=
    (sq_le_sq₀ (by norm_num) (by linarith [Q.1])).2 Q.1
  exact ⟨exact_cover trials 12 HP HQ PR QR exact_lower_band,by linarith only [P.2,Hq]⟩

end FranklV22YZB22K5LowerExactP180To300Q725To750
#print axioms FranklV22YZB22K5LowerExactP180To300Q725To750.actual_K5_lower_trial_band
