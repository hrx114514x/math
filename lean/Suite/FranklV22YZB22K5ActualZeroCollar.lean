import Suite.FranklV22YZB22K5ZeroCollar
namespace FranklV22YZB22K5ActualZeroCollar
open Set
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB22K5ZeroCollar (check genuine_zero_collar)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZIntervals (QInterval Holds)

def Pbox : QInterval := ⟨0,0.01⟩
def Qbox : QInterval := ⟨0.700,0.800⟩
theorem original_zero_collar_cert : check 11 Pbox Qbox=true := by native_decide

theorem original_K5_full_fit_zero_collar {p q : ℝ}
    (P : p∈Ioc (0:ℝ) 0.01) (Q : q∈Icc (0.700:ℝ) 0.800) :
    GH5 q p<G sourceS q p ∧ p<q^2-0.055 := by
  have H0 : Holds Pbox 0 := by
    constructor <;> norm_num [Pbox]
  have HP : Holds Pbox p := by
    constructor
    · change ((0:ℚ):ℝ)≤p
      exact_mod_cast P.1.le
    · exact_mod_cast P.2
  have HQ : Holds Qbox q := by
    constructor
    · exact_mod_cast Q.1
    · exact_mod_cast Q.2
  refine ⟨genuine_zero_collar 11 original_zero_collar_cert H0 HP HQ ⟨P.1,P.2.trans_lt (by norm_num)⟩ Q,?_⟩
  have q0 : 0≤q := (by norm_num : (0:ℝ)≤0.700).trans Q.1
  have B : (0.700:ℝ)^2≤q^2 := (sq_le_sq₀ (by norm_num) q0).mpr Q.1
  linarith only [B,P.2]

end FranklV22YZB22K5ActualZeroCollar
#print axioms FranklV22YZB22K5ActualZeroCollar.original_K5_full_fit_zero_collar
