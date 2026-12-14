import Suite.FranklV22YZB22K5Coefficient

namespace FranklV22YZB22K5ActualCoefficient
open Set FranklV22YZIntervals
open FranklV22YZB22K5Coefficient
open FranklV22YZB22K5EntropyContact (coeff5)
def low : QInterval := ⟨0.724,0.725⟩
def high : QInterval := ⟨0.725,0.726⟩
theorem two_tiles_true : (test low && test high)=true := by native_decide
theorem original_coefficient_local {q : ℝ} (Q : q∈Icc (0.724:ℝ) 0.726) :
    (5.82079:ℝ)<coeff5 q := by
  obtain ⟨L,H⟩ := Bool.and_eq_true_iff.mp two_tiles_true
  have R : q∈Icc (0.700:ℝ) 0.800 := ⟨(by norm_num : (0.700:ℝ)≤0.724).trans Q.1,
    Q.2.trans (by norm_num)⟩
  by_cases X : q≤0.725
  · apply test_sound L R
    constructor
    · exact_mod_cast Q.1
    · exact_mod_cast X
  · apply test_sound H R
    constructor
    · exact_mod_cast (lt_of_not_ge X).le
    · exact_mod_cast Q.2
end FranklV22YZB22K5ActualCoefficient
#print axioms FranklV22YZB22K5ActualCoefficient.original_coefficient_local
