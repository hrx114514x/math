
import Suite.FranklV22YZB22K5CoefficientCentered
namespace FranklV22YZB22K5CoeffTileUpperMid
open Set FranklV22YZIntervals
open FranklV22YZB22K5EntropyContact (coeff5)
open FranklV22YZB22K5CoefficientCentered (check check_sound)
def box : QInterval := ⟨0.770,0.795⟩
theorem cert : check 8 box=true := by native_decide
theorem actual {q : ℝ} (Q : q∈Icc (0.770:ℝ) 0.795) : (5.82079:ℝ)<coeff5 q := by
  have H : Holds box q := by
    constructor
    · exact_mod_cast Q.1
    · exact_mod_cast Q.2
  exact check_sound 8 _ cert ⟨(by norm_num : (0.700:ℝ)≤0.770).trans Q.1,Q.2.trans (by norm_num)⟩ H
end FranklV22YZB22K5CoeffTileUpperMid
#print axioms FranklV22YZB22K5CoeffTileUpperMid.actual
