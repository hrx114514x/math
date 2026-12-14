import Suite.FranklV22YZB22K5CoeffTileLow
import Suite.FranklV22YZB22K5ActualCoefficient
import Suite.FranklV22YZB22K5CoeffTileMid
import Suite.FranklV22YZB22K5CoeffTileUpperMid
import Suite.FranklV22YZB22K5CoeffTileHigh
namespace FranklV22YZB22K5CoefficientFull
open Set
open FranklV22YZB22K5EntropyContact (coeff5)
theorem original_K5_coefficient_full {q : ℝ} (Q : q∈Icc (0.700:ℝ) 0.800) :
    (5.82079:ℝ)<coeff5 q := by
  by_cases A : q≤0.724
  · exact FranklV22YZB22K5CoeffTileLow.actual ⟨Q.1,A⟩
  by_cases B : q≤0.726
  · exact FranklV22YZB22K5ActualCoefficient.original_coefficient_local ⟨(lt_of_not_ge A).le,B⟩
  by_cases C : q≤0.770
  · exact FranklV22YZB22K5CoeffTileMid.actual ⟨(lt_of_not_ge B).le,C⟩
  by_cases D : q≤0.795
  · exact FranklV22YZB22K5CoeffTileUpperMid.actual ⟨(lt_of_not_ge C).le,D⟩
  · exact FranklV22YZB22K5CoeffTileHigh.actual ⟨(lt_of_not_ge D).le,Q.2⟩
end FranklV22YZB22K5CoefficientFull
#print axioms FranklV22YZB22K5CoefficientFull.original_K5_coefficient_full
