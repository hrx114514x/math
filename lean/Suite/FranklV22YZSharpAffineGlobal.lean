import Suite.FranklV22YZSharpAffineLowStrip
import Suite.FranklV22YZSharpAffineStitch
import Suite.FranklV22YZDiagonalOneDimensional
namespace FranklV22YZSharpAffineNewDual
open Real Set FranklV22YZBreakpoints FranklV22YZEndpointSharpActual FranklV22YZExteriorGram
theorem original_affine_global (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    D x y≤0.1898*g x*g y+0.1259*Jsharp2 x y :=
  original_affine_of_low_and_high checked_full_low_side
    FranklV22YZDiagonalOneDimensional.actual_affine_high_square x y hx hy
#print axioms original_affine_global
end FranklV22YZSharpAffineNewDual
