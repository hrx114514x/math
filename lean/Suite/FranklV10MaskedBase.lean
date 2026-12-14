import Suite.FranklV10MaskedCurvature
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen

namespace FranklV10MaskedBase
open Set Finset FranklV10Coupling FranklV10MaskedConstants FranklV10MaskedCurvature
noncomputable section

theorem bit_entropy_concave : ConcaveOn ℝ (Icc 0 1) bitEntropy := by
  have hbit : Continuous bitEntropy :=
    entropyTerm_continuous.add (entropyTerm_continuous.comp (continuous_const.sub continuous_id))
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := entropySlope)
    (f'' := fun u => -(1/(u*(1-u)))) (convex_Icc (0:ℝ) 1) hbit.continuousOn
  · rw [interior_Icc]
    exact fun u hu => (bitEntropy_deriv hu.1 hu.2).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun u hu => (entropySlope_deriv hu.1 hu.2).hasDerivWithinAt
  · rw [interior_Icc]
    intro u hu
    exact neg_nonpos.mpr (div_nonneg zero_le_one (mul_nonneg hu.1.le (sub_pos.mpr hu.2).le))

/-- Ordinary finite Jensen gain from a genuine cell, for both the
independent baseline and the optional hard cutoff. -/
theorem entropy_cell_baseline {I : Type*} (S : Finset I) (w v : I→ℝ) {x : ℝ}
    (hw : ∀ i∈S,0≤w i) (hW : ∑ i∈S,w i=1)
    (hv : ∀ i∈S,v i∈Icc (0:ℝ) 1) (hx : 0≤x) (hx' : x≤1) :
    (∑ i∈S,w i*bitEntropy (x*v i))≤bitEntropy (x*(∑ i∈S,w i*v i)) := by
  have hh : ∀ i∈S,x*v i∈Icc (0:ℝ) 1 := fun i hi => ⟨mul_nonneg hx (hv i hi).1,
    (mul_le_of_le_one_left (hv i hi).1 hx').trans (hv i hi).2⟩
  have hj := bit_entropy_concave.le_map_sum hw hW hh
  simp only [smul_eq_mul] at hj
  rw [mul_sum]
  convert hj using 3 <;> ring

end
end FranklV10MaskedBase
#print axioms FranklV10MaskedBase.bit_entropy_concave
#print axioms FranklV10MaskedBase.entropy_cell_baseline
