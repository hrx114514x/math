import Mathlib.Analysis.Convex.Deriv
import Suite.PPTV24GrowingSeedConvexOuterRoots
namespace LeanSuite.PPTSlot
open Set
noncomputable section

theorem seed_real_outer_roots_derivatives_nonzero
    (f : ℝ→ℝ) (R a h l r : ℝ) (R0 : 0<R) (a0 : 0≤a) (aR : a≤R)
    (h0 : 0≤h) (away : 0<a∨0<h)
    (CV : StrictConvexOn ℝ (Icc (-R) R) f)
    (lM : l∈Icc (-R) 0) (rM : r∈Icc a R)
    (Fl : f l=h) (Fr : f r=h) (F0 : f 0=0) (Fa : f a=0)
    (ld : DifferentiableAt ℝ f l) (rd : DifferentiableAt ℝ f r) :
    deriv f l<0 ∧ 0<deriv f r := by
  have va : a∈Icc (-R) R := ⟨by linarith,aR⟩
  have v0 : (0:ℝ)∈Icc (-R) R := ⟨by linarith,R0.le⟩
  have vl : l∈Icc (-R) R := ⟨lM.1,lM.2.trans R0.le⟩
  have vr : r∈Icc (-R) R := ⟨by linarith [rM.1],rM.2⟩
  have la : l<a := by
    have le : l≤a := lM.2.trans a0
    refine lt_of_le_of_ne le ?_
    intro e
    have aZ : a=0 := le_antisymm (e ▸ lM.2) a0
    have hZ : h=0 := Fl.symm.trans (e ▸ Fa)
    rcases away with h|h <;> linarith
  have rz : 0<r := by
    have zr := a0.trans rM.1
    refine lt_of_le_of_ne zr ?_
    intro e
    have az : a=0 := le_antisymm (rM.1.trans e.ge) a0
    have hz : h=0 := Fr.symm.trans (e ▸ F0)
    rcases away with h|h <;> linarith
  have lz := CV.lt_slope_of_hasDerivAt vl va la ld.hasDerivAt
  have zr := CV.slope_lt_of_hasDerivAt v0 vr rz rd.hasDerivAt
  rw [slope_def_field,Fa,Fl] at lz
  rw [slope_def_field,Fr,F0,sub_zero,sub_zero] at zr
  exact ⟨lz.trans_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    (div_nonneg h0 rz.le).trans_lt zr⟩

#print axioms seed_real_outer_roots_derivatives_nonzero
end
end LeanSuite.PPTSlot
