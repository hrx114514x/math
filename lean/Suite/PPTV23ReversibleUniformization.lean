import Suite.PPTV23ReversibleEndpointAssembly

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Matrix.L2OpNorm
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K]
local notation "M" => Matrix K K ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "C" => Matrix (K×K) (K×K) ℂ
local notation "J" => PPTChoi.choi

def uniformizedMap (L : E) (c : ℝ) : E := LinearMap.id+((c⁻¹:ℝ):ℂ)•L

theorem exponential_uniformization (L : E) (c t : ℝ) (hc : c≠0) :
    expGenerator L t=poissonMap (uniformizedMap L c) (c*t) := by
  unfold expGenerator poissonMap poissonFunctional
  congr 1
  let X : C := superMatrix L
  have pre : (c*t)•superMatrix (uniformizedMap L c) = (c*t)•(1:C)+t•X := by
    unfold uniformizedMap
    rw [show (LinearMap.id:E)=1 from rfl,map_add,map_one,map_smul,smul_add]
    change _+(((c*t:ℝ):ℂ)•(((c⁻¹:ℝ):ℂ)•X))=_+((t:ℂ)•X)
    rw [smul_smul,← Complex.ofReal_mul]
    have h : c*t*c⁻¹=t := by field_simp
    rw [h]
  rw [pre]
  have e : (c*t)•(1:C)=algebraMap ℝ C (c*t) := (Algebra.algebraMap_eq_smul_one (c*t)).symm
  have w : Commute ((c*t)•(1:C)) (t•X) := by
    rw [e]
    exact Algebra.commute_algebraMap_left _ _
  rw [NormedSpace.exp_add_of_commute w,e,← NormedSpace.algebraMap_exp_comm]
  rw [← Real.exp_eq_exp_ℝ,Algebra.smul_def (Real.exp (-(c*t))),← mul_assoc,← map_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,map_one,one_mul]

theorem exponential_uniformized_choi_HasSum (L : E) (c t : ℝ) (hc : c≠0) :
    HasSum (fun n : ℕ => poissonWeight (c*t) n • J (mapPower0 (uniformizedMap L c) n))
      (J (expGenerator L t)) := by
  rw [exponential_uniformization L c t hc]
  exact poissonMap_choi_HasSum _ _

#print axioms exponential_uniformized_choi_HasSum
end
end LeanSuite.PPTSlot
