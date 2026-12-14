import Suite.PPTV23ClockChannel
import Suite.PPTV23MarkovReset
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Matrix.L2OpNorm ComplexOrder
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K]
local notation "M" => Matrix K K ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "S" => Matrix (K×K) (K×K) ℂ
local notation "J" => PPTChoi.choi

def superMatrix : E ≃ₐ[ℂ] S :=
  LinearMap.toMatrixAlgEquiv (Matrix.stdBasis ℂ K K)

def ChoiLinear : E→ₗ[ℂ]S where
  toFun := J
  map_add' := choi_add_linear
  map_smul' := fun c F => choi_smul_linear F c

def superMatrixChoi : S→ₗ[ℂ]S :=
  ChoiLinear.comp superMatrix.symm.toLinearMap

theorem superMatrixChoi_actual (F : E) : superMatrixChoi (superMatrix F)=J F := by
  simp [superMatrixChoi,ChoiLinear]

theorem superMatrix_power (F : E) (n : ℕ) : (superMatrix F)^n=superMatrix (mapPower0 F n) := by
  induction n with
  | zero => simp [mapPower0,show (LinearMap.id:E)=1 from rfl]
  | succ n ih =>
    rw [pow_succ',ih,mapPower0,show F.comp (mapPower0 F n)=F*(mapPower0 F n) from rfl,map_mul]

def poissonMap (F : E) (t : ℝ) : E := superMatrix.symm (poissonFunctional (superMatrix F) t)

theorem poissonMap_semigroup (F : E) (s t : ℝ) :
    poissonMap F (s+t)=(poissonMap F s).comp (poissonMap F t) := by
  change _=poissonMap F s*poissonMap F t
  rw [poissonMap,poissonFunctional_add,map_mul]
  rfl

theorem poissonMap_unit (F : E) : poissonMap F 0=LinearMap.id := by
  rw [poissonMap,poissonFunctional_zero,map_one]
  rfl

theorem poissonMap_choi_HasSum (F : E) (t : ℝ) :
    HasSum (fun n : ℕ => poissonWeight t n • J (mapPower0 F n)) (J (poissonMap F t)) := by
  have h : Continuous (superMatrixChoi : S→S) := LinearMap.continuous_of_finiteDimensional _
  have z := (poissonFunctional_series (superMatrix F) t).map
    ((superMatrixChoi : S→ₗ[ℂ] S).restrictScalars ℝ) h
  change HasSum (fun n => superMatrixChoi (poissonWeight t n • (superMatrix F)^n))
    (superMatrixChoi (poissonFunctional (superMatrix F) t)) at z
  convert z using 1
  funext n
  rw [superMatrix_power]
  have e := ((superMatrixChoi : S→ₗ[ℂ]S).restrictScalars ℝ).map_smul
    (poissonWeight t n) (superMatrix F ^ n)
  change superMatrixChoi (poissonWeight t n • superMatrix F ^ n) =
    poissonWeight t n • superMatrixChoi (superMatrix F ^ n) at e
  rw [superMatrix_power,superMatrixChoi_actual] at e
  exact e.symm

def resetMap (F D : E) (l g t : ℝ) : E := superMatrix.symm (resetFunctional (superMatrix F) (superMatrix D) l g t)

theorem resetMap_decomposition (F D : E) (l g t : ℝ) :
    resetMap F D l g t=Real.exp (-(g*t))•poissonMap F (l*t)+(1-Real.exp (-(g*t)))•D := by
  have sm (r : ℝ) (X : S) : superMatrix.symm (r•X)=r•(superMatrix.symm X) := by
    calc
      _ = superMatrix.symm ((algebraMap ℝ ℂ r)•X) := by rw [IsScalarTower.algebraMap_smul]
      _ = (algebraMap ℝ ℂ r)•(superMatrix.symm X) := map_smul _ _ _
      _ = _ := IsScalarTower.algebraMap_smul ℂ r _
  simp only [resetMap,resetFunctional,poissonMap,map_add,sm,AlgEquiv.symm_apply_apply]

theorem resetMap_semigroup (F D : E) (l g s t : ℝ) (id : D.comp D=D)
    (left : F.comp D=D) (right : D.comp F=D) :
    resetMap F D l g (s+t)=(resetMap F D l g s).comp (resetMap F D l g t) := by
  change _=resetMap F D l g s*resetMap F D l g t
  have go (A B : E) (h : A*B=D) : superMatrix A * superMatrix B=superMatrix D := by
    rw [← map_mul,h]
  rw [resetMap,resetFunctional_add _ _ (go D D id) _ _ _ _ (go F D left) (go D F right),map_mul]
  rfl

#print axioms poissonMap_choi_HasSum
#print axioms resetMap_semigroup
end
end LeanSuite.PPTSlot
