import Suite.PPTV23PSDSeries

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Matrix.L2OpNorm ComplexOrder
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K]
local notation "M" => Matrix K K ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi
local notation "C" => Matrix (K×K) (K×K) ℂ

def choiApplyObs (X : M) : C→ₗ[ℂ]M where
  toFun Y := mapFromChoi Y X
  map_add' Y Z := by
    ext i j
    simp [mapFromChoi,mul_add,Finset.sum_add_distrib]
  map_smul' r Y := by
    ext i j
    simp [mapFromChoi,smul_eq_mul,Finset.mul_sum,mul_left_comm]

theorem choiApplyObs_eval (X : M) (F : E) : choiApplyObs X (J F)=F X := by
  have e : mapFromChoi (J F)=F := by
    apply choi_injective_actual
    exact choi_mapFromChoi _
  change mapFromChoi (J F) X=_
  rw [e]

theorem poisson_observable_constant {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (F : E) (t : ℝ) (obs : C→ₗ[ℂ]V) (c : V)
    (h : ∀ n, obs (J (mapPower0 F n))=c) :
    obs (J (poissonMap F t))=c := by
  let L := obs.restrictScalars ℝ
  have hc : Continuous (obs : C→V) := LinearMap.continuous_of_finiteDimensional _
  have z := (poissonMap_choi_HasSum F t).map L hc
  have ev : ∀ n, obs (poissonWeight t n•J (mapPower0 F n))=poissonWeight t n•c := by
    intro n
    change L (poissonWeight t n•J (mapPower0 F n))=_
    rw [map_smul]
    change poissonWeight t n•obs (J (mapPower0 F n))=_
    rw [h n]
  change HasSum (fun n => obs (poissonWeight t n•J (mapPower0 F n))) (obs (J (poissonMap F t))) at z
  rw [show (fun n => obs (poissonWeight t n•J (mapPower0 F n)))=(fun n => poissonWeight t n•c)
    from funext ev] at z
  have s := (poissonWeight_summable t).hasSum.smul_const c
  rw [poissonWeight_tsum,one_smul] at s
  exact z.unique s

theorem poisson_bistochastic_actual (F : E) (t : ℝ) (hu : F 1=1) (ht : ∀ X,(F X).trace=X.trace) :
    poissonMap F t 1=1 ∧ ∀ X,(poissonMap F t X).trace=X.trace := by
  constructor
  · have s := poisson_observable_constant F t (choiApplyObs 1) 1
      (fun n => (choiApplyObs_eval _ _).trans (mapPower0_unital_tp F hu ht n).1)
    rwa [choiApplyObs_eval] at s
  · intro X
    let obs := (Matrix.traceLinearMap (α:=ℂ) K ℂ).comp (choiApplyObs X)
    have go (G : E) : obs (J G)=(G X).trace := by
      change (choiApplyObs X (J G)).trace=_
      rw [choiApplyObs_eval]
    have s := poisson_observable_constant F t obs X.trace
      (fun n => (go _).trans ((mapPower0_unital_tp F hu ht n).2 X))
    rwa [go] at s

#print axioms poisson_bistochastic_actual
end
end LeanSuite.PPTSlot
