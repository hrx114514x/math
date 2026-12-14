import Suite.PPTV23ReversibleEulerCP
import Suite.PPTV23PoissonObservables

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators Matrix.L2OpNorm ComplexOrder Topology
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K]
local notation "M" => Matrix K K ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "C" => Matrix (K×K) (K×K) ℂ
local notation "J" => PPTChoi.choi

def expGenerator (L : E) (t : ℝ) : E :=
  superMatrix.symm (NormedSpace.exp ℝ (t•superMatrix L))

theorem expGenerator_choi_HasSum (L : E) (t : ℝ) :
    HasSum (fun n : ℕ => (t^n/(n.factorial:ℝ))•J (mapPower0 L n)) (J (expGenerator L t)) := by
  have h : Continuous (superMatrixChoi : C→C) := LinearMap.continuous_of_finiteDimensional _
  have z := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) (t•superMatrix L)).map
    ((superMatrixChoi : C→ₗ[ℂ]C).restrictScalars ℝ) h
  convert z using 1
  funext n
  change _=superMatrixChoi ((n.factorial:ℝ)⁻¹ • (t•superMatrix L)^n)
  rw [smul_pow,superMatrix_power,smul_smul]
  have e := ((superMatrixChoi : C→ₗ[ℂ]C).restrictScalars ℝ).map_smul
    ((n.factorial:ℝ)⁻¹*t^n) (superMatrix (mapPower0 L n))
  change superMatrixChoi (((n.factorial:ℝ)⁻¹*t^n)•superMatrix (mapPower0 L n))=
    ((n.factorial:ℝ)⁻¹*t^n)•superMatrixChoi (superMatrix (mapPower0 L n)) at e
  rw [e,superMatrixChoi_actual,div_eq_mul_inv,mul_comm]

theorem generator_power_observable (L : E) (obs : M→ₗ[ℂ]ℂ) (rate : ℝ)
    (h : ∀ X,obs (L X)=(rate:ℂ)*obs X) (n : ℕ) (X : M) :
    obs (mapPower0 L n X)=(rate:ℂ)^n*obs X := by
  induction n with
  | zero => simp [mapPower0]
  | succ n ih => rw [mapPower0,LinearMap.comp_apply,h,ih,pow_succ',mul_assoc]

theorem expGenerator_observable_eigen (L : E) (obs : M→ₗ[ℂ]ℂ) (rate t : ℝ)
    (h : ∀ X,obs (L X)=(rate:ℂ)*obs X) (X : M) :
    obs (expGenerator L t X)=(Real.exp (t*rate):ℂ)*obs X := by
  let V := obs.comp (choiApplyObs X)
  have hc : Continuous (V:C→ℂ) := LinearMap.continuous_of_finiteDimensional _
  have z := (expGenerator_choi_HasSum L t).map (V.restrictScalars ℝ) hc
  have form (G : E) : V (J G)=obs (G X) := by simp [V,choiApplyObs_eval]
  change HasSum (fun n => V ((t^n/(n.factorial:ℝ))•J (mapPower0 L n))) (V (J (expGenerator L t))) at z
  rw [form] at z
  have e : (fun n => V ((t^n/(n.factorial:ℝ))•J (mapPower0 L n)))=
      fun n => (((t*rate)^n/(n.factorial:ℝ):ℝ):ℂ)*obs X := by
    funext n
    change (V.restrictScalars ℝ) ((t^n/(n.factorial:ℝ))•J (mapPower0 L n))=_
    rw [map_smul]
    change ((t^n/(n.factorial:ℝ):ℝ):ℂ)*V (J (mapPower0 L n))=_
    rw [form,generator_power_observable _ _ _ h n X]
    push_cast
    ring
  rw [e] at z
  have z' := (NormedSpace.expSeries_div_summable ℝ (t*rate)).hasSum
  rw [← real_exp_series] at z'
  have hsum := (z'.smul_const (obs X))
  exact z.unique hsum

#print axioms expGenerator_observable_eigen
end
end LeanSuite.PPTSlot
