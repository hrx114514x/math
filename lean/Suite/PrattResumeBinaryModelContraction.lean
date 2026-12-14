import Suite.PrattResumeBinaryCoupledMoments
namespace Pratt
open MeasureTheory Set Real
open scoped Interval
noncomputable section
set_option maxHeartbeats 850000

def prattBinaryUnitUniform : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure prattBinaryUnitUniform := by
  constructor
  rw [prattBinaryUnitUniform, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
  norm_num

theorem pratt_continuous_uniform_integrable {f : ℝ→ℝ} (h : Continuous f) :
    Integrable f prattBinaryUnitUniform := (h.intervalIntegrable (μ:=volume) 0 1).1

theorem pratt_integral_uniform {f : ℝ→ℝ} :
    (∫ x,f x ∂prattBinaryUnitUniform) = (∫ x : ℝ in (0:ℝ)..1,f x) :=
  (intervalIntegral.integral_of_le (zero_le_one : (0:ℝ)≤1)).symm

theorem pratt_binary_weight_square_uniform :
    (∫ u : ℝ,u^2 ∂prattBinaryUnitUniform)+(∫ u : ℝ,(1-u)^2 ∂prattBinaryUnitUniform) = (2:ℝ)/3 := by
  have h1 : IntervalIntegrable (fun x : ℝ=>x^2) volume 0 1 :=
    (continuous_id.pow 2).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun x : ℝ=>(1-x)^2) volume 0 1 :=
    ((continuous_const.sub continuous_id).pow 2).intervalIntegrable 0 1
  rw [pratt_integral_uniform,pratt_integral_uniform,←intervalIntegral.integral_add h1 h2]
  exact binary_toll_exact_branch_weight_factor

theorem pratt_binary_step_uniform_theory {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : Ω→ℝ)
    (hz : Integrable z μ) (hz2 : Integrable (fun x=>z x^2) μ)
    (zc : (∫ x,z x ∂μ)=0) (b : ℝ→ℝ) (hb : Continuous b) :
    let T := prattBinaryStep b id (fun u=>1-u) z
    let ν := prattBinaryUnitUniform.prod (μ.prod μ)
    Integrable T ν ∧ Integrable (fun x=>T x^2) ν ∧
    (∫ x,T x ∂ν)=(∫ u,b u ∂prattBinaryUnitUniform) ∧
    (∫ x,T x^2 ∂ν)=(∫ u,b u^2 ∂prattBinaryUnitUniform)+(2/3)*(∫ x,z x^2 ∂μ) := by
  have cw : Continuous (fun u : ℝ=>1-u) := continuous_const.sub continuous_id
  obtain ⟨i,j,m,v⟩ := pratt_binary_centered_step_moments prattBinaryUnitUniform μ b id (fun u=>1-u) z
    (pratt_continuous_uniform_integrable hb) (pratt_continuous_uniform_integrable continuous_id)
    (pratt_continuous_uniform_integrable cw)
    (pratt_continuous_uniform_integrable (hb.pow 2))
    (pratt_continuous_uniform_integrable (continuous_id.pow 2))
    (pratt_continuous_uniform_integrable (cw.pow 2))
    (pratt_continuous_uniform_integrable (hb.mul continuous_id))
    (pratt_continuous_uniform_integrable (hb.mul cw))
    (pratt_continuous_uniform_integrable (continuous_id.mul cw)) hz hz2 zc
  refine ⟨i,j,m,?_⟩
  simpa only [id_eq,pratt_binary_weight_square_uniform] using v

theorem pratt_binary_exact_squared_coupling {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z z' : Ω→ℝ) (b : ℝ→ℝ)
    (h : Integrable (fun x=>z x-z' x) μ)
    (h2 : Integrable (fun x=>(z x-z' x)^2) μ)
    (h0 : (∫ x,z x-z' x ∂μ)=0) :
    let ν := prattBinaryUnitUniform.prod (μ.prod μ)
    let T := prattBinaryStep b id (fun u=>1-u)
    (∫ x,(T z x-T z' x)^2 ∂ν)=(2/3)*(∫ x,(z x-z' x)^2 ∂μ) := by
  dsimp only
  have e (x : ℝ×(Ω×Ω)) :
      prattBinaryStep b id (fun u=>1-u) z x-prattBinaryStep b id (fun u=>1-u) z' x =
        prattBinaryStep (fun _=>0) id (fun u=>1-u) (fun y=>z y-z' y) x := by
    unfold prattBinaryStep
    ring
  simp_rw [e]
  have q := (pratt_binary_step_uniform_theory μ _ h h2 h0 (fun _=>0) continuous_const).2.2.2
  simpa using q

theorem pratt_binary_toll_continuous : Continuous prattBinaryToll :=
  (continuous_id.add binaryTollLog_continuous).add
    (binaryTollLog_continuous.comp (continuous_const.sub continuous_id))

theorem pratt_binary_model_variance_recursion {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : Ω→ℝ)
    (hz : Integrable z μ) (hz2 : Integrable (fun x=>z x^2) μ)
    (zc : (∫ x,z x ∂μ)=0) :
    let T := prattBinaryStep prattBinaryToll id (fun u=>1-u) z
    let ν := prattBinaryUnitUniform.prod (μ.prod μ)
    Integrable T ν ∧ Integrable (fun x=>T x^2) ν ∧ (∫ x,T x ∂ν)=0 ∧
    (∫ x,T x^2 ∂ν)=(2-Real.pi^2/6)/3+(2/3)*(∫ x,z x^2 ∂μ) := by
  obtain ⟨i,j,m,v⟩ := pratt_binary_step_uniform_theory μ z hz hz2 zc prattBinaryToll
    pratt_binary_toll_continuous
  refine ⟨i,j,?_,?_⟩
  · rwa [pratt_integral_uniform,binary_toll_exact_mean] at m
  · rwa [pratt_integral_uniform,binary_toll_exact_variance] at v

theorem pratt_binary_variance_of_centered_fixed_model (s : ℝ)
    (h : s=(2-Real.pi^2/6)/3+(2/3)*s) : s=2-Real.pi^2/6 := by linarith

#print axioms pratt_binary_exact_squared_coupling
#print axioms pratt_binary_model_variance_recursion
end
end Pratt
