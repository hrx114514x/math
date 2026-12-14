import Suite.PPTV24QuantBoundedRealChain
import Suite.PPTV24QuantSourceNextProj
import Suite.PPTV24QuantSourceMassCorrection
import Suite.PPTV24QuantDefectWitness
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (form marginalL)
noncomputable section

structure QuantSourceUniformModel (A B P : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype P]
    (cap n s q a : ℕ) where
  R : ℝ→Matrix (A×B) (A×B) ℂ
  anchor : A→ℂ
  u : P→Fin s→A→ℂ
  Proj : P→Fin s→Matrix B B ℂ
  delta : ℝ
  traceConstant : ℝ
  errorConstant : ℝ
  delta_pos : 0<delta
  trace_nonneg : 0≤traceConstant
  error_nonneg : 0≤errorConstant
  anchor_real : ∀ i,star (anchor i)=anchor i
  u_real : ∀ p j i,star (u p j i)=u p j i
  proj_hermitian : ∀ p j,(Proj p j).IsHermitian
  proj_idempotent : ∀ p j,Proj p j*Proj p j=Proj p j
  multiplicity : QuantitativeMultiplicity q s Proj
  chain : ∀ t : ℝ,0<t→t≤delta→BoundedRealPPTChain cap n A B (R t)
  ker : ∀ (t : ℝ),0<t→t≤delta→∀ p j v,R t*ᵥLeanSuite.GlueV10.tensorVec (u p j) (Proj p j*ᵥv)=0
  trace : ∀ t : ℝ,0<t→t≤delta→(R t).trace.re≤traceConstant*((t^a)⁻¹)^6
  anchor_norm : ∀ t : ℝ,0<t→t≤delta→form (marginalL (R t)) anchor anchor=1
  defect : ∀ t : ℝ,0<t→t≤delta→∀ p,
    (form (marginalL (R t)) (quantTestDefect anchor u p) (quantTestDefect anchor u p)).re≤errorConstant*t^a

variable {A B P : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype P]
variable {cap n s q a : ℕ}

def QuantSourceUniformModel.occurrenceEuclideanBudget
    (S : QuantSourceUniformModel A B P cap n s q a) : ℝ :=
  ∑ p,∑ j,quadSize (S.u p j)

def QuantSourceUniformModel.occurrenceConstant
    (S : QuantSourceUniformModel A B P cap n s q a) : ℝ :=
  max 1 (S.traceConstant*S.occurrenceEuclideanBudget)

theorem quant_source_occurrence_constant_ge_one
    (S : QuantSourceUniformModel A B P cap n s q a) : 1≤S.occurrenceConstant := le_max_left _ _

theorem quant_source_uniform_occurrence_energy
    (S : QuantSourceUniformModel A B P cap n s q a) (t : ℝ) (t0 : 0<t) (td : t≤S.delta)
    (p : P) (j : Fin s) :
    (form (marginalL (S.R t)) (S.u p j) (S.u p j)).re≤S.occurrenceConstant*((t^a)⁻¹)^6 := by
  classical
  let W := marginalL (S.R t)
  let z := S.u p j
  have link := quant_real_ppt_chain_link (quant_bounded_chain_forget (S.chain t t0 td))
  have Wp := LeanSuite.GlueV10.marginalL_psd link.1
  have hQ : quadSize z≤S.occurrenceEuclideanBudget := by
    unfold QuantSourceUniformModel.occurrenceEuclideanBudget
    exact (Finset.single_le_sum (fun i _=>quadSize_nonneg (S.u p i)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun r _=>Finset.sum_nonneg (fun i _=>quadSize_nonneg (S.u r i))) (Finset.mem_univ p))
  have H := quant_source_form_energy_by_trace W Wp z
  have htr : W.trace.re≤S.traceConstant*((t^a)⁻¹)^6 := by
    unfold W
    rw [link_input_marginal_trace]
    exact S.trace t t0 td
  let v := ((t^a)⁻¹)^6
  have v0 : 0≤v := pow_nonneg (inv_nonneg.mpr (pow_nonneg t0.le _)) _
  calc
    _ ≤ W.trace.re*quadSize z := H
    _ ≤ (S.traceConstant*v)*S.occurrenceEuclideanBudget :=
      mul_le_mul htr hQ (quadSize_nonneg _) (mul_nonneg S.trace_nonneg v0)
    _= (S.traceConstant*S.occurrenceEuclideanBudget)*v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) v0

#print axioms quant_source_uniform_occurrence_energy
end
end LeanSuite.PPTSlot

