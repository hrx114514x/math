import Suite.PrattFiniteMeshTV
import Suite.PrattResumeW2Glue
import Suite.PrattResumeLabelDepthWeightedEmpirical

namespace Pratt
open MeasureTheory Set
open scoped BigOperators ENNReal Classical
noncomputable section

def prattMeshAtomLaw {I : Type*} [Fintype I] (w x : I→ℝ) : Measure ℝ :=
  prattLabelFiniteAtomicMeasure Finset.univ w x

/-- A real coupling of actual finite-mesh laws at shared locations.
Its squared transport cost is controlled by the common-mass residual;
no monotone rearrangement or optimal-coupling witness is assumed. -/
theorem pratt_W₂_finite_common_mesh {I : Type*} [Fintype I]
    (w v x : I→ℝ) (R : ℝ)
    (hw : ∀ i,0≤w i) (hv : ∀ i,0≤v i)
    (sw : ∑ i,w i=1) (sv : ∑ i,v i=1)
    (hX : ∀ i,x i∈Icc (-R) R) :
    (prattQuadraticCouplingCosts (prattMeshAtomLaw w x) (prattMeshAtomLaw v x)).Nonempty ∧
    prattSquaredW₂ (prattMeshAtomLaw w x) (prattMeshAtomLaw v x) ≤
        (2*R)^2*(∑ i,|w i-v i|)/2 := by
  let W := PrattFiniteMeshTV.coupling w v
  obtain ⟨Z,L,M,P⟩ := PrattFiniteMeshTV.actual_mesh_coupling w v x R hw hv sw sv hX
  let J : Measure (ℝ×ℝ) := prattLabelFiniteAtomicMeasure (Finset.univ : Finset (I×I))
    (fun p=>W p.1 p.2) (fun p=>(x p.1,x p.2))
  have Z' : ∀ p : I×I,0≤W p.1 p.2 := fun p=>Z p.1 p.2
  have L' (i : I) : ∑ j,W i j=w i := L i
  have M' (j : I) : ∑ i,W i j=v j := M j
  have hJ : IsProbabilityMeasure J := by
    constructor
    dsimp [J]
    rw [pratt_label_finite_atomic_measure_apply _ _ _ (fun p _=>Z' p)]
    simp [Fintype.sum_prod_type,L',sw]
  have JL : J.map Prod.fst=prattMeshAtomLaw w x := by
    ext S hS
    rw [Measure.map_apply measurable_fst hS]
    unfold J prattMeshAtomLaw
    rw [pratt_label_finite_atomic_measure_apply _ _ _ (fun p _=>Z' p),
      pratt_label_finite_atomic_measure_apply _ _ _ (fun p _=>hw p)]
    congr 1
    simp only [Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases H : x i∈S
    · simp [H,L']
    · simp [H]
  have JR : J.map Prod.snd=prattMeshAtomLaw v x := by
    ext S hS
    rw [Measure.map_apply measurable_snd hS]
    unfold J prattMeshAtomLaw
    rw [pratt_label_finite_atomic_measure_apply _ _ _ (fun p _=>Z' p),
      pratt_label_finite_atomic_measure_apply _ _ _ (fun p _=>hv p)]
    congr 1
    simp only [Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases H : x i∈S
    · simp [H,M']
    · simp [H]
  have I : Integrable (fun x : ℝ×ℝ=>(x.1-x.2)^2) J := by
    unfold J prattLabelFiniteAtomicMeasure
    rw [integrable_finset_sum_measure]
    intro p hp
    exact integrable_dirac.smul_measure (by simp)
  have Q : prattCouplingCost J ∈ prattQuadraticCouplingCosts (prattMeshAtomLaw w x) (prattMeshAtomLaw v x) :=
    ⟨J,hJ,JL,JR,I,rfl⟩
  refine ⟨⟨_,Q⟩,(csInf_le (pratt_costs_bddBelow _ _) Q).trans ?_⟩
  have h2 := PrattFiniteMeshTV.twice_residual_eq_sum_abs w v sw sv
  have h3 : PrattFiniteMeshTV.residual w v=(∑ i,|w i-v i|)/2 := by linarith
  rw [prattCouplingCost]
  unfold J
  rw [pratt_label_finite_atomic_integral _ _ _ (fun p _=>Z' p), Fintype.sum_prod_type]
  rw [mul_div_assoc,←h3]
  exact P

end
end Pratt

#print axioms Pratt.pratt_W₂_finite_common_mesh
