import Suite.FKSSamplingActualFiniteRun
import Suite.FKSSamplingIterationPolynomial
import Suite.SamplingSupport

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem sampling_compress_actual_rational_list (ed : E → Finset V) (L : List (SamplingAtom E))
    (hL : SamplingListProbability ed L) (y : E → ℚ) (hY : ∀ e,samplingLawListMarginal e L=y e) :
    ∃ (I : Type) (inst : Fintype I) (m : I → Finset E) (w : I → ℚ),
      @Fintype.card I inst ≤ Fintype.card E+1 ∧ (∀ i,Matching ed (m i)) ∧
      (∀ i,0<w i) ∧ (∑ i,w i)=1 ∧ ∀ e,(∑ i,if e∈m i then w i else 0)=y e := by
  classical
  let w (m : Finset E) := finiteSamplingListWeight m L
  let S := (Finset.univ : Finset (Finset E)).filter (fun m=>0<w m)
  have hw (m : Finset E) : 0 ≤ w m := sampling_list_weight_nonnegative ed L hL.1 m
  have hz (m : Finset E) (hm : m∉S) : w m=0 := by
    have H : ¬0<w m := fun H=>hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩)
    exact le_antisymm (le_of_not_gt H) (hw m)
  have hSum : (∑ i : ↥S,w i.val)=1 := by
    rw [← Finset.sum_subtype S (fun _=>Iff.rfl) w]
    calc
      _ = ∑ m,w m := Finset.sum_subset (Finset.subset_univ _) (fun m _ hm=>hz m hm)
      _ = _ := (sampling_list_weight_total L).trans hL.2
  have hM (e : E) : (∑ i : ↥S,if e∈i.val then w i.val else 0)=y e := by
    rw [← Finset.sum_subtype S (fun _=>Iff.rfl) (fun m=>if e∈m then w m else 0)]
    calc
      _ = ∑ m,if e∈m then w m else 0 := Finset.sum_subset (Finset.subset_univ _)
        (fun m _ hm=>by simp [hz m hm])
      _ = _ := (sampling_list_weight_marginal L e).trans (hY e)
  obtain ⟨I,inst,m,weights,hI,hM',hW,hU,hExact⟩ :=
    LeanSuite.SamplingSupport.compress_existing_rational_matching_law (Matching ed)
      (fun i : ↥S=>i.val) (fun i=>w i.val)
      (fun i=>sampling_list_positive_weight_matching ed L hL.1 i.val (Finset.mem_filter.mp i.property).2)
      (fun i=>hw i.val) hSum
  letI := inst
  exact ⟨I,inst,m,weights,hI,hM',hW,hU,fun e=>(hExact e).trans (hM e)⟩

/-- Once the one-price stable comparison is discharged, the actual
reduced-instance rational iteration and exact support reduction follow
together, with an input-independent polynomial update bound. -/
theorem sampling_reduced_support_from_true_stability :
    ∃ K : ℕ,∃ C : ℝ,0<C ∧ ∀ (ed : E → Finset V) (x : E → ℝ) (y : E → ℚ) (n : ℕ),
      2 ≤ n  →  E  →  Fintype.card E ≤ n  →  (∀ i,(y i:ℝ)=edgeMass ed x i)  → 
      (∀ i,0 ≤ y i∧y i ≤ 1)  →  HasReducedSamplingGap ed x n  →  (∀ e,(ed e).Nonempty)  → 
      (∀ L,SamplingListProbability ed L → ∀ h : E → ℝ,
        ActualSamplingStableComparison ed h (actualSamplingListLaw (actualListClip y L)) n)  → 
      ∃ (steps : List (Finset E×ℕ)) (I : Type) (inst : Fintype I) (m : I → Finset E) (w : I → ℚ),
        (steps.length:ℝ) ≤ C*(n:ℝ)^K ∧
        @Fintype.card I inst ≤ Fintype.card E+1 ∧ (∀ i,Matching ed (m i)) ∧
        (∀ i,0<w i) ∧ (∑ i,w i)=1 ∧ ∀ e,(∑ i,if e∈m i then w i else 0)=y e := by
  obtain ⟨K,C,hC,H⟩ := sampling_iteration_fuel_polynomial
  refine ⟨K,C,hC,?_⟩
  intro ed x y n hn e₀ hnE hY hy hRed hne hStable
  obtain ⟨N,hPoly,hCut⟩ := H n hn
  obtain ⟨steps,L,hSteps,hL,hMarg,_⟩ :=
    actual_reduced_rational_sampler_exact_from_stability ed x y n N hn e₀ hnE hY hy hRed hne hStable hCut
  obtain ⟨I,inst,m,w,hI,hm,hw,hP,hExact⟩ := sampling_compress_actual_rational_list ed L hL y hMarg
  letI := inst
  have hN : (steps.length:ℝ) ≤ (N:ℝ) := by exact_mod_cast hSteps
  exact ⟨steps,I,inst,m,w,hN.trans hPoly,hI,hm,hw,hP,hExact⟩

#print axioms sampling_compress_actual_rational_list
#print axioms sampling_reduced_support_from_true_stability
end
end FKS
