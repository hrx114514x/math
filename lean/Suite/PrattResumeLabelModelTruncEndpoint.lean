import Suite.PrattResumeLabelIEBracket
import Suite.PrattResumeLabelModelIntersection
import Suite.PrattV14SieveDensityUpper

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000

/-- The actual truncated inclusion-exclusion count differs from its
truncated density by at most one endpoint per included prime subset. -/
theorem pratt_label_model_trunc_endpoint (P : Finset ℕ) (q N d K : ℕ)
    (hP : ∀ p∈P,p.Prime) (hD : ∀ p∈P,¬p∣d) :
    |(∑ i∈Finset.range N,
      (prattLabelTruncatedIE P (fun p=>p∣d*(q+i)+1) K:ℝ)) -
      (N:ℝ)*truncatedBandDensity P (fun p=>(1/(p:ℝ))) K| ≤
      (boundedSieveSubsets P K).card := by
  let S := boundedSieveSubsets P K
  let C (V : Finset ℕ) := ((Finset.range N).filter (fun i=>∀ p∈V,p∣d*(q+i)+1)).card
  have E :
      (∑ i∈Finset.range N,
        (prattLabelTruncatedIE P (fun p=>p∣d*(q+i)+1) K:ℝ)) =
      ∑ V∈S,(-1:ℝ)^V.card*(C V:ℝ) := by
    simp_rw [pratt_label_ie_expansion,Int.cast_sum,Int.cast_ite,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro V hV
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    unfold C
    apply congrArg (fun S : Finset ℕ => (-1:ℝ)^V.card*(S.card:ℝ))
    ext i
    simp only [Finset.mem_filter]
  rw [E,←bounded_subsets_density_eq_truncated,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _V∈S,(1:ℝ) := by
      apply Finset.sum_le_sum
      intro V hV
      have hVS := ((boundedSieveSubsets_mem P V K).mp hV).1
      have HH := pratt_label_model_intersection_count V q N d
        (fun p hp=>hP p (hVS hp)) (fun p hp=>hD p (hVS hp))
      calc
        _ = |(-1:ℝ)^V.card*((C V:ℝ) - (N:ℝ)*(∏ p∈V,1/(p:ℝ)))| := by congr 1; ring
        _ = |(C V:ℝ) - (N:ℝ)*(∏ p∈V,1/(p:ℝ))| := by
          rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        _ ≤ 1 := HH
    _ = _ := by simp [S]

#print axioms pratt_label_model_trunc_endpoint
end
end Pratt
