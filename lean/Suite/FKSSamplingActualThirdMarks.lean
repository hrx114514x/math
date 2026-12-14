import Suite.FKSSamplingActualMarkBudget

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 970000
set_option linter.unusedSectionVars false
variable {E : Type} [DecidableEq E] [Fintype E] 
variable (I : Finset E→Finset E→Type) [∀ s t, DecidableEq (I s t)]

/-- Exact third-sample count for actual dependent component types.
The success events may depend on all three samples simultaneously. -/
theorem independent_third_sample_dependent_accounting (p : Finset E→ℝ)
    (hp : ∀ m,0≤p m) (hP : (∑ m,p m)=1)
    (base : ∀ s t,Finset (I s t))
    (good : ∀ s t,Finset E→I s t→Bool)
    (left right : Finset E→Finset E→ℝ) (c : ℝ)
    (hGood : ∀ s t i, i∈base s t → c≤∑ u,if good s t u i = true then p u else 0)
    (hMarks : ∀ s t u,
      (((base s t).filter (fun i : I s t => good s t u i = true)).card:ℝ)≤left s u+right t u) :
    c*independentMean p (fun s t=>((base s t).card:ℝ))
      ≤ independentMean p left+independentMean p right := by
  classical
  let Q (s t u : Finset E) : ℝ := (((base s t).filter (fun i : I s t => good s t u i = true)).card:ℝ)
  have hPoint (s t : Finset E) :
      c*((base s t).card:ℝ) ≤ ∑ u,p u*Q s t u := by
    calc
      _ = ∑ _i∈base s t,c := by simp [mul_comm]
      _ ≤ ∑ i∈base s t,∑ u,if good s t u i = true then p u else 0 :=
        Finset.sum_le_sum (fun i hi=>hGood s t i hi)
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u _
        unfold Q
        rw [← Finset.sum_filter]
        simp [mul_comm]
  have hPoint' (s t : Finset E) :
      (∑ u,p u*Q s t u) ≤ (∑ u,p u*left s u)+(∑ u,p u*right t u) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun u _=>by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hMarks s t u) (hp u))
  rw [← sample_mean_scale]
  have H : independentMean p (fun s t=>c*((base s t).card:ℝ)) ≤
      independentMean p (fun s t=>(∑ u,p u*left s u)+(∑ u,p u*right t u)) := by
    unfold independentMean
    exact Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun t _ =>
      mul_le_mul_of_nonneg_left ((hPoint s t).trans (hPoint' s t)) (mul_nonneg (hp s) (hp t))))
  rw [sample_mean_add] at H
  rw [sample_mean_left p hP] at H
  have R : independentMean p (fun _s t=>∑ u,p u*right t u)=independentMean p right := by
    rw [independentMean_swap p, sample_mean_left p hP]
    unfold independentMean
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [R] at H
  have L : (∑ s,p s*(∑ u,p u*left s u))=independentMean p left := by
    unfold independentMean
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [L] at H
  exact H

#print axioms independent_third_sample_dependent_accounting
end
end FKS
