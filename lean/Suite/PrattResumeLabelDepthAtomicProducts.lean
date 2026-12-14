import Suite.PrattResumeLabelDepthWeightedEmpirical
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1700000

variable {α ι X : Type*} [Fintype α] [Fintype ι]
  [MeasurableSpace X] [MeasurableSingletonClass X]

theorem pratt_label_atomic_product_exact (w : α→ℝ) (x : α→X) (hW : ∀ a,0≤w a) :
    (Measure.pi (fun _ : ι=>prattLabelFiniteAtomicMeasure Finset.univ w x))=
      prattLabelFiniteAtomicMeasure (Finset.univ : Finset (ι→α))
        (fun a=>∏ i,w (a i)) (fun a i=>x (a i)) := by
  let μ := prattLabelFiniteAtomicMeasure Finset.univ w x
  letI : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [pratt_label_finite_atomic_measure_apply _ _ _ (fun a _=>hW a)]
    exact ENNReal.ofReal_lt_top⟩
  change Measure.pi (fun _ : ι=>μ)=_
  refine Measure.pi_eq (fun S _=>?_ )
  have hf (a : ι→α) :
      (if (fun i=>x (a i))∈pi univ S then ∏ i,w (a i) else 0)=
        ∏ i,if x (a i)∈S i then w (a i) else 0 := by
    by_cases h : ∀ i,x (a i)∈S i
    · rw [if_pos (by simpa only [mem_univ_pi] using h)]
      exact Finset.prod_congr rfl (fun i _=>(if_pos (h i)).symm)
    · rw [if_neg (by simpa only [mem_univ_pi] using h)]
      push_neg at h
      obtain ⟨i,hi⟩:=h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
  rw [pratt_label_finite_atomic_measure_apply _ _ _ (fun a _=>Finset.prod_nonneg (fun i _=>hW (a i)))]
  simp_rw [show ∀ i,μ (S i)=ENNReal.ofReal (∑ a∈Finset.univ.filter (fun a=>x a∈S i),w a)
    from fun i=>pratt_label_finite_atomic_measure_apply _ _ _ (fun a _=>hW a) _]
  rw [←ENNReal.ofReal_prod_of_nonneg (fun i _=>Finset.sum_nonneg (fun a _=>hW a))]
  congr 1
  simp_rw [Finset.sum_filter]
  rw [show (∏ i,∑ a : α,if x a∈S i then w a else 0)=
        ∑ a : ι→α,∏ i,if x (a i)∈S i then w (a i) else 0 by
    simpa only [Fintype.piFinset_univ] using
      (Finset.prod_univ_sum (fun _ : ι=>(Finset.univ : Finset α))
        (fun i a=>if x a∈S i then w a else 0))]
  exact Finset.sum_congr rfl (fun a _=>hf a)

theorem pratt_label_atomic_product_integral (w : α→ℝ) (x : α→X) (hW : ∀ a,0≤w a)
    (F : (ι→X)→ℝ) :
    (∫ z,F z ∂(Measure.pi (fun _ : ι=>prattLabelFiniteAtomicMeasure Finset.univ w x)))=
      ∑ a : ι→α,(∏ i,w (a i))*F (fun i=>x (a i)) := by
  rw [pratt_label_atomic_product_exact w x hW]
  exact pratt_label_finite_atomic_integral _ _ _ (fun a _=>Finset.prod_nonneg (fun i _=>hW (a i))) F

#print axioms pratt_label_atomic_product_exact
#print axioms pratt_label_atomic_product_integral
end
end Pratt
