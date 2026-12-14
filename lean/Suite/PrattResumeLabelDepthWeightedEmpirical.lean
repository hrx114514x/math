import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1500000

variable {α X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

def prattLabelFiniteAtomicMeasure (A : Finset α) (w : α→ℝ) (x : α→X) : Measure X :=
  ∑ a∈A,ENNReal.ofReal (w a) • Measure.dirac (x a)

theorem pratt_label_finite_atomic_measure_apply (A : Finset α) (w : α→ℝ) (x : α→X)
    (hW : ∀ a∈A,0≤w a) (S : Set X) :
    prattLabelFiniteAtomicMeasure A w x S=
      ENNReal.ofReal (∑ a∈A.filter (fun a=>x a∈S),w a) := by
  rw [prattLabelFiniteAtomicMeasure,Measure.finset_sum_apply,Finset.sum_filter,
    ENNReal.ofReal_sum_of_nonneg (by
      intro a ha; split_ifs; exacts [hW a ha,le_rfl])]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Measure.smul_apply,Measure.dirac_apply,smul_eq_mul]
  by_cases h : x a∈S <;> simp [h]

theorem pratt_label_finite_atomic_integral (A : Finset α) (w : α→ℝ) (x : α→X)
    (hW : ∀ a∈A,0≤w a) (F : X→ℝ) :
    (∫ y,F y ∂prattLabelFiniteAtomicMeasure A w x)=∑ a∈A,w a*F (x a) := by
  unfold prattLabelFiniteAtomicMeasure
  rw [integral_finset_sum_measure (fun a _=>integrable_dirac.smul_measure (by simp))]
  apply Finset.sum_congr rfl
  intro a ha
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hW a ha),smul_eq_mul]

def prattLabelFiniteAtomicProbability (A : Finset α) (w : α→ℝ) (x : α→X)
    (hW : ∀ a∈A,0≤w a) (hA : 0<∑ a∈A,w a) : ProbabilityMeasure X := by
  let Z : ℝ := ∑ a∈A,w a
  let wN (a : α) := w a/Z
  have hN (a) (ha : a∈A) : 0≤wN a := div_nonneg (hW a ha) hA.le
  refine ⟨prattLabelFiniteAtomicMeasure A wN x,⟨?_⟩⟩
  rw [pratt_label_finite_atomic_measure_apply A wN x hN]
  simp only [mem_univ,wN,←Finset.sum_div]
  rw [show A.filter (fun _ : α=>True)=A by ext a; simp]
  rw [show (∑ a∈A,w a)/Z=1 by exact div_self hA.ne',ENNReal.ofReal_one]

theorem pratt_label_finite_atomic_probability_apply (A : Finset α) (w : α→ℝ) (x : α→X)
    (hW : ∀ a∈A,0≤w a) (hA : 0<∑ a∈A,w a) (S : Set X) :
    (prattLabelFiniteAtomicProbability A w x hW hA : Measure X) S=
      ENNReal.ofReal ((∑ a∈A.filter (fun a=>x a∈S),w a)/(∑ a∈A,w a)) := by
  change prattLabelFiniteAtomicMeasure A (fun a=>w a/(∑ a∈A,w a)) x S=_
  rw [pratt_label_finite_atomic_measure_apply]
  · rw [Finset.sum_div]
  · exact fun a ha=>div_nonneg (hW a ha) hA.le

theorem pratt_label_finite_atomic_probability_integral (A : Finset α) (w : α→ℝ) (x : α→X)
    (hW : ∀ a∈A,0≤w a) (hA : 0<∑ a∈A,w a) (F : X→ℝ) :
    (∫ y,F y ∂(prattLabelFiniteAtomicProbability A w x hW hA : Measure X))=
      (∑ a∈A,w a*F (x a))/(∑ a∈A,w a) := by
  change (∫ y,F y ∂prattLabelFiniteAtomicMeasure A (fun a=>w a/(∑ a∈A,w a)) x)=_
  rw [pratt_label_finite_atomic_integral]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro _ _
    ring
  · exact fun a ha=>div_nonneg (hW a ha) hA.le

#print axioms pratt_label_finite_atomic_probability_apply
#print axioms pratt_label_finite_atomic_probability_integral
end
end Pratt
