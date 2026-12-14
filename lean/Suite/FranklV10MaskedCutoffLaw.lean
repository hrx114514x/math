import Suite.FranklV10MaskedPriorityStatement
import Suite.FranklV10MaskedUniformThreshold

namespace FranklV10MaskedCutoffLaw
open Finset Set MeasureTheory FranklV10MaskedUniformThreshold FranklV10MaskedThresholdProcess
noncomputable section

def cutoffBits {n : ℕ} (u : Fin n→ℝ) (r : ℝ) : Fin n→Bool :=
  fun i => decide (u i≤r)

def bitMask {n : ℕ} (v : Fin n→Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i=true)

def cutoffEvent {n : ℕ} (r : ℝ) (v : Fin n→Bool) : Set (Fin n→ℝ) :=
  {u | cutoffBits u r=v}

theorem cutoffEvent_rectangle {n : ℕ} (r : ℝ) (v : Fin n→Bool) :
    cutoffEvent r v=Set.pi univ (fun i => if v i then Iic r else (Iic r)ᶜ) := by
  ext u
  simp only [cutoffEvent,mem_setOf_eq,Set.mem_pi,Set.mem_univ,true_implies,funext_iff,cutoffBits]
  apply forall_congr'
  intro i
  cases hv : v i <;> simp [hv,not_le]

theorem cutoffEvent_measurable {n : ℕ} (r : ℝ) (v : Fin n→Bool) :
    MeasurableSet (cutoffEvent r v) := by
  rw [cutoffEvent_rectangle]
  apply MeasurableSet.univ_pi
  intro i
  cases hv : v i
  · simpa only [hv,Bool.false_eq_true,if_false] using (measurableSet_Iic (a := r)).compl
  · simpa only [hv,if_true] using (measurableSet_Iic (a := r))

/-- An actual nondiscrete cutoff of independent uniform priorities
selects sites independently at rate r. -/
theorem cutoff_event_probability {n : ℕ} {r : ℝ} (hr : 0≤r) (hr' : r≤1) (v : Fin n→Bool) :
    (Measure.pi (fun _ : Fin n => unitUniform)) (cutoffEvent r v) =
      ENNReal.ofReal (∏ i : Fin n,bernoulliMass r (v i)) := by
  rw [cutoffEvent_rectangle,Measure.pi_pi,ENNReal.ofReal_prod_of_nonneg]
  · apply prod_congr rfl
    intro i _
    cases hv : v i
    · simp only [hv,bernoulliMass,Bool.false_eq_true,if_false]
      rw [measure_compl measurableSet_Iic (measure_ne_top _ _),measure_univ,unitUniform_le_fraction hr hr',
        ENNReal.ofReal_sub _ hr,ENNReal.ofReal_one]
    · simpa only [hv,bernoulliMass,if_true] using unitUniform_le_fraction hr hr'
  · intro i _
    cases hv : v i
    · exact sub_nonneg.mpr hr'
    · exact hr

/-- Exact expected arbitrary real cost of the cutoff mask, identified
with finite product Bernoulli averaging at the cutoff rate. -/
theorem cutoff_expected_cost {n : ℕ} {r : ℝ} (hr : 0≤r) (hr' : r≤1)
    (D : Finset (Fin n)→ℝ) :
    (∫ u,D (bitMask (cutoffBits u r)) ∂(Measure.pi fun _ : Fin n => unitUniform)) =
      ∑ v : Fin n→Bool,(∏ i : Fin n,bernoulliMass r (v i))*D (bitMask v) := by
  classical
  let μP := Measure.pi (fun _ : Fin n => unitUniform)
  let A := fun v : Fin n→Bool => cutoffEvent r v
  let C := fun v : Fin n→Bool => D (bitMask v)
  have hrepr (u : Fin n→ℝ) : D (bitMask (cutoffBits u r))=
      ∑ v : Fin n→Bool,(A v).indicator (fun _ => C v) u := by
    rw [sum_eq_single (cutoffBits u r)]
    · rw [indicator_of_mem (a := u) (show u∈A (cutoffBits u r) from rfl)]
    · intro v _ hv
      rw [Set.indicator_of_not_mem (a := u) (show u∉A v from Ne.symm hv)]
    · simp
  have hi (v : Fin n→Bool) : Integrable ((A v).indicator (fun _ => C v)) μP :=
    (integrable_const (C v)).indicator (cutoffEvent_measurable r v)
  simp_rw [hrepr]
  rw [integral_finset_sum _ (fun v _ => hi v)]
  apply sum_congr rfl
  intro v _
  have hm : MeasurableSet (A v) := cutoffEvent_measurable r v
  rw [integral_indicator hm,setIntegral_const]
  have hμ : μP (A v)=ENNReal.ofReal (∏ i : Fin n,bernoulliMass r (v i)) :=
    cutoff_event_probability hr hr' v
  have hnon : 0≤∏ i : Fin n,bernoulliMass r (v i) := by
    apply prod_nonneg
    intro i _
    cases hv : v i
    · exact sub_nonneg.mpr hr'
    · exact hr
  simp only [Measure.real,hμ,ENNReal.toReal_ofReal hnon,smul_eq_mul,C]

end
end FranklV10MaskedCutoffLaw
#print axioms FranklV10MaskedCutoffLaw.cutoff_expected_cost
