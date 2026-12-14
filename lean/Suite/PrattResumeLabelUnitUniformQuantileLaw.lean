import Suite.PrattResumeLabelDiscreteQuantile

namespace Pratt
open MeasureTheory Set Filter
open scoped BigOperators Classical Topology ENNReal
noncomputable section

def prattUnitUniform : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

instance : IsProbabilityMeasure prattUnitUniform where
  measure_univ := by simp [prattUnitUniform,Real.volume_Ioo]

theorem pratt_unit_uniform_CDF (p : ℕ→ℝ) (hp : ∀ q,0≤p q) (hSum : HasSum p 1) (n : ℕ) :
    prattUnitUniform {u : ℝ | prattUniformQuantile p u≤n}=
      ENNReal.ofReal (prattDiscreteCDF p n) := by
  rw [prattUnitUniform,Measure.restrict_apply]
  · rw [show {u : ℝ | prattUniformQuantile p u≤n}∩Ioo (0:ℝ) 1=
      {u : ℝ | u∈Ioo (0:ℝ) 1 ∧ prattDiscreteQuantile p u≤n} by
      ext u
      simp only [mem_inter_iff,mem_setOf_eq]
      by_cases h : u∈Ioo (0:ℝ) 1
      · simp [h,prattUniformQuantile,h.2]
      · simp [h]]
    exact pratt_discrete_quantile_uniform_CDF p hp hSum n
  · exact measurableSet_le (pratt_uniform_quantile_measurable p hp hSum) measurable_const

theorem pratt_unit_uniform_atom (p : ℕ→ℝ) (hp : ∀ q,0≤p q) (hSum : HasSum p 1) (n : ℕ) :
    prattUnitUniform {u : ℝ | prattUniformQuantile p u=n}=ENNReal.ofReal (p n) := by
  cases n with
  | zero =>
    rw [show {u : ℝ | prattUniformQuantile p u=0}={u : ℝ | prattUniformQuantile p u≤0} by
      ext u; simp]
    rw [pratt_unit_uniform_CDF p hp hSum,prattDiscreteCDF]
    simp
  | succ n =>
    let A := {u : ℝ | prattUniformQuantile p u≤n+1}
    let B := {u : ℝ | prattUniformQuantile p u≤n}
    have hSub : B⊆A := fun u hu=>Nat.le_succ_of_le hu
    have hMB : MeasurableSet B := measurableSet_le
      (pratt_uniform_quantile_measurable p hp hSum) measurable_const
    have hB : prattUnitUniform B≠⊤ := by
      change prattUnitUniform {u : ℝ | prattUniformQuantile p u≤n}≠⊤
      rw [pratt_unit_uniform_CDF p hp hSum]
      exact ENNReal.ofReal_ne_top
    rw [show {u : ℝ | prattUniformQuantile p u=n+1}=A\B by
      ext u
      simp only [A,B,mem_diff,mem_setOf_eq]
      omega,
      measure_diff hSub hMB.nullMeasurableSet hB]
    change prattUnitUniform {u : ℝ | prattUniformQuantile p u≤n+1}-
      prattUnitUniform {u : ℝ | prattUniformQuantile p u≤n}=_
    rw [pratt_unit_uniform_CDF p hp hSum,pratt_unit_uniform_CDF p hp hSum]
    have HC : 0≤prattDiscreteCDF p n := Finset.sum_nonneg (fun k _=>hp k)
    rw [←ENNReal.ofReal_sub _ HC]
    unfold prattDiscreteCDF
    rw [Finset.sum_range_succ,add_sub_cancel_left]

theorem pratt_unit_uniform_exponential_tail (t : ℝ) (ht : 0≤t) :
    prattUnitUniform {u : ℝ | t< -Real.log (1-u)}=ENNReal.ofReal (Real.exp (-t)) := by
  rw [prattUnitUniform,Measure.restrict_apply]
  · rw [inter_comm]
    change volume {u : ℝ | u∈Ioo (0:ℝ) 1 ∧ t< -Real.log (1-u)}=_
    rw [pratt_exponential_quantile_uniform_upper t ht,Real.volume_Ioo]
    congr 1
    ring
  · exact measurableSet_lt measurable_const (Real.measurable_log.comp
      (measurable_const.sub measurable_id)).neg

#print axioms pratt_unit_uniform_atom
#print axioms pratt_unit_uniform_exponential_tail
end
end Pratt
