import Suite.PrattResumeIteratesRealDyadGeometry

namespace Pratt
open Set Filter
open scoped Topology Classical
noncomputable section

/-- Transport uniform normalized observable bounds under actual
integer and real clock changes. -/
theorem pratt_normalized_observable_clock_change {y a b T V ε : ℝ}
    (hT : 0<T) (hV : T≤V) (ha0 : 0≤a) (ha1 : a≤1)
    (hD : (V-T)/T≤ε/3) (hA : |a-b|≤ε/3)
    (hy : |y/T-a|≤ε/3) : |y/V-b|≤ε := by
  have V0 := hT.trans_le hV
  let q := T/V
  have q0 : 0≤q := div_nonneg hT.le V0.le
  have q1 : q≤1 := (div_le_one V0).mpr hV
  have Eq : y/V-b=(y/T-a)*q+(a-b)+a*(q-1) := by
    dsimp [q]
    field_simp [hT.ne',V0.ne'] <;> ring
  have hQ : |q-1|≤(V-T)/T := by
    rw [abs_of_nonpos (sub_nonpos.mpr q1)]
    have H := (pratt_ratio_time_drift hT hV hT.le hV).2
    rw [div_self hT.ne'] at H
    change -(T/V-1)≤(V-T)/T
    linarith only [H]
  have H1 : |(y/T-a)*q|≤ε/3 := by
    rw [abs_mul,abs_of_nonneg q0]
    have E := mul_le_mul hy q1 q0 ((abs_nonneg _).trans hy)
    simpa only [mul_one] using E
  have H2 : |a*(q-1)|≤ε/3 := by
    rw [abs_mul,abs_of_nonneg ha0]
    have J := mul_le_mul ha1 (hQ.trans hD) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    simpa only [one_mul] using J
  rw [Eq]
  refine (abs_add_le _ _).trans ?_
  have H := abs_add_le ((y/T-a)*q) (a-b)
  linarith only [H1,H2,H,hA]

theorem pratt_exact_triple_clock_change {T V a b ε : ℝ} (m : ℕ)
    (hT : 0<T) (hV : T≤V) (ha0 : 0≤a) (ha1 : a≤1)
    (hD : (V-T)/T≤ε/3) (hA : |a-b|≤ε/3)
    (hg : ¬PrattExactNormalizedTripleFailure (ε/3) T a m) :
    ¬PrattExactNormalizedTripleFailure ε V b m := by
  have eL : |Real.log (prattLcmReach m:ℝ)/T-a|≤ε/3 := le_of_not_gt (fun F=>hg (Or.inl F))
  have eW : |Real.log (1+(m.primeFactors.card:ℝ))/T-a|≤ε/3 := le_of_not_gt (fun F=>hg (Or.inr (Or.inl F)))
  have eR : |(m:ℝ)/(Real.exp Real.eulerMascheroniConstant*T*(m.totient:ℝ))-a|≤ε/3 :=
    le_of_not_gt (fun F=>hg (Or.inr (Or.inr F)))
  have F (t : ℝ) : (m:ℝ)/(Real.exp Real.eulerMascheroniConstant*t*(m.totient:ℝ)) =
      ((m:ℝ)/(Real.exp Real.eulerMascheroniConstant*(m.totient:ℝ)))/t := by
    rw [div_div]
    congr 1
    ring
  rw [F T] at eR
  have eL' := pratt_normalized_observable_clock_change hT hV ha0 ha1 hD hA eL
  have eW' := pratt_normalized_observable_clock_change hT hV ha0 ha1 hD hA eW
  have eR' := pratt_normalized_observable_clock_change hT hV ha0 ha1 hD hA eR
  rw [←F V] at eR'
  rintro (h|h|h)
  · exact not_lt_of_ge eL' h
  · exact not_lt_of_ge eW' h
  · exact not_lt_of_ge eR' h

#print axioms pratt_exact_triple_clock_change
end
end Pratt
