import Suite.PrattResumeLabelRootIntegralWeighted

namespace Pratt
open MeasureTheory Set
open scoped BigOperators Classical Interval
noncomputable section

theorem pratt_label_transport_kernel_integral (Z V : ℝ) (hZ : 0<Z) (hZV : Z≤V) :
    (∫ t in Z..V,Real.exp (-t)*(1/t+1/t^2))=
          Real.exp (-Z)/Z-Real.exp (-V)/V := by
  have hh (t : ℝ) (ht : t∈uIcc Z V) : 0<t := hZ.trans_le ((uIcc_of_le hZV ▸ ht).1)
  have hC : ContinuousOn (fun t : ℝ=>1/t+1/t^2) (uIcc Z V) :=
    (continuousOn_const.div continuousOn_id (fun t ht=>(hh t ht).ne')).add
      (continuousOn_const.div (continuousOn_id.pow _) (fun t ht=>pow_ne_zero _ (hh t ht).ne'))
  have HD (t : ℝ) (ht : t∈uIcc Z V) :
      HasDerivAt (fun r : ℝ => -(Real.exp (-r)/r)) (Real.exp (-t)*(1/t+1/t^2)) t := by
    convert (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).div
      (hasDerivAt_id t) (hh t ht).ne').neg using 1
    simp only [Function.comp_apply,id_eq]
    field_simp [(hh t ht).ne']
    <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt HD
    ((Real.continuous_exp.comp continuous_neg).continuousOn.mul hC).intervalIntegrable]
  ring

theorem pratt_label_transport_root_partial (Z V : ℝ) (hZ : 0<Z) (hZV : Z≤V)
    (g : ℕ→ℝ) (hg : ∀ q : ℕ,(q:ℝ)≤Real.exp Z→g q=0) :
     (∑ q∈prattLabelRootWindow Z V,g q*prattLabelRootModel q)=
        prattLabelRenewalProfile g V/V+
          (∫ t in Z..V,prattLabelRenewalProfile g t*(1/t+1/t^2)) := by
  let F := prattLabelRootWindow Z V
  let P := prattLabelExpPrimeCut V
  let k (t : ℝ) := 1/t+1/t^2
  have hh (t : ℝ) (ht : t∈uIcc Z V) : 0<t := hZ.trans_le ((uIcc_of_le hZV ▸ ht).1)
  have hC : ContinuousOn k (uIcc Z V) :=
    (continuousOn_const.div continuousOn_id (fun t ht=>(hh t ht).ne')).add
      (continuousOn_const.div (continuousOn_id.pow _) (fun t ht=>pow_ne_zero _ (hh t ht).ne'))
  have hF : F⊆P := Finset.filter_subset _ _
  have hPoint (q : ℕ) (hq : q∈P) : q.Prime ∧ Real.log (q:ℝ)≤V := by
    obtain ⟨hqI,hqp⟩:=Finset.mem_filter.mp hq
    refine ⟨hqp,?_⟩
    have H := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hqI).2
    simpa only [Real.log_exp] using Real.log_le_log (by exact_mod_cast hqp.pos) H
  have hE : (∑ q∈P,g q)=∑ q∈F,g q := by
    symm
    apply Finset.sum_subset hF
    intro q hq hqF
    have hq₀ : (0:ℝ)<q := by exact_mod_cast (hPoint q hq).1.pos
    have hqZ : Real.log (q:ℝ)≤Z := le_of_not_gt (fun h=>hqF (Finset.mem_filter.mpr ⟨hq,h⟩))
    exact hg q ((Real.exp_log hq₀).symm.le.trans (Real.exp_le_exp.mpr hqZ))
  have hEndpoint : prattLabelRenewalProfile g V/V = ∑ q∈F,g q*(Real.exp (-V)/V) := by
    change Real.exp (-V)*(∑ q∈P,g q)/V=_
    rw [hE,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro q hq
    ring
  change (∑ q∈F,g q*prattLabelRootModel q)=prattLabelRenewalProfile g V/V+
    ∫ t in Z..V,prattLabelRenewalProfile g t*k t
  rw [hEndpoint,pratt_label_root_integral_weighted Z V hZ hZV g k hC hg,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨hqP,hqL⟩:=Finset.mem_filter.mp hq
  obtain ⟨hq',hqV⟩:=hPoint q hqP
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hq'.pos
  change _=g q*(Real.exp (-V)/V)+g q*(∫ t in Real.log (q:ℝ)..V,Real.exp (-t)*(1/t+1/t^2))
  rw [pratt_label_transport_kernel_integral _ _ (hZ.trans hqL) hqV,←mul_add]
  congr 1
  rw [show Real.exp (-V)/V+(Real.exp (-Real.log (q:ℝ))/Real.log (q:ℝ)-Real.exp (-V)/V)=
    Real.exp (-Real.log (q:ℝ))/Real.log (q:ℝ) by ring]
  rw [prattLabelRootModel,if_pos hq',Real.exp_neg,Real.exp_log hq₀,←one_div,div_div]

#print axioms pratt_label_transport_root_partial
end
end Pratt
