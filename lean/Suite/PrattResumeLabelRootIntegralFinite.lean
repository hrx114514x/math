import Suite.PrattResumeLabelRootIntegralCompare
import Suite.PrattResumeLabelRenewalMass

namespace Pratt
open MeasureTheory Set
open scoped BigOperators Classical Interval
noncomputable section
set_option maxHeartbeats 3000000

def prattLabelRootWindow (Z V : ℝ) : Finset ℕ :=
  (prattLabelExpPrimeCut V).filter (fun q : ℕ=>Z<Real.log (q:ℝ))

theorem pratt_label_root_integral_finite (Z V : ℝ) (hZ : 0<Z) (hZV : Z≤V)
    (g : ℕ→ℝ) (hg : ∀ q : ℕ,(q:ℝ)≤Real.exp Z→g q=0) :
    (∫ t in Z..V,prattLabelRenewalProfile g t/t)=
      ∑ q∈prattLabelRootWindow Z V,g q*(∫ t in Real.log (q:ℝ)..V,Real.exp (-t)/t) := by
  let P := prattLabelExpPrimeCut V
  let F := prattLabelRootWindow Z V
  let A (q : ℕ) (t : ℝ) := (Ici (Real.log (q:ℝ))).indicator (fun r=>g q*(Real.exp (-r)/r)) t
  have hLog (q : ℕ) (hq : q∈P) : q.Prime ∧ Real.log (q:ℝ)≤V := by
    obtain ⟨hqI,hqp⟩:=Finset.mem_filter.mp hq
    have H := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hqI).2
    exact ⟨hqp,by simpa only [Real.log_exp] using
      (Real.log_le_log (by exact_mod_cast hqp.pos) H)⟩
  have hSet (t : ℝ) (ht : t≤V) : prattLabelExpPrimeCut t=P.filter (fun q : ℕ=>Real.log (q:ℝ)≤t) := by
    ext q
    simp only [P,prattLabelExpPrimeCut,Finset.mem_filter,Finset.mem_Icc,
      Nat.le_floor_iff (Real.exp_pos _).le]
    constructor
    · rintro ⟨⟨hq,H⟩,hp⟩
      have HR := Real.log_le_log (by exact_mod_cast hp.pos) H
      rw [Real.log_exp] at HR
      exact ⟨⟨⟨hq,H.trans (Real.exp_le_exp.mpr ht)⟩,hp⟩,HR⟩
    · rintro ⟨⟨⟨h1,h2⟩,hp⟩,H⟩
      exact ⟨⟨h1,(Real.exp_log (show (0:ℝ)<q by exact_mod_cast hp.pos)).symm.le.trans
        (Real.exp_le_exp.mpr H)⟩,hp⟩
  have HE (t : ℝ) (ht : t≤V) : prattLabelRenewalProfile g t/t=∑ q∈F,A q t := by
    unfold prattLabelRenewalProfile prattLabelExpPrimeSum
    change Real.exp (-t)*(∑ q∈prattLabelExpPrimeCut t,g q)/t=_
    rw [hSet t ht,Finset.mul_sum,Finset.sum_div,Finset.sum_filter]
    have Hsum : (∑ q∈P,if Real.log (q:ℝ)≤t then Real.exp (-t)*g q/t else 0)=∑ q∈F,A q t := by
      have H₁ : (∑ q∈P,if Real.log (q:ℝ)≤t then Real.exp (-t)*g q/t else 0)=∑ q∈P,A q t := by
        apply Finset.sum_congr rfl
        intro q hq
        by_cases h : Real.log (q:ℝ)≤t
        · rw [if_pos h,show A q t=g q*(Real.exp (-t)/t) from indicator_of_mem h _]
          ring
        · rw [if_neg h,show A q t=0 from indicator_of_not_mem h _]
      rw [H₁]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hq hF
      have hL : Real.log (q:ℝ)≤Z := le_of_not_gt (fun H=>hF (Finset.mem_filter.mpr ⟨hq,H⟩))
      have hq₀ : (0:ℝ)<q := by exact_mod_cast (hLog q hq).1.pos
      have HG := hg q ((Real.exp_log hq₀).symm.le.trans (Real.exp_le_exp.mpr hL))
      unfold A
      simp [HG]
    exact Hsum
  rw [intervalIntegral.integral_congr (fun t ht=>HE t ((uIcc_of_le hZV ▸ ht).2)),
    intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨hqP,hqL⟩:=Finset.mem_filter.mp hq
    have hqV := (hLog q hqP).2
    unfold A
    rw [intervalIntegral.integral_of_le hZV,←integral_Icc_eq_integral_Ioc,
      integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
    have EE : Ici (Real.log (q:ℝ))∩Icc Z V=Icc (Real.log (q:ℝ)) V := by
      ext t
      simp only [mem_inter_iff,mem_Ici,mem_Icc]
      exact ⟨fun H=>⟨H.1,H.2.2⟩,fun H=>⟨H.1,hqL.le.trans H.1,H.2⟩⟩
    rw [EE,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hqV,
      intervalIntegral.integral_const_mul]
  · intro q hq
    have HC : ContinuousOn (fun t : ℝ=>g q*(Real.exp (-t)/t)) (uIcc Z V) :=
      continuousOn_const.mul ((Real.continuous_exp.comp continuous_neg).continuousOn.div
        continuousOn_id (fun t ht=>(hZ.trans_le ((uIcc_of_le hZV ▸ ht).1)).ne'))
    exact intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp HC.intervalIntegrable).indicator measurableSet_Ici)

#print axioms pratt_label_root_integral_finite
end
end Pratt
