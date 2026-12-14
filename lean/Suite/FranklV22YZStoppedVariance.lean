import Suite.FranklV10MaskedBase
import Suite.FranklV22ShiftAnalyticTableR
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
namespace FranklV22YZStoppedVariance
open scoped BigOperators
open Real Set FranklV10MaskedConstants FranklV10MaskedCurvature
open FranklV22ShiftRatEntropy FranklV22ShiftAnalyticTableR
noncomputable def inverseVar (s : ℝ) := (1-sqrt (1-4*s))/2
noncomputable def varEntropy (s : ℝ) := bitEntropy (inverseVar s)
noncomputable def slopeV (x : ℝ) := entropySlope x/(1-2*x)
private theorem log_twoside (z : ℝ) (hz : 1 ≤ z) : log z ≤ (z-z⁻¹)/2 := by
  let F := fun z : ℝ => (z-z⁻¹)/2-log z
  have D (y : ℝ) (hy : 0 < y) : HasDerivAt F ((y-1)^2/(2*y^2)) y := by
    have h := (((hasDerivAt_id y).sub ((hasDerivAt_id y).inv hy.ne')).div_const 2).sub (Real.hasDerivAt_log hy.ne')
    convert h using 1
    simp only [id_eq]
    field_simp [hy.ne']
    ring
  have hm : MonotoneOn F (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun y hy => (D y (by linarith [show 1 ≤ y from hy])).continuousAt.continuousWithinAt
    · intro y hy
      exact (D y (by have hh : 1 ≤ y := interior_subset hy; linarith)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : 1 ≤ y := interior_subset hy
      rw [(D y (by linarith)).deriv]
      positivity
  have h := hm (show (1:ℝ) ∈ Ici 1 by norm_num) (show z ∈ Ici 1 from hz) hz
  unfold F at h
  norm_num at h
  linarith
private theorem entropySlope_le (x : ℝ) (hx : 0 < x) (hx1 : x < 1/2) :
    2*entropySlope x ≤ (1-2*x)/(x*(1-x)) := by
  have hx' : 0 < 1-x := by linarith
  have hz : 1 ≤ (1-x)/x := (le_div_iff₀ hx).2 (by linarith)
  have h := log_twoside ((1-x)/x) hz
  rw [Real.log_div hx'.ne' hx.ne'] at h
  unfold entropySlope
  have H : (1-x)/x-((1-x)/x)⁻¹=(1-2*x)/(x*(1-x)) := by
    rw [inv_div]
    field_simp [hx.ne',hx'.ne']
    ring
  linarith
theorem slopeV_antitone : AntitoneOn slopeV (Ioo 0 (1/2:ℝ)) := by
  have D (x : ℝ) (hx : x ∈ Ioo 0 (1/2:ℝ)) :
      HasDerivAt slopeV ((-(1/(x*(1-x)))*(1-2*x)+2*entropySlope x)/(1-2*x)^2) x := by
    have h := (entropySlope_deriv hx.1 (by linarith [hx.2])).div
      (((hasDerivAt_id x).const_mul 2).const_sub 1) (show 1-2*x ≠ 0 by linarith [hx.2])
    convert h using 1
    simp only [id_eq]
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
  · exact fun x hx => (D x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (D x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Ioo 0 (1/2:ℝ) := interior_subset hx
    rw [(D x hx').deriv]
    have h := entropySlope_le x hx'.1 hx'.2
    have H : -(1/(x*(1-x)))*(1-2*x) = -((1-2*x)/(x*(1-x))) := by ring
    exact div_nonpos_of_nonpos_of_nonneg (by rw [H]; linarith) (sq_nonneg _)
theorem inverseVar_interior (s : ℝ) (hs : s ∈ Ioo 0 (1/4:ℝ)) :
    inverseVar s ∈ Ioo 0 (1/2:ℝ) := by
  have h : 0 < 1-4*s := by linarith [hs.2]
  have H := Real.sq_sqrt h.le
  have hu := sqrt_pos.2 h
  have hu1 : sqrt (1-4*s)<1 := by
    by_contra! hh
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hh 2,hs.1]
  unfold inverseVar
  exact ⟨by linarith,by linarith⟩
theorem varEntropy_derivative (s : ℝ) (hs : s ∈ Ioo 0 (1/4:ℝ)) :
    HasDerivAt varEntropy (slopeV (inverseVar s)) s := by
  have h : 0 < 1-4*s := by linarith [hs.2]
  have hsqrt := sqrt_pos.2 h
  have d := (Real.hasDerivAt_sqrt h.ne').comp s (((hasDerivAt_id s).const_mul 4).const_sub 1)
  have d' : HasDerivAt inverseVar (1/sqrt (1-4*s)) s := by
    convert ((d.const_sub 1).div_const 2) using 1
    field_simp [hsqrt.ne']
    ring
  have H := inverseVar_interior s hs
  have HE := (bitEntropy_deriv H.1 (by linarith [H.2])).comp s d'
  convert HE using 1
  unfold slopeV inverseVar
  rw [show 1-2*((1-sqrt (1-4*s))/2)=sqrt (1-4*s) by ring]
  ring
theorem inverseVar_mono : Monotone inverseVar := by
  intro x y hxy
  unfold inverseVar
  have hh := Real.sqrt_le_sqrt (show 1-4*y ≤ 1-4*x by linarith)
  linarith
theorem varEntropy_concave : ConcaveOn ℝ (Icc 0 (1/4:ℝ)) varEntropy := by
  have hh : Continuous varEntropy := by
    unfold varEntropy inverseVar bitEntropy
    exact ((FranklV10Coupling.entropyTerm_continuous).add
      (FranklV10Coupling.entropyTerm_continuous.comp (continuous_const.sub continuous_id))).comp (by fun_prop)
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) hh.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (varEntropy_derivative x hx).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Icc] at hx hy
    rw [(varEntropy_derivative x hx).deriv,(varEntropy_derivative y hy).deriv]
    exact slopeV_antitone (inverseVar_interior x hx) (inverseVar_interior y hy) (inverseVar_mono hxy)
theorem varEntropy_monotone : MonotoneOn varEntropy (Icc 0 (1/4:ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · unfold varEntropy inverseVar bitEntropy
    exact ((FranklV10Coupling.entropyTerm_continuous).add
      (FranklV10Coupling.entropyTerm_continuous.comp (continuous_const.sub continuous_id))).comp (by fun_prop)
      |>.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (varEntropy_derivative x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(varEntropy_derivative x hx).deriv]
    have H := inverseVar_interior x hx
    unfold slopeV entropySlope
    exact div_nonneg (sub_nonneg.mpr (Real.strictMonoOn_log.monotoneOn (show inverseVar x ∈ Ioi 0 from H.1)
      (show 1-inverseVar x ∈ Ioi 0 from by change 0 < 1-inverseVar x; linarith [H.2])
      (show inverseVar x ≤ 1-inverseVar x by linarith [H.2])))
      (by linarith [H.2])
theorem entropy_of_actual_variance (p : ℝ) :
    varEntropy (p*(1-p)) = bitEntropy p := by
  have he : 1-4*(p*(1-p))=(1-2*p)^2 := by ring
  unfold varEntropy inverseVar
  rw [he,Real.sqrt_sq_eq_abs]
  by_cases hp : p ≤ 1/2
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1-2*p)]
    congr 1
    ring
  · rw [abs_of_neg (by linarith : 1-2*p<0)]
    rw [show (1 - -(1-2*p))/2 = 1-p by ring]
    unfold bitEntropy
    rw [show 1-(1-p)=p by ring,add_comm]
private theorem cutoff_rat : valid (0.08676:ℚ) ∧ Hhi (0.08676:ℚ)<0.295 := by decide +kernel
theorem cutoff_entropy : bitEntropy (0.08676:ℝ)<0.295 := by
  obtain ⟨hv,hh⟩ := cutoff_rat
  have he := (bounded_h (0.08676:ℚ) hv).2
  have he' : (Hhi (0.08676:ℚ):ℝ)<((0.295:ℚ):ℝ) := Rat.cast_lt.mpr hh
  push_cast at he he'
  have he₀ : bitEntropy (0.08676:ℝ) = FranklV22ShiftEntropyConcave.h 0.08676 := by
    unfold bitEntropy FranklV10Coupling.entropyTerm FranklV22ShiftEntropyConcave.h
    ring
  exact he₀.trans_lt (he.trans_lt he')
theorem actual_variance_floor {J : Type*} [Fintype J] (w p : J→ℝ)
    (hw : ∀ i,0≤w i) (hn : ∑ i,w i=1) (hp : ∀ i,p i∈Icc 0 1)
    (he : (0.295:ℝ) ≤ ∑ i,w i*bitEntropy (p i)) :
    (0.08676:ℝ)*(1-0.08676) ≤ ∑ i,w i*(p i*(1-p i)) := by
  let v := fun i => p i*(1-p i)
  have hv : ∀ i, v i ∈ Icc (0:ℝ) (1/4) := by
    intro i
    exact ⟨mul_nonneg (hp i).1 (sub_nonneg.mpr (hp i).2),by unfold v; nlinarith [sq_nonneg (p i-1/2)]⟩
  have hmean : ∑ i,w i*v i ∈ Icc (0:ℝ) (1/4) := by
    constructor
    · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hv i).1)
    · have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (hv i).2 (hw i))
      rwa [← Finset.sum_mul,hn,one_mul] at hh
  have hj := varEntropy_concave.le_map_sum (t:=Finset.univ) (fun i _ => hw i) hn (fun i _ => hv i)
  simp only [v,smul_eq_mul,entropy_of_actual_variance] at hj
  by_contra h
  have h₀ := varEntropy_monotone hmean (by constructor <;> norm_num) (le_of_lt (lt_of_not_ge h))
  rw [entropy_of_actual_variance] at h₀
  exact not_lt_of_ge (he.trans (hj.trans h₀)) cutoff_entropy
theorem retained_mean_upper {J : Type*} [Fintype J] (w p : J→ℝ) (m : ℝ)
    (hw : ∀ i,0≤w i) (hn : ∑ i,w i=1) (hp : ∀ i,p i∈Icc 0 1)
    (hmean : ∑ i,w i*p i=m) (hm : m ∈ Icc (0:ℝ) 1)
    (he : (0.295:ℝ) ≤ ∑ i,w i*bitEntropy (p i)) :
    m < 0.91324 := by
  have hj := FranklV10MaskedBase.bit_entropy_concave.le_map_sum (t:=Finset.univ) (fun i _ => hw i) hn (fun i _ => hp i)
  simp only [smul_eq_mul,hmean] at hj
  by_contra! hm'
  have H : m*(1-m) ≤ (0.08676:ℝ)*(1-0.08676) := by nlinarith [mul_nonneg (show 0≤m-0.91324 by linarith) (show 0≤m+0.91324-1 by linarith)]
  have hv : m*(1-m)∈Icc (0:ℝ) (1/4) :=
    ⟨mul_nonneg hm.1 (sub_nonneg.mpr hm.2),by nlinarith [sq_nonneg (m-1/2)]⟩
  have U := varEntropy_monotone hv (by constructor <;> norm_num) H
  rw [entropy_of_actual_variance,entropy_of_actual_variance] at U
  exact not_lt_of_ge (he.trans (hj.trans U)) cutoff_entropy

theorem stopped_mask_variance_deficit {J K : Type*} [Fintype J] [Fintype K]
    (a : K→ℝ) (w p : K→J→ℝ) (m : ℝ)
    (ha : ∀ k,0≤a k) (hA : ∑ k,a k=1)
    (hw : ∀ k i,0≤w k i) (hW : ∀ k,∑ i,w k i=1)
    (hp : ∀ k i,p k i ∈ Icc 0 1)
    (hmean : ∀ k,∑ i,w k i*p k i=m)
    (hE : ∀ k,0.295 ≤ ∑ i,w k i*bitEntropy (p k i)) :
    (0.08676:ℝ)*(1-0.08676) ≤
      m*(1-m) - ∑ k,a k*((∑ i,w k i*(p k i)^2)-m^2) := by
  have eq (k : K) :
      (∑ i,w k i*(p k i*(1-p k i))) = m-(∑ i,w k i*(p k i)^2) := by
    simp_rw [show ∀ i,w k i*(p k i*(1-p k i))=w k i*p k i-w k i*(p k i)^2 by intro; ring,
      Finset.sum_sub_distrib,hmean]
  have lo (k : K) := actual_variance_floor (w k) (p k) (hw k) (hW k) (hp k) (hE k)
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => mul_le_mul_of_nonneg_left (lo k) (ha k))
  simp_rw [eq,←Finset.sum_mul,hA,one_mul] at H
  have I : (∑ k,a k*(m-∑ i,w k i*(p k i)^2)) =
      m*(1-m)-∑ k,a k*((∑ i,w k i*(p k i)^2)-m^2) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hA,one_mul]
    ring
  rwa [I] at H
end FranklV22YZStoppedVariance
#print axioms FranklV22YZStoppedVariance.varEntropy_concave
#print axioms FranklV22YZStoppedVariance.actual_variance_floor
#print axioms FranklV22YZStoppedVariance.retained_mean_upper
#print axioms FranklV22YZStoppedVariance.stopped_mask_variance_deficit
