import Suite.FranklV22YZHighTransfer
import Mathlib.Analysis.Convex.Jensen

namespace FranklV22YZFeatureTransfer
open Real Set Finset

noncomputable def chi (x : ℝ) := binEntropy (0.91*x)/0.91-binEntropy x+x*log 0.91
noncomputable def dchi (x : ℝ) := log (1-0.91*x)-log (1-x)

theorem chi_derivative {x : ℝ} (hx : 0<x) (hx1 : x<1) :
    HasDerivAt chi (dchi x) x := by
  have hf : HasDerivAt (fun x : ℝ => 0.91*x) 0.91 x := by
    simpa using (hasDerivAt_id x).const_mul (0.91:ℝ)
  have h1 := (hasDerivAt_binEntropy (mul_pos (by norm_num) hx).ne'
    (ne_of_lt (by nlinarith [mul_pos (show (0:ℝ)<0.91 by norm_num) (sub_pos.mpr hx1)] :
      0.91*x<1))).comp (h:= fun x : ℝ => 0.91*x) x hf
  have h2 := hasDerivAt_binEntropy hx.ne' (ne_of_lt hx1)
  have h3 := ((h1.div_const (0.91:ℝ)).sub h2).add ((hasDerivAt_id x).mul_const (log 0.91))
  convert h3 using 1
  unfold dchi
  rw [log_mul (by norm_num) hx.ne']
  ring

theorem dchi_derivative {x : ℝ} (hx : 0<x) (hx1 : x<1) :
    HasDerivAt dchi (0.09/((1-0.91*x)*(1-x))) x := by
  have h1 : 0<1-0.91*x := by nlinarith [mul_nonneg hx.le (show (0:ℝ)≤0.09 by norm_num)]
  have h2 : 0<1-x := sub_pos.mpr hx1
  have hh1 : HasDerivAt (fun x : ℝ => 1-0.91*x) (-0.91) x := by
    simpa using (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).const_mul (0.91:ℝ))
  have hh2 : HasDerivAt (fun x : ℝ => 1-x) (-1) x := by
    simpa using (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
  have hd1 := (hasDerivAt_log h1.ne').comp (h:=fun x : ℝ => 1-0.91*x) x hh1
  have hd2 := (hasDerivAt_log h2.ne').comp (h:=fun x : ℝ => 1-x) x hh2
  convert hd1.sub hd2 using 1
  field_simp [h1.ne',h2.ne']
  ring

theorem chi_convex : ConvexOn ℝ (Icc 0 1) chi := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f':=dchi)
    (f'':=fun x => 0.09/((1-0.91*x)*(1-x))) (convex_Icc 0 1)
    (by
      have hc : Continuous chi := by unfold chi; fun_prop
      exact hc.continuousOn)
  · intro x hx
    rw [interior_Icc] at hx
    exact (chi_derivative hx.1 hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (dchi_derivative hx.1 hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    apply div_nonneg (by norm_num)
    exact mul_nonneg (by nlinarith [hx.2, mul_nonneg hx.1.le (show (0:ℝ)≤0.09 by norm_num)])
      (sub_nonneg.mpr hx.2.le)

/-- At an actual finite coarsening represented by rowwise conditional
probability vectors, the feature moment decreases while the entropy
increases. This is the weighted-law version of the Jensen step needed
to transport the retention test of (3.1). -/
theorem feature_entropy_coarsening {I J : Type*} [Fintype I] [Fintype J]
    (x : J→ℝ) (v : I→J→ℝ) (w : I→ℝ) (y : I→ℝ)
    (hx : ∀ j,x j∈Set.Icc 0 1) (hv : ∀ i j,0≤v i j) (hw : ∀ i,0≤w i)
    (hvT : ∀ i,∑ j,v i j=1) (hmean : ∀ i,∑ j,v i j*x j=y i) :
    (∑ i,w i*chi (y i))≤(∑ i,w i*(∑ j,v i j*chi (x j))) ∧
    (∑ i,w i*(∑ j,v i j*binEntropy (x j)))≤(∑ i,w i*binEntropy (y i)) := by
  constructor
  · apply sum_le_sum
    intro i _
    have h := chi_convex.map_sum_le (t:=univ) (w:=v i) (p:=x)
      (fun j _ => hv i j) (hvT i) (fun j _ => hx j)
    change chi (∑ j,v i j*x j)≤∑ j,v i j*chi (x j) at h
    rw [hmean i] at h
    exact mul_le_mul_of_nonneg_left h (hw i)
  · apply sum_le_sum
    intro i _
    have h := strictConcave_binEntropy.concaveOn.le_map_sum (t:=univ) (w:=v i) (p:=x)
      (fun j _ => hv i j) (hvT i) (fun j _ => hx j)
    change (∑ j,v i j*binEntropy (x j))≤binEntropy (∑ j,v i j*x j) at h
    rw [hmean i] at h
    exact mul_le_mul_of_nonneg_left h (hw i)

end FranklV22YZFeatureTransfer
#print axioms FranklV22YZFeatureTransfer.feature_entropy_coarsening
