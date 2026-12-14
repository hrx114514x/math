import Suite.FranklV22ShiftVertexPerturb
import Suite.FranklV22ShiftExtremeMin

namespace FranklV22ShiftVertexSupport
open Finset Set FranklV22ShiftVertexPerturb
variable {J C : Type*} [Fintype J] [Fintype C]

def slice (coeff : C→J→ℝ) (rhs : C→ℝ) : Set (J→ℝ) :=
  {p | (∀ i,0≤p i) ∧ ∀ c, ∑ i,p i*coeff c i=rhs c}

theorem affine_extreme_support {coeff : C→J→ℝ} {rhs : C→ℝ} {p : J→ℝ}
    (hp : p∈(slice coeff rhs).extremePoints ℝ) :
    (univ.filter (fun i => 0<p i)).card≤Fintype.card C := by
  by_contra hc
  obtain ⟨d,hd,hn,hs⟩ := nonzero_null_on_support coeff p (lt_of_not_ge hc)
  have hp' := mem_extremePoints_iff_left.mp hp
  obtain ⟨t,ht,htp⟩ := small_perturbation p d hp'.1.1 hn hd
  let u : J→ℝ := fun i => p i+t*d i
  let v : J→ℝ := fun i => p i-t*d i
  have hu : u∈slice coeff rhs := by
    refine ⟨fun i => ?_,fun c => ?_⟩
    · have h := mul_le_mul_of_nonneg_left (neg_abs_le (d i)) ht.le
      change 0≤p i+t*d i
      linarith [htp i]
    · simp only [u,add_mul,sum_add_distrib,mul_assoc,←mul_sum,hs,mul_zero,add_zero]
      exact hp'.1.2 c
  have hv : v∈slice coeff rhs := by
    refine ⟨fun i => ?_,fun c => ?_⟩
    · exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (le_abs_self (d i)) ht.le).trans (htp i))
    · simp only [v,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum,hs,mul_zero,sub_zero]
      exact hp'.1.2 c
  have hseg : p∈openSegment ℝ u v := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext i
    change (1/2:ℝ)*(p i+t*d i)+(1/2:ℝ)*(p i-t*d i)=p i
    ring
  have he := hp'.2 u hu v hv hseg
  apply hd
  ext i
  have hf := congr_fun he i
  change p i+t*d i=p i at hf
  change d i=0
  exact (mul_eq_zero.mp (show t*d i=0 by linarith only [hf])).resolve_left ht.ne'

end FranklV22ShiftVertexSupport
#print axioms FranklV22ShiftVertexSupport.affine_extreme_support
