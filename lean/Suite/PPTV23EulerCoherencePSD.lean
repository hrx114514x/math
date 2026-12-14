import Suite.PPTV15DiagEnergy
import Suite.PPTV23HSBlock
import Suite.PPTV22TraceProjective

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ
local notation "form" => LeanSuite.GlueV10.form

def eulerCoherence (q : I→ℝ) (h D : ℝ) : M :=
  fun i j => (((1-h*D-h/2*(q i+q j)+(if i=j then h*D else 0):ℝ):ℂ))

theorem weighted_vector_Cauchy (q : I→ℝ) (v : I→ℂ) :
    ‖∑ i,(q i:ℂ)*v i‖^2≤(∑ i,(q i)^2)*(quadSize v) := by
  have z := norm_sum_le Finset.univ (fun i => (q i:ℂ)*v i)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at z
  have b := pow_le_pow_left₀ (norm_nonneg _) z 2
  have z2 := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) Finset.univ
    (fun i => |q i|) (fun i => ‖v i‖)
  simp only [sq_abs,Complex.sq_norm] at z2
  exact b.trans z2

theorem eulerCoherence_form (q : I→ℝ) (h D : ℝ) (v : I→ℂ) :
    (form (eulerCoherence q h D) v v).re =
      (1-h*D)*‖∑ i,v i‖^2-
        h*((star (∑ i,v i))*(∑ i,(q i:ℂ)*v i)).re+
        h*D*quadSize v := by
  let s := ∑ i,v i
  let w := ∑ i,(q i:ℂ)*v i
  let one : I→ℂ := fun _ => 1
  let rate : I→ℂ := fun i => (q i:ℂ)
  have euler : eulerCoherence q h D =
      ((1-h*D:ℝ):ℂ)•pairOuter one one-
        ((h/2:ℝ):ℂ)•(pairOuter rate one+pairOuter one rate)+((h*D:ℝ):ℂ)•(1:M) := by
    ext i j
    by_cases he : i=j <;>
      simp [eulerCoherence,pairOuter,one,rate,smul_eq_mul,Matrix.one_apply,he,
        Complex.star_def,Complex.ofReal_div] <;> ring
  have addM (X Y : M) : form (X+Y) v v=form X v v+form Y v v := by
    simp only [LeanSuite.GlueV10.form,Matrix.add_mulVec,dotProduct_add]
  have a : star v ⬝ᵥ one=star s := by simp [dotProduct,one,s,star_sum]
  have b : star v ⬝ᵥ rate=star w := by
    simp only [dotProduct,rate,w,star_sum,star_mul',Pi.star_apply,Complex.star_def,Complex.conj_ofReal]
    simp only [mul_comm (starRingEnd ℂ (v _))]
  have f : form (eulerCoherence q h D) v v =
      ((1-h*D:ℝ):ℂ)*(star s*s)-
        ((h/2:ℝ):ℂ)*(star w*s+star s*w)+((h*D:ℝ):ℂ)*quadSize v := by
    rw [euler,addM,LeanSuite.GlueV10.form_subM]
    simp only [LeanSuite.GlueV10.form_smulM,addM,pairOuter_form,a,b,star_star,form_one_real]
  rw [f]
  have cc : (star w*s).re=(star s*w).re := by
    have e : star (star w*s)=star s*w := by simp [star_mul',mul_comm]
    rw [← e]
    simp [Complex.star_def]
  have cr (x : ℝ) (z : ℂ) : (((x:ℝ):ℂ)*z).re=x*z.re := by simp [Complex.mul_re]
  simp only [Complex.sub_re,Complex.add_re,cr,cc,Complex.ofReal_re]
  have ss : (star s*s).re=‖s‖^2 := by rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  rw [ss]
  dsimp [s,w]
  ring

theorem eulerCoherence_psd (q : I→ℝ) (h D : ℝ) (h0 : 0≤h)
    (D0 : (∑ i,(q i)^2)/2≤D) (hD : h*(D+1/2)≤1) :
    (eulerCoherence q h D).PosSemidef := by
  have herm : (eulerCoherence q h D).IsHermitian := by
    ext i j
    simp [eulerCoherence,Matrix.conjTranspose_apply,Complex.star_def,add_comm,eq_comm]
  refine ⟨herm,fun v => ?_⟩
  change 0≤form (eulerCoherence q h D) v v
  let s := ∑ i,v i
  let w := ∑ i,(q i:ℂ)*v i
  have Re : (star s*w).re≤‖s‖*‖w‖ := by
    have z := (le_abs_self (star s*w).re).trans (Complex.abs_re_le_norm _)
    simpa [norm_mul,norm_star] using z
  have C := weighted_vector_Cauchy q v
  have z := sq_nonneg (‖s‖-‖w‖)
  have b : (star s*w).re≤(‖s‖^2+(∑ i,(q i)^2)*quadSize v)/2 := by linarith [Re,C]
  apply Complex.nonneg_iff.mpr
  refine ⟨?_,?_⟩
  · rw [eulerCoherence_form]
    change 0≤(1-h*D)*‖s‖^2 - h*(star s*w).re+h*D*quadSize v
    have H := mul_le_mul_of_nonneg_left b h0
    have p := mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg ‖s‖)
    have q := mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr D0)) (quadSize_nonneg v)
    nlinarith [p,q,H]
  · exact ((Complex.conj_eq_iff_im.mp (LeanSuite.GlueV10.form_conj herm v v))).symm

#print axioms eulerCoherence_psd
end
end LeanSuite.PPTSlot
