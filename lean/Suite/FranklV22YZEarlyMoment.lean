import Suite.FranklV22ThreeCopyBinaryPinsker
import Suite.FranklV10MaskedKLSum
open scoped BigOperators
namespace FranklV22YZEarlyMoment
open Set Real FranklV10MaskedKLDefect FranklV10MaskedKLSum FranklV10MaskedConstants
theorem fitted_conditional_variance {J : Type*} [Fintype J] (w p : J→ℝ) (m : ℝ)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hm : ∑ i,w i*p i=m)
    (hM : m ∈ Ioo (0:ℝ) 1) (hp : ∀ i,p i∈Icc 0 1) :
    m*(1-m) - (bitEntropy m-(∑ i,w i*bitEntropy (p i)))/2 ≤
      ∑ i,w i*(p i*(1-p i)) := by
  have pp := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left
    (FranklV22ThreeCopyBinaryPinsker.binary_pinsker hM.1 hM.2 (hp i).1 (hp i).2) (hw i))
  rw [mean_kl_entropy_gap _ _ _ hW hm] at pp
  have eq (i : J) : w i*(2*(p i-m)^2) =
      2*(w i*p i)-2*(w i*(p i*(1-p i)))-4*m*(w i*p i)+2*m^2*w i := by ring
  simp_rw [eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum, hW, hm] at pp
  nlinarith only [pp]
noncomputable def Φ (x : ℝ) := (1/2)*max 0 (0.09-x)
theorem fitted_hinge_exact (q m : ℝ) (hq : 0.09 ≤ q) :
    (1-m/q)*Φ 0+(m/q)*Φ q = (1-m/q)*0.045 := by
  unfold Φ
  rw [max_eq_left (show 0.09-q≤0 by linarith)]
  norm_num
theorem fit2_actual_moments (q m : ℝ) (hq : q ≠ 0) :
    (1-m/q)*0+(m/q)*q=m ∧
    (1-m/q)*bitEntropy 0+(m/q)*bitEntropy q=m*bitEntropy q/q ∧
    (1-m/q)*0*(1-0)+(m/q)*q*(1-q)=m*(1-q) := by
  simp only [bitEntropy,FranklV10Coupling.entropyTerm,zero_mul,zero_sub,mul_zero,
    Real.log_one,neg_zero,add_zero,sub_zero,zero_add]
  constructor
  · field_simp
  constructor <;> field_simp <;> ring
end FranklV22YZEarlyMoment
#print axioms FranklV22YZEarlyMoment.fitted_conditional_variance
#print axioms FranklV22YZEarlyMoment.fitted_hinge_exact
#print axioms FranklV22YZEarlyMoment.fit2_actual_moments
