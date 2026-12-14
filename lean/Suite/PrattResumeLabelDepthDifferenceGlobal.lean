import Suite.PrattResumeLabelTotalDepth
import Suite.PrattResumeLabelDepthFourier
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000

def prattLabelCenteredDepthGenGlobal (T θ : ℝ) (p : ℕ) : ℂ :=
  Complex.exp ((-(T*θ):ℝ)*Complex.I)*
    prattLabelDepthGenerating (Complex.exp ((θ:ℂ)*Complex.I)) (fun _=>1) p

theorem pratt_label_centered_depth_gen_expansion_global (T θ : ℝ) (p : ℕ) :
    prattLabelCenteredDepthGenGlobal T θ p=
      ∑ w∈prattDownWords p,Complex.exp (((w.length:ℝ)-T)*θ*Complex.I) := by
  unfold prattLabelCenteredDepthGenGlobal prattLabelDepthGenerating
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  simp only [Complex.ofReal_one,mul_one,←Complex.exp_nat_mul,←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem pratt_label_depth_generator_first_derivative_global (p : ℕ) :
    HasDerivAt (fun z : ℂ=>prattLabelDepthGenerating z (fun _=>1) p)
      (prattLabelTotalDepth p:ℂ) 1 := by
  unfold prattLabelDepthGenerating prattLabelTotalDepth
  push_cast
  simp only [Complex.ofReal_one,mul_one, ← Finset.sum_apply]
  apply HasDerivAt.sum
  intro w hw
  simpa only [id_eq,one_pow,mul_one] using ((hasDerivAt_id (1:ℂ)).pow w.length)

theorem pratt_label_imaginary_exp_square_remainder (x : ℝ) :
    ‖Complex.exp ((x:ℂ)*Complex.I)-1-(x:ℂ)*Complex.I‖≤3*x^2 := by
  have hX : ‖(x:ℂ)*Complex.I‖=|x| := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hE : ‖Complex.exp ((x:ℂ)*Complex.I)‖=1 := by
    rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,Real.exp_zero]
  by_cases h : |x|≤1
  · have he := Complex.norm_exp_sub_one_sub_id_le (x:=(x:ℂ)*Complex.I)
      (hX.trans_le h)
    rw [hX,sq_abs] at he
    exact he.trans (by nlinarith only [sq_nonneg x])
  · have h₀ : 1≤|x| := le_of_not_ge h
    have hN := norm_sub_le (Complex.exp ((x:ℂ)*Complex.I)-1) ((x:ℂ)*Complex.I)
    have he := norm_sub_le (Complex.exp ((x:ℂ)*Complex.I)) (1:ℂ)
    rw [hE,norm_one] at he
    rw [hX] at hN
    refine hN.trans ((add_le_add_right he _).trans ?_)
    nlinarith only [mul_nonneg (show 0≤|x|-1 by linarith) (show 0≤3*|x|+2 by linarith [abs_nonneg x]),sq_abs x]

theorem pratt_label_centered_depth_first_difference_global (T θ : ℝ) (p : ℕ) :
    ‖prattLabelCenteredDepthGenGlobal T θ p-(vertices p:ℂ)-
      (θ:ℂ)*Complex.I*((prattLabelTotalDepth p:ℂ)-(T:ℂ)*(vertices p:ℂ))‖≤
      (3*θ^2)*(∑ w∈prattDownWords p,((w.length:ℝ)-T)^2) := by
  let S := prattDownWords p
  let X (w : List ℕ) : ℂ := ((w.length:ℝ)-T)*θ*Complex.I
  have hReal (w : List ℕ) : ‖X w‖=|((w.length:ℝ)-T)*θ| := by
    have he : X w=(((w.length:ℝ)-T)*θ:ℝ)*Complex.I := by unfold X; push_cast; ring
    rw [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hL : (∑ w∈S,X w)=(θ:ℂ)*Complex.I*((prattLabelTotalDepth p:ℂ)-(T:ℂ)*(vertices p:ℂ)) := by
    unfold prattLabelTotalDepth
    push_cast
    rw [←pratt_down_words_card]
    change (∑ w∈S,X w)=↑θ*Complex.I*((∑ w∈S,(w.length:ℂ))-(T:ℂ)*(S.card:ℂ))
    calc
      _ = ∑ w∈S, (θ:ℂ)*Complex.I*((w.length:ℂ)-(T:ℂ)) := by
        apply Finset.sum_congr rfl
        intro w hw
        unfold X
        push_cast
        ring
      _ = (θ:ℂ)*Complex.I*(∑ w∈S,((w.length:ℂ)-(T:ℂ))) := by rw [Finset.mul_sum]
      _ = _ := by rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm (S.card:ℂ)]
  have hV : (∑ _w∈S,(1:ℂ))=(vertices p:ℂ) := by simp [S,pratt_down_words_card]
  rw [pratt_label_centered_depth_gen_expansion_global]
  change ‖(∑ w∈S,Complex.exp (X w))-(vertices p:ℂ)-_‖≤_
  rw [←hL,←hV,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w hw
  have he : X w=(((w.length:ℝ)-T)*θ:ℝ)*Complex.I := by unfold X; push_cast; ring
  rw [he]
  exact (pratt_label_imaginary_exp_square_remainder (((w.length:ℝ)-T)*θ)).trans_eq (by ring)

#print axioms pratt_label_depth_generator_first_derivative_global
#print axioms pratt_label_centered_depth_first_difference_global
end
end Pratt
