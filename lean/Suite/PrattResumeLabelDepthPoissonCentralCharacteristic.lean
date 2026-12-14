import Suite.PrattResumeLabelDepthPoisson
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace Pratt
open Filter Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1800000

def prattLabelPoissonCentralCF (t T : ℝ) : ℂ :=
  ∑' j, (prattLabelPoisson T j:ℂ)*
    Complex.exp (((t*((j:ℝ)-T)/Real.sqrt T:ℝ):ℂ)*Complex.I)

theorem pratt_label_poisson_central_cf_exact (t T : ℝ) :
    prattLabelPoissonCentralCF t T =
      Complex.exp ((T:ℂ)*(Complex.exp (((t/Real.sqrt T:ℝ):ℂ)*Complex.I)-1-
        ((t/Real.sqrt T:ℝ):ℂ)*Complex.I)) := by
  let z : ℂ := ((t/Real.sqrt T:ℝ):ℂ)*Complex.I
  unfold prattLabelPoissonCentralCF
  have he (j : ℕ) : Complex.exp (((t*((j:ℝ)-T)/Real.sqrt T:ℝ):ℂ)*Complex.I)=
      Complex.exp (-(T:ℂ)*z)*(Complex.exp z)^j := by
    rw [←Complex.exp_nat_mul,←Complex.exp_add]
    congr 1
    unfold z
    push_cast
    ring
  simp_rw [he]
  have h (j : ℕ) :
      (prattLabelPoisson T j:ℂ)*(Complex.exp (-(T:ℂ)*z)*(Complex.exp z)^j)=
      Complex.exp (-(T:ℂ)*z)*((prattLabelPoisson T j:ℂ)*(Complex.exp z)^j) := by ring
  simp_rw [h,tsum_mul_left,pratt_label_depth_poisson_generating,←Complex.exp_add]
  congr 1
  ring

theorem pratt_label_depth_poisson_central_characteristic (t : ℝ) :
    Tendsto (prattLabelPoissonCentralCF t) atTop (𝓝 (Complex.exp ((-(t^2/2):ℝ):ℂ))) := by
  let z (T : ℝ) : ℂ := ((t/Real.sqrt T:ℝ):ℂ)*Complex.I
  let y (T : ℝ) : ℂ := (T:ℂ)*(Complex.exp (z T)-1-z T)
  have hY : Tendsto y atTop (𝓝 ((-(t^2/2):ℝ):ℂ)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    let J := Real.exp |t| *|t|^3
    have hD : Tendsto (fun T : ℝ=>J*T^(-(1/2:ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).const_mul J
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ hD
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    have hT₀ : 0<T := by linarith
    have hS := Real.sqrt_pos.mpr hT₀
    have hS₁ : 1≤Real.sqrt T := by simpa using Real.sqrt_le_sqrt hT
    have hNorm : ‖z T‖=|t|/Real.sqrt T := by
      unfold z
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hS]
    have hPoly : (∑ m∈Finset.range 3,z T^m/(m.factorial:ℂ))=1+z T+(z T)^2/2 := by
      norm_num [Finset.sum_range_succ,Nat.factorial]
    have hErr := Complex.norm_exp_sub_sum_le_norm_mul_exp (z T) 3
    rw [hPoly,show Complex.exp (z T)-(1+z T+(z T)^2/2)=Complex.exp (z T)-1-z T-(z T)^2/2 by ring] at hErr
    have hMain : (T:ℂ)*((z T)^2/2)=((-(t^2/2):ℝ):ℂ) := by
      unfold z
      push_cast
      rw [mul_pow,Complex.I_sq]
      have hr : (↑(Real.sqrt T):ℂ)^2=(T:ℂ) := by
        rw [←Complex.ofReal_pow,Real.sq_sqrt hT₀.le]
      rw [div_pow,hr]
      field_simp [Complex.ofReal_ne_zero.mpr hT₀.ne']
      ring
    change ‖(T:ℂ)*(Complex.exp (z T)-1-z T)-_‖≤_
    rw [←hMain,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT₀]
    have hUp := mul_le_mul_of_nonneg_left hErr hT₀.le
    refine hUp.trans ?_
    have hE : Real.exp ‖z T‖≤Real.exp |t| :=
      Real.exp_le_exp.mpr (by rw [hNorm]; exact div_le_self (abs_nonneg _) hS₁)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by positivity)) hT₀.le).trans_eq ?_
    rw [hNorm,div_pow,show (Real.sqrt T)^3=T*Real.sqrt T by
      rw [pow_succ,Real.sq_sqrt hT₀.le],
      Real.rpow_neg hT₀.le,←Real.sqrt_eq_rpow]
    unfold J
    field_simp [hS.ne',hT₀.ne']
    ring
  have h := Complex.continuous_exp.continuousAt.tendsto.comp hY
  refine h.congr' (Eventually.of_forall (fun T=>?_))
  exact (pratt_label_poisson_central_cf_exact t T).symm

#print axioms pratt_label_poisson_central_cf_exact
#print axioms pratt_label_depth_poisson_central_characteristic
end
end Pratt
