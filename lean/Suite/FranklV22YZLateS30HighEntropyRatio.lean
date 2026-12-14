import Suite.FranklV22YZLateAllowance136TailReal

namespace FranklV22YZLateS30HighEntropyRatio
open Real Set
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (bitEntropy_eq_bin)

private theorem log_thousand_lower : (6.9:ℝ)≤log 1000 := by
  have L := log_le_sub_one_of_pos (by norm_num : 0<(128:ℝ)/125)
  rw [show (128:ℝ)/125=((125:ℝ)/128)⁻¹ by norm_num, log_inv] at L
  have E : log (1000:ℝ)=10*log 2+log (125/128) := by
    calc
      _ = log (((2:ℝ)^10)*(125/128)) := by congr 1 <;> norm_num
      _ = _ := by
        rw [log_mul (by positivity) (by positivity),log_pow]
        norm_num
  rw [E]
  norm_num at L
  linarith only [L,log_two_gt_d9]

private theorem A0_formula {y : ℝ} (Y : 0<y) :
    A0 y = -log y-((1-y)/y)*log (1-y) := by
  rw [A0,bitEntropy_eq_bin,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold negMulLog
  field_simp [Y.ne']
  ring

private theorem exact_correction {y : ℝ} (Y : y∈Ioo (0:ℝ) 1) :
    A0 (y*y)-2*A0 y =
      -((1-y)/y^2)*((1+y)*log (1+y)+(1-y)*log (1-y)) := by
  have P : 0<1-y := sub_pos.mpr Y.2
  have Q : 0<1+y := by linarith only [Y.1]
  rw [A0_formula (mul_pos Y.1 Y.1),A0_formula Y.1,log_mul Y.1.ne' Y.1.ne',
    show 1-y*y=(1-y)*(1+y) by ring,log_mul P.ne' Q.ne']
  field_simp [Y.1.ne']
  ring

theorem high_A0_square_ratio {y : ℝ} (YL : (0.999:ℝ)≤y) (YU : y≤1) :
    (1.82:ℝ)*A0 y≤A0 (y*y) := by
  have Y0 : 0<y := by linarith only [YL]
  rcases eq_or_lt_of_le YU with rfl|YT
  · simp [A0,bitEntropy_eq_bin]
  let t : ℝ := 1-y
  have tp : 0<t := sub_pos.mpr YT
  have tmax : t≤(1000:ℝ)⁻¹ := by dsimp [t]; linarith only [YL]
  have LOGt := log_le_log tp tmax
  rw [log_inv] at LOGt
  have N := log_le_sub_one_of_pos Y0
  have AI : t*(y+6.9)/y≤A0 y := by
    apply (div_le_iff₀ Y0).2
    have E : A0 y*y = -y*log y - t*log t := by
      rw [A0_formula Y0]
      dsimp [t]
      field_simp [Y0.ne']
      ring
    rw [E]
    have L := mul_le_mul_of_nonneg_left (show t≤-log y by dsimp [t]; linarith only [N]) Y0.le
    have R := mul_le_mul_of_nonneg_left
      (show (6.9:ℝ)≤-log t by linarith only [LOGt,log_thousand_lower]) tp.le
    calc
      t*(y+6.9)=y*t+t*6.9 := by ring
      _≤y*(-log y)+t*(-log t) := add_le_add L R
      _= -y*log y-t*log t := by ring
  have G0 : 0≤log (1+y) := log_nonneg (by linarith only [Y0])
  have GU : log (1+y)≤log 2 := log_le_log (by linarith only [Y0]) (by linarith only [YU])
  have L1 := mul_le_mul (show 1+y≤2 by linarith only [YU]) GU G0 (by norm_num : (0:ℝ)≤2)
  have L2 : t*log t≤0 := mul_nonpos_of_nonneg_of_nonpos tp.le (log_nonpos tp.le
    (tmax.trans (by norm_num)))
  have H : (1+y)*log (1+y)+t*log t≤1.388 := by
    calc
      _≤(1+y)*log (1+y) := add_le_of_nonpos_right L2
      _≤2*log 2 := L1
      _≤_ := by linarith only [log_two_lt_d9]
  have J : (1.388:ℝ)≤0.18*(y+6.9)*y := by
    have A : (0.999:ℝ)+6.9≤y+6.9 := add_le_add_right YL _
    have B := mul_le_mul A YL (by norm_num : (0:ℝ)≤0.999)
      (by linarith only [Y0] : 0≤y+6.9)
    linarith only [B]
  have P : 1.388*t/y^2≤0.18*A0 y := by
    calc
      _ ≤ (0.18*(y+6.9)*y)*t/y^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right J tp.le) (sq_nonneg y)
      _ = 0.18*(t*(y+6.9)/y) := by field_simp [Y0.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left AI (by norm_num)
  have C := exact_correction ⟨Y0,YT⟩
  change A0 (y*y)-2*A0 y=-(t/y^2)*((1+y)*log (1+y)+t*log t) at C
  have D := mul_le_mul_of_nonneg_left H (div_nonneg tp.le (sq_nonneg y))
  have D' : t/y^2*((1+y)*log (1+y)+t*log t)≤1.388*t/y^2 :=
    D.trans_eq (show t/y^2*1.388=1.388*t/y^2 by ring)
  have S : -(1.388*t/y^2)≤A0 (y*y)-2*A0 y := by
    rw [C]
    convert neg_le_neg D' using 1 <;> ring
  linarith only [S,P]

end FranklV22YZLateS30HighEntropyRatio
#print axioms FranklV22YZLateS30HighEntropyRatio.high_A0_square_ratio

namespace FranklV22YZLateS30HighEndpointAlgebra
open Real Set
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateOuterPairBoxes (twoAtoms atomicSite bend atom_expansion_exact)

private theorem A01 : A0 (1:ℝ)=0 := by
  simp [A0,FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]

noncomputable def gap (x y : ℝ) : ℝ := 2*A0 (x*y)-A0 (x*x)-A0 (y*y)

theorem fitted_high_endpoint_diff
    {α γ m k τ δ β η e x y q w : ℝ}
    (AX : 0<A0 x) (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    let a := A0 x; let b := A0 y; let v := A0 q/a
    let f := atomicSite α γ m k τ δ β η
    twoAtoms α γ m k τ δ β η e x y w-
        twoAtoms α γ m k τ δ β η e x 1 v =
      (1-w)*(f y-f 1) + α*w*(1-w)*(gap x y-gap x 1) -
        b*(1-w)/a*(f x-f 1+α*(1-w-v)*gap x 1) := by
  dsimp only
  let a := A0 x
  let b := A0 y
  let v := A0 q/a
  let f := atomicSite α γ m k τ δ β η
  have F : w-v= -(b*(1-w)/a) := by
    dsimp [v,a,b]
    field_simp [AX.ne']
    linarith only [FIT]
  change _ = (1-w)*(f y-f 1)+α*w*(1-w)*(gap x y-gap x 1)-
    b*(1-w)/a*(f x-f 1+α*(1-w-v)*gap x 1)
  calc
    _ = (1-w)*(f y-f 1)+α*w*(1-w)*(gap x y-gap x 1)+
        (w-v)*(f x-f 1+α*(1-w-v)*gap x 1) := by
      rw [atom_expansion_exact,atom_expansion_exact]
      unfold bend gap f v a
      ring
    _ = _ := by rw [F]; ring

end FranklV22YZLateS30HighEndpointAlgebra

#print axioms FranklV22YZLateS30HighEndpointAlgebra.fitted_high_endpoint_diff
