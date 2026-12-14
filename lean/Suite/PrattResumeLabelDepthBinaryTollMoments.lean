import Suite.PrattResumeLabelDepthBinaryTollIntegrals

namespace Pratt
open Real Set MeasureTheory
open scoped Interval
noncomputable section
set_option maxHeartbeats 2900000

/-- The toll in the two-child representation obtained by peeling the
first genuine size-biased stick. -/
def prattBinaryToll (t : ℝ) : ℝ := t+binaryTollLog t+binaryTollLog (1-t)

private theorem refl01 (f : ℝ→ℝ) :
    (∫ t : ℝ in (0:ℝ)..1,f (1-t))=(∫ t : ℝ in (0:ℝ)..1,f t) := by
  simpa using intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) f 1

private theorem first01 : (∫ t : ℝ in (0:ℝ)..1,t)=(1:ℝ)/2 := by
  convert (integral_pow (a:=0) (b:=1) (n:=1)) using 1 <;> norm_num

private theorem second01 : (∫ t : ℝ in (0:ℝ)..1,t^2)=(1:ℝ)/3 := by
  convert (integral_pow (a:=0) (b:=1) (n:=2)) using 1 <;> norm_num

private theorem binary_toll_log_right_cont : Continuous (fun t : ℝ=>binaryTollLog (1-t)) :=
  binaryTollLog_continuous.comp (continuous_const.sub continuous_id)

theorem binary_toll_exact_mean :
    (∫ t : ℝ in (0:ℝ)..1,prattBinaryToll t)=0 := by
  have hu : IntervalIntegrable (fun t : ℝ=>t) volume 0 1 := continuous_id.intervalIntegrable _ _
  have h0 : IntervalIntegrable binaryTollLog volume 0 1 :=
    binaryTollLog_continuous.intervalIntegrable 0 1
  have h1 : IntervalIntegrable (fun t : ℝ=>binaryTollLog (1-t)) volume 0 1 :=
    binary_toll_log_right_cont.intervalIntegrable 0 1
  unfold prattBinaryToll
  rw [intervalIntegral.integral_add (hu.add h0) h1,intervalIntegral.integral_add hu h0,
    refl01 binaryTollLog,first01,binary_toll_log_integral]
  norm_num

private theorem binary_toll_left_cross :
    (∫ t : ℝ in (0:ℝ)..1,t*binaryTollLog t)= -(1:ℝ)/9 := by
  calc
    _ = (∫ t : ℝ in (0:ℝ)..1,t^2*Real.log t) := by
      congr 1
      funext t
      unfold binaryTollLog
      ring
    _ = _ := binary_toll_second_weighted_log

private theorem binary_toll_right_cross :
    (∫ t : ℝ in (0:ℝ)..1,t*binaryTollLog (1-t))= -(5:ℝ)/36 := by
  have er := refl01 (fun t : ℝ=>(1-t)*binaryTollLog t)
  simp only [sub_sub_cancel] at er
  have hh : (fun t : ℝ=>(1-t)*binaryTollLog t)=fun t=>binaryTollLog t-t*binaryTollLog t := by
    funext t
    ring
  have h0 : IntervalIntegrable binaryTollLog volume 0 1 := binaryTollLog_continuous.intervalIntegrable _ _
  have hleft : IntervalIntegrable (fun t : ℝ=>t*binaryTollLog t) volume 0 1 :=
    (continuous_id.mul binaryTollLog_continuous).intervalIntegrable _ _
  rw [er,hh,intervalIntegral.integral_sub h0 hleft,
    binary_toll_log_integral,binary_toll_left_cross]
  norm_num

theorem binary_toll_exact_variance :
    (∫ t : ℝ in (0:ℝ)..1,(prattBinaryToll t)^2)=(2-Real.pi^2/6)/3 := by
  let U (t : ℝ) := t
  let G (t : ℝ) := binaryTollLog t
  let H (t : ℝ) := binaryTollLog (1-t)
  have cU : Continuous U := continuous_id
  have cG : Continuous G := binaryTollLog_continuous
  have cH : Continuous H := binary_toll_log_right_cont
  let p₁ (t : ℝ) := U t^2
  let p₂ (t : ℝ) := G t^2
  let p₃ (t : ℝ) := H t^2
  let p₄ (t : ℝ) := 2*(U t*G t)
  let p₅ (t : ℝ) := 2*(U t*H t)
  let p₆ (t : ℝ) := 2*(G t*H t)
  have I1 : IntervalIntegrable p₁ volume 0 1 := (cU.pow 2).intervalIntegrable _ _
  have I2 : IntervalIntegrable p₂ volume 0 1 := (cG.pow 2).intervalIntegrable _ _
  have I3 : IntervalIntegrable p₃ volume 0 1 := (cH.pow 2).intervalIntegrable _ _
  have I4 : IntervalIntegrable p₄ volume 0 1 := ((cU.mul cG).intervalIntegrable 0 1).const_mul 2
  have I5 : IntervalIntegrable p₅ volume 0 1 := ((cU.mul cH).intervalIntegrable 0 1).const_mul 2
  have I6 : IntervalIntegrable p₆ volume 0 1 := ((cG.mul cH).intervalIntegrable 0 1).const_mul 2
  have P3 : (∫ t : ℝ in (0:ℝ)..1,p₃ t)= (2:ℝ)/27 := by
    change (∫ t : ℝ in (0:ℝ)..1,(binaryTollLog (1-t))^2)=_
    rw [refl01 (fun t : ℝ=>(binaryTollLog t)^2),binary_toll_log_square]
  have e : (fun t : ℝ=>(prattBinaryToll t)^2)=fun t=>
      p₁ t+p₂ t+p₃ t+p₄ t+p₅ t+p₆ t := by
    funext t
    unfold p₁ p₂ p₃ p₄ p₅ p₆ U G H prattBinaryToll
    ring
  rw [e,intervalIntegral.integral_add ((((I1.add I2).add I3).add I4).add I5) I6,
    intervalIntegral.integral_add (((I1.add I2).add I3).add I4) I5,
    intervalIntegral.integral_add ((I1.add I2).add I3) I4,
    intervalIntegral.integral_add (I1.add I2) I3,
    intervalIntegral.integral_add I1 I2,P3]
  change (∫ t : ℝ in (0:ℝ)..1,t^2)+(∫ t : ℝ in (0:ℝ)..1,(binaryTollLog t)^2)+2/27+
    (∫ t : ℝ in (0:ℝ)..1,2*(t*binaryTollLog t))+
    (∫ t : ℝ in (0:ℝ)..1,2*(t*binaryTollLog (1-t)))+
    (∫ t : ℝ in (0:ℝ)..1,2*(binaryTollLog t*binaryTollLog (1-t)))=_
  simp_rw [intervalIntegral.integral_const_mul]
  rw [second01,binary_toll_log_square,binary_toll_left_cross,binary_toll_right_cross,
    binary_toll_weighted_log_product]
  ring

/-- Exact squared weight of the two branches of the original binary
model. This is the contraction factor after independent centering. -/
theorem binary_toll_exact_branch_weight_factor :
    (∫ t : ℝ in (0:ℝ)..1,t^2+(1-t)^2)=(2:ℝ)/3 := by
  have h : IntervalIntegrable (fun t : ℝ=>t^2) volume 0 1 :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have h' : IntervalIntegrable (fun t : ℝ=>(1-t)^2) volume 0 1 :=
    ((continuous_const.sub continuous_id).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h h',refl01 (fun t : ℝ=>t^2),second01]
  norm_num

end
end Pratt

#print axioms Pratt.binary_toll_exact_mean
#print axioms Pratt.binary_toll_exact_variance
#print axioms Pratt.binary_toll_exact_branch_weight_factor

