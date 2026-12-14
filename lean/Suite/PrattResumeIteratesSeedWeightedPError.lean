import Suite.PrattResumeEarlyBoundedProgressionRow

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 6500000

private theorem seed_shifted_reciprocal_log (a n : ℕ) (ha : 0<a) :
    (∑ i∈Finset.range n,1/((a:ℝ)+(i:ℝ)+1))≤
      Real.log ((a:ℝ)+(n:ℝ))-Real.log (a:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let x := (a:ℝ)+(n:ℝ)
    have ha0 : (0:ℝ)<a := by exact_mod_cast ha
    have hx : 0<x := by dsimp [x]; positivity
    have H := Real.log_le_sub_one_of_pos (show 0<x/(x+1) by positivity)
    rw [Real.log_div hx.ne' (by positivity : x+1≠0)] at H
    have hE : x/(x+1)-1= -(1/(x+1)) := by field_simp [show x+1≠0 by positivity]
    rw [hE] at H
    rw [Finset.sum_range_succ,Nat.cast_succ]
    change (∑ i∈Finset.range n,1/((a:ℝ)+(i:ℝ)+1))+1/(x+1)≤
      Real.log ((a:ℝ)+((n:ℝ)+1))-Real.log (a:ℝ)
    have hA : (a:ℝ)+((n:ℝ)+1)=x+1 := by dsimp [x]; ring
    rw [hA]
    change _≤Real.log x-Real.log (a:ℝ) at ih
    linarith only [ih,H]

/-- Actual weighted bounded-range P correction for the companion's
G_j/t tests. Uses only monotonicity, w(y)≤H/y and the raw literal
relative error at integer endpoints. In this natural model the
entire replacement error is δ H (R+2)/p. -/
theorem pratt_seed_weighted_P_abel_error (p a n : ℕ) (w : ℕ→ℝ) (δ H R : ℝ)
    (hp : 0<p) (ha : 1<a) (hδ : 0≤δ) (hH : 0≤H)
    (hR : Real.log ((a+n:ℕ):ℝ)≤R*Real.log (a:ℝ))
    (hLa : 1≤Real.log (a:ℝ))
    (hw : ∀ i≤n, 0≤w (a+i) ∧ w (a+i)≤H/((a+i:ℕ):ℝ))
    (hW : ∀ i<n,w (a+i+1)≤w (a+i))
    (hErr : ∀ i≤n, |(prattProgressionPrimeCount (a+i) p:ℝ)-prattEarlyCountModel p (a+i)|≤
      δ*prattEarlyCountModel p (a+i)) :
    |prattEarlyProgressionWeighted p a n w-prattEarlyAbelModel (prattEarlyCountModel p) w a n|≤
      δ*H*(R+2)/(p:ℝ) := by
  let M := prattEarlyCountModel p
  let I := prattEarlyAbelModel M w a n
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp
  have ha0 : (0:ℝ)<a := by exact_mod_cast (show 0<a by omega)
  have hla : 0<Real.log (a:ℝ) := by linarith
  have hδH := pratt_early_progression_abel_error p a n M w δ hErr (fun i hi=>(hw i hi).1) hW
  have hEq : M (a+n)*w (a+n)+M a*w a+
      (∑ i∈Finset.range n,M (a+i)*(w (a+i)-w (a+i+1)))=I+2*M a*w a := by
    unfold I prattEarlyAbelModel
    ring
  rw [hEq] at hδH
  have hStep (i : ℕ) (hi : i<n) :
      (M (a+i+1)-M (a+i))*w (a+i+1)≤
      H/((p:ℝ)*Real.log (a:ℝ))*(1/((a:ℝ)+(i:ℝ)+1)) := by
    let x := (a:ℝ)+(i:ℝ)
    let y := x+1
    have hx : 0<x := by dsimp [x]; positivity
    have hy : 0<y := by dsimp [y]; positivity
    have hLx : Real.log (a:ℝ)≤Real.log x := Real.log_le_log ha0 (by dsimp [x]; linarith [show 0≤(i:ℝ) by positivity])
    have hLl : Real.log x≤Real.log y := Real.log_le_log hx (by dsimp [y]; linarith)
    have hLx0 : 0<Real.log x := hla.trans_le hLx
    have hLy0 : 0<Real.log y := hLx0.trans_le hLl
    have H₁ : x/((p:ℝ)*Real.log y)≤x/((p:ℝ)*Real.log x) :=
      div_le_div_of_nonneg_left hx.le (by positivity) (mul_le_mul_of_nonneg_left hLl hp0.le)
    have H₂ : y/((p:ℝ)*Real.log y)-x/((p:ℝ)*Real.log y)=1/((p:ℝ)*Real.log y) := by
      rw [←sub_div,show y-x=1 by dsimp [y]; ring]
    have hm : M (a+i+1)-M (a+i)≤1/((p:ℝ)*Real.log y) := by
      have hxy : y/((p:ℝ)*Real.log y)-x/((p:ℝ)*Real.log x)≤1/((p:ℝ)*Real.log y) :=
        (sub_le_sub_left H₁ _).trans_eq H₂
      simpa only [M,prattEarlyCountModel,x,y,Nat.cast_add,Nat.cast_one] using hxy
    have hA := mul_le_mul_of_nonneg_right hm (hw (i+1) (Nat.succ_le_of_lt hi)).1
    have hB := mul_le_mul_of_nonneg_left (hw (i+1) (Nat.succ_le_of_lt hi)).2
      (show 0≤1/((p:ℝ)*Real.log y) by positivity)
    have hC := mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (show 0<(p:ℝ)*Real.log (a:ℝ) by positivity)
        (mul_le_mul_of_nonneg_left (hLx.trans hLl) hp0.le))
      (show 0≤H/y by positivity)
    have hB' : (1/((p:ℝ)*Real.log y))*w (a+i+1)≤(1/((p:ℝ)*Real.log y))*(H/y) := by
      simpa only [y,x,Nat.cast_add,Nat.cast_one,Nat.add_assoc,add_assoc] using hB
    refine (hA.trans (hB'.trans hC)).trans_eq ?_
    dsimp [y,x]
    ring
  have hI : I≤H*R/(p:ℝ) := by
    unfold I prattEarlyAbelModel
    rw [←pratt_early_discrete_abel M w a n]
    apply (Finset.sum_le_sum (fun i hi=> hStep i (Finset.mem_range.mp hi))).trans
    rw [←Finset.mul_sum]
    have hLog := seed_shifted_reciprocal_log a n (by omega)
    have hC : (∑ i∈Finset.range n,1/((a:ℝ)+(i:ℝ)+1))≤R*Real.log (a:ℝ) :=
      hLog.trans (by push_cast at hR; linarith only [hR,hla.le])
    apply (mul_le_mul_of_nonneg_left hC (by positivity)).trans_eq
    field_simp [hp0.ne',hla.ne']
    ring
  have hend : M a*w a≤H/(p:ℝ) := by
    have he := mul_le_mul_of_nonneg_left (by simpa using (hw 0 (Nat.zero_le n)).2)
      (show 0≤M a by unfold M prattEarlyCountModel; positivity)
    refine he.trans ?_
    have hE : M a*(H/(a:ℝ))=H/((p:ℝ)*Real.log (a:ℝ)) := by
      unfold M prattEarlyCountModel
      field_simp [ha0.ne',hp0.ne',hla.ne']
      ring
    rw [hE]
    apply div_le_div_of_nonneg_left hH hp0
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hLa hp0.le
  apply hδH.trans
  have H₁ := mul_le_mul_of_nonneg_left hI hδ
  have H₂ := mul_le_mul_of_nonneg_left hend (show 0≤δ*2 by positivity)
  calc
    _ = δ*I+δ*2*(M a*w a) := by ring
    _ ≤ δ*(H*R/(p:ℝ))+δ*2*(H/(p:ℝ)) := add_le_add H₁ H₂
    _ = _ := by ring

#print axioms pratt_seed_weighted_P_abel_error
end
end Pratt

