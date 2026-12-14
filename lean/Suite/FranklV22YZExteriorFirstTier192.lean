import Suite.FranklV22YZE2SimpleDebit

namespace FranklV22YZExteriorFirstTier192
open Real Set Finset
open FranklV22YZActualExteriorDebit FranklV22YZExteriorGram FranklV22YZBreakpoints
open FranklV22ShiftEntropyConcave FranklV22YZS12GateOptimizer FranklV22YZActualSecondPlane
open FranklV22YZClosedRateCell (f_eq)
open scoped BigOperators

set_option maxHeartbeats 800000 in
theorem first_tier_scalar (a U V delta F : ℝ)
    (ha : a∈Icc (0:ℝ) 1) (hU : 0≤U) (hV : 0≤V) (hF0 : 0≤F)
    (hf : F≤U+delta+0.707*V) (hD1 : delta≤0.110*U) (hD2 : delta≤(0.18*(0.09/0.6112))*a)
    (hL : 0.35*(0.6112-a)+6.6*delta≤U) (hDen : a=1→U=0) :
    F^2≤max ((U+V)^2) (V^2+U^2/(1-a)) := by
  by_cases H : delta≤0.293*V
  · exact (pow_le_pow_left₀ hF0 (by linarith only [hf,H]) 2).trans (le_max_left _ _)
  have d0 : 0<delta := lt_of_le_of_lt (by positivity : 0≤(0.293:ℝ)*V) (lt_of_not_ge H)
  have a0 : 0<a := by nlinarith only [ha.1,d0,hD2]
  have U0 : 0<U := by linarith only [hD1,d0]
  have a1 : a<1 := lt_of_le_of_ne ha.2 (fun q=>U0.ne' (hDen q))
  have VU : V≤(0.110/0.293)*U := by linarith only [lt_of_not_ge H,hD1]
  refine le_trans ?_ (le_max_right _ _)
  by_cases hA : 0.43≤a
  · have K : 0≤(0.110/0.293)*U-V := sub_nonneg.mpr VU
    have L : 0≤2*1.110*0.707*U-(1-0.707^2)*((0.110/0.293)*U+V) := by
      linarith only [VU,hU]
    have O : (1.110*U+0.707*V)^2≤V^2+U^2/0.57 := by
      have T := mul_nonneg K L
      ring_nf at T ⊢
      nlinarith only [T,sq_nonneg U]
    have R : U^2/0.57≤U^2/(1-a) :=
      div_le_div_of_nonneg_left (sq_nonneg U) (sub_pos.mpr a1) (by linarith only [hA])
    exact (pow_le_pow_left₀ hF0 (by linarith only [hf,hD1]) 2).trans (O.trans (add_le_add_left R _))
  · let z := delta/a
    let q := sqrt (1-a)
    have z0 : 0≤z := div_nonneg d0.le a0.le
    have zr : z≤0.18*(0.09/0.6112) := (div_le_iff₀ a0).2 hD2
    have zd : z*a=delta := div_mul_cancel₀ _ a0.ne'
    have q0 : 0<q := sqrt_pos.2 (sub_pos.mpr a1)
    have q2 : q^2=1-a := sq_sqrt (sub_nonneg.mpr a1.le)
    have qL : q≤1-a/2 := by
      apply sqrt_le_iff.mpr
      constructor <;> nlinarith only [ha.1,ha.2,sq_nonneg (a/2)]
    have Den : q*(1+q)≤2-1.5*a := by linarith only [q2,qL]
    have C0 : 0≤(2-1.5*a)/0.293-6.6*a := by
      ring_nf
      linarith only [lt_of_not_ge hA]
    have A : (z/0.293)*(2-1.5*a)≤0.35*(0.6112-a)+6.6*a*z := by
      have M := mul_le_mul_of_nonneg_left zr C0
      have R : ((2-1.5*a)/0.293-6.6*a)*(0.18*(0.09/0.6112))≤0.35*(0.6112-a) := by
        ring_nf
        linarith only [lt_of_not_ge hA,a0.le]
      have W := M.trans R
      ring_nf at W ⊢
      linarith only [W]
    have B : (z/0.293)*(q*(1+q))≤U := by
      have T := mul_le_mul_of_nonneg_left Den (div_nonneg z0 (by norm_num : (0:ℝ)≤0.293))
      exact (T.trans A).trans (by rw [show 6.6*a*z=6.6*(z*a) by ring,zd]; exact hL)
    have Q : (z/0.293*a)*q≤U*(1-q) := by
      apply le_of_mul_le_mul_right _ (by linarith only [q0] : 0<1+q)
      calc
        _ = ((z/0.293)*(q*(1+q)))*a := by ring
        _ ≤ U*a := mul_le_mul_of_nonneg_right B a0.le
        _ = U*(1-q^2) := by rw [q2]; ring
        _ = _ := by ring
    have FV : F≤U+z/0.293*a := by
      have L : V≤delta/0.293 := (le_div_iff₀ (by norm_num)).2 (by simpa only [mul_comm] using (lt_of_not_ge H).le)
      calc
        _ ≤ U+delta+0.707*V := hf
        _ ≤ U+delta+0.707*(delta/0.293) := add_le_add_left (mul_le_mul_of_nonneg_left L (by norm_num)) _
        _ = _ := by rw [←zd]; ring
    have RF : F≤U/q := by
      apply (le_div_iff₀ q0).2
      have B := mul_le_mul_of_nonneg_right FV q0.le
      linarith only [B,Q]
    exact (pow_le_pow_left₀ hF0 RF 2).trans (by rw [div_pow,q2]; linarith only [sq_nonneg V])

noncomputable def fs (x : ℝ) := (1/sqrt 0.192)*f x

set_option maxHeartbeats 2000000 in
theorem actual_first_tier_debit_of_pointwise {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (tr : I→C) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (hx : ∀ i,x i∈Icc (0:ℝ) 1) (hm : 0.6112≤WAvg w x)
    (he : WAvg w (fun i=>h (x i))≤0.09)
    (LO : ∀ {y : ℝ}, y∈Icc (0:ℝ) 1 → y<0.999 →
      fs y-g y≤0.110*g y ∧ fs y-g y≤0.18*(h y-(0.09/0.6112)*y) ∧
      0.35*y+6.6*(fs y-g y)≤g y)
    (HI : ∀ {y : ℝ}, y∈Icc (0:ℝ) 1 → 0.999≤y → fs y≤0.707*g y) :
    debit w x≤0.192*actualWeightedOptimizer w x tr := by
  classical
  let L := univ.filter (fun i=>x i<0.999)
  let U := univ.filter (fun i=>(0.999:ℝ)≤x i)
  let a := ∑ i∈U,w i*x i
  let gm := ∑ i∈L,w i*g (x i)
  let gp := ∑ i∈U,w i*g (x i)
  let del := ∑ i∈L,w i*(fs (x i)-g (x i))
  let total := ∑ i,w i*fs (x i)
  have split (v : I→ℝ) : (∑ i∈L,w i*v i)+(∑ i∈U,w i*v i)=WAvg w v := by
    simpa [L,U,not_lt,WAvg] using
      sum_filter_add_sum_filter_not (s:=univ) (p:=fun i=>x i<0.999) (f:=fun i=>w i*v i)
  have pointL (i : I) (hi : i∈L) := LO (hx i) (mem_filter.mp hi).2
  have pointU (i : I) (hu : i∈U) := HI (hx i) (mem_filter.mp hu).2
  have gs (i : I) : 0≤g (x i) := sqrt_nonneg _
  have hs (i : I) : 0≤h (x i) := by
    rw [FranklV22ShiftLateScalar.h_eq_bin]
    exact binEntropy_nonneg (hx i).1 (hx i).2
  have gM0 : 0≤gm := sum_nonneg (fun i _=>mul_nonneg (hw i) (gs i))
  have gP0 : 0≤gp := sum_nonneg (fun i _=>mul_nonneg (hw i) (gs i))
  have t0 : 0≤total := by
    unfold total fs
    exact sum_nonneg (fun i _=>mul_nonneg (hw i)
      (mul_nonneg (by positivity) (by rw [f_eq]; exact sqrt_nonneg _)))
  have Aeq : a=aAbove w x 0.999 := by
    unfold a aAbove WAvg U
    rw [sum_filter]
    simp_rw [mul_ite,mul_zero]
  have Gpeq : gp=gAbove w x 0.999 := by
    unfold gp gAbove WAvg U
    rw [sum_filter]
    simp_rw [mul_ite,mul_zero]
  have Gmeq : gm=gBelow w x 0.999 := by
    unfold gm gBelow WAvg L
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases B : 0.999≤x i
    · simp [B,not_lt.mpr B]
    · simp [B,lt_of_not_ge B]
  have a0 : 0≤a := sum_nonneg (fun i _=>mul_nonneg (hw i) (hx i).1)
  have A := hold_gate_denominator w x 0.999 hw hW hx
  rw [←Aeq,←Gmeq] at A
  have hF : total≤gm+del+0.707*gp := by
    have Fd : del=(∑ i∈L,w i*fs (x i))-gm := by
      unfold del gm
      simp_rw [mul_sub,sum_sub_distrib]
    have B : (∑ i∈U,w i*fs (x i))≤0.707*gp := by
      unfold gp
      rw [mul_sum]
      exact sum_le_sum (fun i hi=>by
        simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (pointU i hi) (hw i))
    have J := split (fun i=>fs (x i))
    change _ = total at J
    linarith only [Fd,B,J]
  have hD1 : del≤0.110*gm := by
    unfold del gm
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (pointL i hi).1 (hw i)
  have hD2 : del≤(0.18*(0.09/0.6112))*a := by
    have B := sum_le_sum (f:=fun i=>w i*(fs (x i)-g (x i))) (s:=L)
      (fun i hi=>mul_le_mul_of_nonneg_left (pointL i hi).2.1 (hw i))
    simp_rw [mul_left_comm (w _) 0.18, ←mul_sum,mul_sub,mul_left_comm (w _) (0.09/0.6112),
      sum_sub_distrib] at B
    have C := split x
    have E := split (fun i=>h (x i))
    have G : 0≤∑ i∈U,w i*h (x i) := sum_nonneg (fun i _=>mul_nonneg (hw i) (hs i))
    have T := mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤(0.09/0.6112))
    change (∑ i∈L,w i*x i)+a=WAvg w x at C
    have LD : (∑ i∈L,w i*fs (x i))-(∑ i∈L,w i*g (x i))=del := by
      unfold del
      simp_rw [mul_sub,sum_sub_distrib]
    have LX : (∑ i∈L,(0.09/0.6112:ℝ)*(w i*x i))=(0.09/0.6112)*(∑ i∈L,w i*x i) := by rw [mul_sum]
    rw [LD,LX] at B
    norm_num [div_eq_mul_inv] at B T ⊢
    linarith only [B,T,C,E,G,he]
  have hL : 0.35*(0.6112-a)+6.6*del≤gm := by
    have B := sum_le_sum (s:=L) (fun i hi=>mul_le_mul_of_nonneg_left (pointL i hi).2.2 (hw i))
    simp_rw [mul_add,sum_add_distrib,mul_left_comm (w _) 0.35,mul_left_comm (w _) 6.6,←mul_sum] at B
    have X := split x
    change (∑ i∈L,w i*x i)+a=WAvg w x at X
    change 0.35*(∑ i∈L,w i*x i)+6.6*del≤gm at B
    linarith only [B,X,hm]
  have SM := first_tier_scalar a gm gp del total ⟨a0,A.1⟩ gM0 gP0 t0 hF hD1 hD2 hL A.2
  have PS : gp^2+gm^2/(1-a)≤actualWeightedOptimizer w x tr := by
    rw [Aeq,Gpeq,Gmeq]
    exact original_weighted_gate w x tr hw hW hx 0.999
  have PO : (gm+gp)^2≤actualWeightedOptimizer w x tr := by
    have H := original_weighted_gate w x tr hw hW hx 0
    simp only [gAbove,gBelow,aAbove,WAvg,fun i=>(hx i).1,if_true,mul_zero,sum_const_zero,
      zero_pow (by decide : (2:ℕ)≠0),zero_div,add_zero] at H
    have E := split (fun i=>g (x i))
    change gm+gp=∑ i,w i*g (x i) at E
    rwa [E]
  have SO := SM.trans (max_le PO PS)
  have q0 : 0<sqrt (0.192:ℝ) := sqrt_pos.2 (by norm_num)
  have SQ : (∑ i,w i*f (x i))=sqrt (0.192:ℝ)*total := by
    unfold total
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold fs
    field_simp [q0.ne']
  have D := actual_debit_upper w x hw hx
  rw [SQ,mul_pow,sq_sqrt (by norm_num : (0:ℝ)≤0.192)] at D
  exact D.trans (mul_le_mul_of_nonneg_left SO (by norm_num))

end FranklV22YZExteriorFirstTier192
#print axioms FranklV22YZExteriorFirstTier192.first_tier_scalar
#print axioms FranklV22YZExteriorFirstTier192.actual_first_tier_debit_of_pointwise
