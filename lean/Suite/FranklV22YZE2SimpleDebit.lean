import Suite.FranklV22YZAdaptiveSecondTier
import Suite.FranklV22YZAffineDiagonalTail
import Suite.FranklV22YZActualExteriorDebit
import Suite.FranklV22YZS12WeightedSourceGate
namespace FranklV22YZE2SimpleDebit
open Real Set Finset
set_option maxHeartbeats 800000 in
theorem scalar_first_low_class (a U V delta F : ℝ)
    (ha : a∈Icc (0:ℝ) 1) (hU : 0≤U) (hV : 0≤V) (hF0 : 0≤F)
    (hf : F≤U+delta+0.733*V) (hD1 : delta≤0.042*U) (hD2 : delta≤(0.1257*(0.295/0.6112))*a)
    (hL : 0.765*(0.6112-a)+9.5*delta≤U) (hDen : a=1→U=0) :
    F^2≤max ((U+V)^2) (V^2+U^2/(1-a)) := by
  by_cases H : delta≤0.267*V
  · exact (pow_le_pow_left₀ hF0 (by linarith only [hf,H]) 2).trans (le_max_left _ _)
  have d0 : 0<delta := lt_of_le_of_lt (by positivity : 0≤(0.267:ℝ)*V) (lt_of_not_ge H)
  have a0 : 0<a := by nlinarith only [ha.1,d0,hD2]
  have U0 : 0<U := by linarith only [hD1,d0]
  have a1 : a<1 := lt_of_le_of_ne ha.2 (fun q=>U0.ne' (hDen q))
  have VU : V≤(0.042/0.267)*U := by linarith only [lt_of_not_ge H,hD1]
  refine le_trans ?_ (le_max_right _ _)
  by_cases hA : 0.240≤a
  · have K : 0≤(0.042/0.267)*U-V := sub_nonneg.mpr VU
    have L : 0≤2*1.042*0.733*U-(1-0.733^2)*((0.042/0.267)*U+V) := by
      linarith only [VU,hU]
    have O : (1.042*U+0.733*V)^2≤V^2+U^2/0.760 := by
      have T := mul_nonneg K L
      ring_nf at T ⊢
      nlinarith only [T,sq_nonneg U]
    have R : U^2/0.760≤U^2/(1-a) :=
      div_le_div_of_nonneg_left (sq_nonneg U) (sub_pos.mpr a1) (by linarith only [hA])
    exact (pow_le_pow_left₀ hF0 (by linarith only [hf,hD1]) 2).trans (O.trans (add_le_add_left R _))
  · let z := delta/a
    let q := sqrt (1-a)
    have z0 : 0≤z := div_nonneg d0.le a0.le
    have zr : z≤0.1257*(0.295/0.6112) := (div_le_iff₀ a0).2 hD2
    have zd : z*a=delta := div_mul_cancel₀ _ a0.ne'
    have q0 : 0<q := sqrt_pos.2 (sub_pos.mpr a1)
    have q2 : q^2=1-a := sq_sqrt (sub_nonneg.mpr a1.le)
    have qL : q≤1-a/2 := by
      apply sqrt_le_iff.mpr
      constructor <;> nlinarith only [ha.1,ha.2,sq_nonneg (a/2)]
    have Den : q*(1+q)≤2-1.5*a := by linarith only [q2,qL]
    have C0 : 0≤(2-1.5*a)/0.267-9.5*a := by
      ring_nf
      linarith only [lt_of_not_ge hA]
    have A : (z/0.267)*(2-1.5*a)≤0.765*(0.6112-a)+9.5*a*z := by
      have M := mul_le_mul_of_nonneg_left zr C0
      have R : ((2-1.5*a)/0.267-9.5*a)*(0.1257*(0.295/0.6112))≤0.765*(0.6112-a) := by
        ring_nf
        linarith only [lt_of_not_ge hA,a0.le]
      have W := M.trans R
      ring_nf at W ⊢
      linarith only [W]
    have B : (z/0.267)*(q*(1+q))≤U := by
      have T := mul_le_mul_of_nonneg_left Den (div_nonneg z0 (by norm_num : (0:ℝ)≤0.267))
      exact (T.trans A).trans (by rw [show 9.5*a*z=9.5*(z*a) by ring,zd]; exact hL)
    have Q : (z/0.267*a)*q≤U*(1-q) := by
      apply le_of_mul_le_mul_right _ (by linarith only [q0] : 0<1+q)
      calc
        _ = ((z/0.267)*(q*(1+q)))*a := by ring
        _ ≤ U*a := mul_le_mul_of_nonneg_right B a0.le
        _ = U*(1-q^2) := by rw [q2]; ring
        _ = _ := by ring
    have FV : F≤U+z/0.267*a := by
      have L : V≤delta/0.267 := (le_div_iff₀ (by norm_num)).2 (by simpa only [mul_comm] using (lt_of_not_ge H).le)
      calc
        _ ≤ U+delta+0.733*V := hf
        _ ≤ U+delta+0.733*(delta/0.267) := add_le_add_left (mul_le_mul_of_nonneg_left L (by norm_num)) _
        _ = _ := by rw [←zd]; ring
    have RF : F≤U/q := by
      apply (le_div_iff₀ q0).2
      have B := mul_le_mul_of_nonneg_right FV q0.le
      linarith only [B,Q]
    exact (pow_le_pow_left₀ hF0 RF 2).trans (by rw [div_pow,q2]; linarith only [sq_nonneg V])
#print axioms scalar_first_low_class
end FranklV22YZE2SimpleDebit

namespace FranklV22YZE2SimpleDebit
open Real Set Finset FranklV22YZClosedRateCell FranklV22YZAdaptiveSecondTier
open FranklV22YZBreakpoints FranklV22ShiftEntropyConcave FranklV22YZExteriorGram
open FranklV22ShiftRatLog FranklV22ShiftRatEntropy

noncomputable def fs (x : ℝ) := (1/sqrt 0.2177)*f x
def fcap : ℚ := 2.143239898446

private theorem fs_factor_cap : (1/sqrt (0.2177:ℝ))≤(fcap:ℝ) := by
  apply (div_le_iff₀ (sqrt_pos.2 (by norm_num))).2
  have T : (1/(fcap:ℝ))≤sqrt 0.2177 :=
    (le_sqrt (by norm_num [fcap]) (by norm_num)).2 (by norm_num [fcap])
  exact (by simpa only [mul_comm] using (div_le_iff₀ (by norm_num [fcap] : (0:ℝ)<(fcap:ℝ))).1 T)

def certLo (l r : ℚ) : Bool :=
  let X := makeCell l r
  let F := fcap*(r*X.nhi)
  decide (X.Valid ∧ F≤1.042*X.glo ∧ F≤X.glo+0.1257*(hlo l r-(0.295/0.6112)*r)
    ∧ 9.5*F+0.765*r≤10.5*X.glo)
def certHi (l r : ℚ) : Bool :=
  let X := makeCell l r
  decide (X.Valid ∧ fcap*(r*X.nhi)≤0.733*X.glo)

private theorem site_box_bound (l r : ℚ) (x : ℝ) (H : (makeCell l r).Valid)
    (hx : x∈Icc (l:ℝ) (r:ℝ)) :
    fs x≤((fcap*(r*(makeCell l r).nhi):ℚ):ℝ) ∧
    ((makeCell l r).glo:ℝ)≤g x ∧ (hlo l r:ℝ)≤h x := by
  have A := actual_cell_enclosure (makeCell l r) H x hx.1 hx.2
  have F0 : 0≤f x := by rw [f_eq]; exact sqrt_nonneg _
  constructor
  · have Q := mul_le_mul fs_factor_cap A.2.1.2 F0 (by norm_num [fcap] : (0:ℝ)≤(fcap:ℝ))
    push_cast at Q ⊢
    exact Q
  · exact ⟨A.2.2.1.1,A.1.1⟩
theorem certLo_sound (l r : ℚ) (C : certLo l r=true) (x : ℝ)
    (hx : x∈Icc (l:ℝ) (r:ℝ)) :
    fs x-g x≤0.042*g x ∧ fs x-g x≤0.1257*(h x-(0.295/0.6112)*x) ∧
      0.765*x+9.5*(fs x-g x)≤g x := by
  obtain ⟨H,A,B,D⟩ := of_decide_eq_true C
  obtain ⟨F,G,J⟩ := site_box_bound l r x H hx
  have X : ((fcap*(r*(makeCell l r).nhi):ℚ):ℝ)≤((1.042*(makeCell l r).glo:ℚ):ℝ) := Rat.cast_le.mpr A
  have Y : ((fcap*(r*(makeCell l r).nhi):ℚ):ℝ)≤
      (((makeCell l r).glo+0.1257*(hlo l r-(0.295/0.6112)*r):ℚ):ℝ) := Rat.cast_le.mpr B
  have Z : ((9.5*(fcap*(r*(makeCell l r).nhi))+0.765*r:ℚ):ℝ)≤
      ((10.5*(makeCell l r).glo:ℚ):ℝ) := Rat.cast_le.mpr D
  push_cast at F X Y Z
  norm_num [div_eq_mul_inv] at Y ⊢
  exact ⟨by linarith only [F,G,X],by linarith only [F,G,J,Y,hx.2],by linarith only [F,G,Z,hx.2]⟩

theorem certHi_sound (l r : ℚ) (C : certHi l r=true) (x : ℝ)
    (hx : x∈Icc (l:ℝ) (r:ℝ)) : fs x≤0.733*g x := by
  obtain ⟨H,A⟩ := of_decide_eq_true C
  obtain ⟨F,G,J⟩ := site_box_bound l r x H hx
  have X : ((fcap*(r*(makeCell l r).nhi):ℚ):ℝ)≤((0.733*(makeCell l r).glo:ℚ):ℝ) := Rat.cast_le.mpr A
  push_cast at F X
  linarith only [F,G,X]

def intervalCheck (test : ℚ→ℚ→Bool) : Nat→ℚ→ℚ→Bool
  | 0,l,r => test l r
  | n+1,l,r => if test l r then true else intervalCheck test n l ((l+r)/2) && intervalCheck test n ((l+r)/2) r
theorem intervalCheck_sound (test : ℚ→ℚ→Bool) (Q : ℝ→Prop)
    (h : ∀ l r,test l r=true→∀ x∈Icc (l:ℝ) (r:ℝ),Q x)
    (n : ℕ) (l r : ℚ) (C : intervalCheck test n l r=true) (x : ℝ)
    (hx : x∈Icc (l:ℝ) (r:ℝ)) : Q x := by
  induction n generalizing l r with
  | zero => exact h l r C x hx
  | succ n ih =>
    rw [intervalCheck] at C
    split at C
    · rename_i C'
      exact h l r C' x hx
    · rw [Bool.and_eq_true] at C
      by_cases XII : x≤(((l+r)/2:ℚ):ℝ)
      · exact ih _ _ C.1 ⟨hx.1,XII⟩
      · exact ih _ _ C.2 ⟨(le_of_not_ge XII),hx.2⟩
#print axioms certLo_sound
#print axioms certHi_sound

open FranklV22YZAffineDiagonalTail
private theorem log20_lower : (2.75:ℝ)≤log 20 := by
  have A := (directed_log 20 (by norm_num) (by decide +kernel)).1
  have B : (((2.75:ℚ):ℝ))≤(lower 20:ℝ) :=
    Rat.cast_le.mpr (by decide +kernel : (2.75:ℚ)≤lower 20)
  norm_num at A B ⊢
  exact B.trans A

theorem first_low_tail (x : ℝ) (hx : x∈Icc (0:ℝ) 0.05) :
    fs x-g x≤0.042*g x ∧ fs x-g x≤0.1257*(h x-(0.295/0.6112)*x) ∧
      0.765*x+9.5*(fs x-g x)≤g x := by
  rcases eq_or_lt_of_le hx.1 with E|X
  · rw [←E]
    norm_num [fs,g,f_eq,D,h]
  have x1 : x≤1 := hx.2.trans (by norm_num)
  have Xsq : x^2≤0.0025 := by
    have T := pow_le_pow_left₀ X.le hx.2 2
    norm_num at T ⊢
    exact T
  have A : (5.5:ℝ)≤-log 0.0025 := by
    rw [show (0.0025:ℝ)=(20^2)⁻¹ by norm_num,log_inv,log_pow,neg_neg]
    linarith only [log20_lower]
  have B : (2.75:ℝ)≤-log 0.05 := by
    rw [show (0.05:ℝ)=(20:ℝ)⁻¹ by norm_num,log_inv,neg_neg]
    exact log20_lower
  have L := h_lower_small 5.5 0.0025 (x^2) (sq_pos_of_pos X) Xsq (by norm_num) A
  have H := h_lower_small 2.75 0.05 x X hx.2 (by norm_num) B
  have G : (1/sqrt (0.2177:ℝ))*x≤g x := by
    unfold g
    apply le_sqrt_of_sq_le
    rw [mul_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ)≤0.2177),one_pow]
    nlinarith only [L,sq_nonneg x]
  have F : f x≤x := by
    rw [f_eq]
    exact (sqrt_le_sqrt (D_le_sq x X x1)).trans_eq (sqrt_sq X.le)
  have r0 : 0≤1/sqrt (0.2177:ℝ) := by positivity
  have FD := (mul_le_mul_of_nonneg_left F r0).trans G
  change fs x≤g x at FD
  have C : x≤g x := by
    unfold g
    apply le_sqrt_of_sq_le
    linarith only [L,sq_nonneg x]
  have Gn : 0≤g x := sqrt_nonneg _
  have Z : (0.295/0.6112:ℝ)*x≤h x := by
    have T : (0.295/0.6112:ℝ)≤2.75 := by norm_num
    exact (mul_le_mul_of_nonneg_right T X.le).trans H
  exact ⟨by linarith only [FD,Gn],by linarith only [FD,Z],by linarith only [FD,C,X.le]⟩

theorem first_high_tail (x : ℝ) (hx : x∈Icc (0.9999:ℝ) 1) : fs x≤0.733*g x := by
  have D := diag_very_high x hx
  have T : f x≤sqrt (7/80:ℝ)*g x := by
    rw [f_eq]
    unfold g
    rw [←sqrt_mul (by norm_num : (0:ℝ)≤7/80),pow_two]
    exact sqrt_le_sqrt D
  have N : (1/sqrt (0.2177:ℝ))*sqrt (7/80)≤0.733 := by
    rw [one_div,inv_mul_eq_div]
    apply (div_le_iff₀ (sqrt_pos.2 (by norm_num))).2
    rw [show (0.733:ℝ)*sqrt 0.2177=sqrt ((0.733:ℝ)^2*0.2177) by
      rw [sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : (0:ℝ)≤0.733)]]
    exact sqrt_le_sqrt (by norm_num)
  unfold fs
  have Q := mul_le_mul_of_nonneg_left T (by positivity : 0≤1/sqrt (0.2177:ℝ))
  rw [←mul_assoc] at Q
  exact Q.trans (mul_le_mul_of_nonneg_right N (sqrt_nonneg _))

theorem first_all_pointwise_lo (lo : intervalCheck certLo 22 0.05 0.996=true) (x : ℝ)
    (hx : x∈Icc (0:ℝ) 1) (X : x<0.996) :
    fs x-g x≤0.042*g x ∧ fs x-g x≤0.1257*(h x-(0.295/0.6112)*x) ∧
      0.765*x+9.5*(fs x-g x)≤g x := by
  by_cases h : x≤0.05
  · exact first_low_tail x ⟨hx.1,h⟩
  · exact intervalCheck_sound certLo _ certLo_sound 22 0.05 0.996 lo x
      (by push_cast; exact ⟨(le_of_not_ge h),X.le⟩)
theorem first_all_pointwise_hi (hi : intervalCheck certHi 22 0.996 0.9999=true) (x : ℝ)
    (hx : x∈Icc (0:ℝ) 1) (X : 0.996≤x) : fs x≤0.733*g x := by
  by_cases h : x≤0.9999
  · exact intervalCheck_sound certHi _ certHi_sound 22 0.996 0.9999 hi x (by push_cast; exact ⟨X,h⟩)
  · exact first_high_tail x ⟨le_of_not_ge h,hx.2⟩
#print axioms first_all_pointwise_lo
#print axioms first_all_pointwise_hi


open FranklV22YZS12GateOptimizer FranklV22YZActualSecondPlane FranklV22YZActualExteriorDebit
open scoped BigOperators
set_option maxHeartbeats 2000000 in
theorem first_debit_from_checked_cells {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (lo : intervalCheck certLo 22 0.05 0.996=true) (hi : intervalCheck certHi 22 0.996 0.9999=true)
    (w x : I→ℝ) (tr : I→C) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (hx : ∀ i,x i∈Icc (0:ℝ) 1) (hm : 0.6112≤WAvg w x)
    (he : WAvg w (fun i=>h (x i))≤0.295) :
    debit w x≤0.2177*actualWeightedOptimizer w x tr := by
  classical
  let L := univ.filter (fun i=>x i<0.996)
  let U := univ.filter (fun i=>(0.996:ℝ)≤x i)
  let a := ∑ i∈U,w i*x i
  let gm := ∑ i∈L,w i*g (x i)
  let gp := ∑ i∈U,w i*g (x i)
  let del := ∑ i∈L,w i*(fs (x i)-g (x i))
  let total := ∑ i,w i*fs (x i)
  have split (v : I→ℝ) : (∑ i∈L,w i*v i)+(∑ i∈U,w i*v i)=WAvg w v := by
    simpa [L,U,not_lt,WAvg] using
      sum_filter_add_sum_filter_not (s:=univ) (p:=fun i=>x i<0.996) (f:=fun i=>w i*v i)
  have pointL (i : I) (hi : i∈L) := first_all_pointwise_lo lo (x i) (hx i) (mem_filter.mp hi).2
  have pointU (i : I) (hu : i∈U) := first_all_pointwise_hi hi (x i) (hx i) (mem_filter.mp hu).2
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
  have Aeq : a=aAbove w x 0.996 := by
    unfold a aAbove WAvg U
    rw [sum_filter]
    simp_rw [mul_ite,mul_zero]
  have Gpeq : gp=gAbove w x 0.996 := by
    unfold gp gAbove WAvg U
    rw [sum_filter]
    simp_rw [mul_ite,mul_zero]
  have Gmeq : gm=gBelow w x 0.996 := by
    unfold gm gBelow WAvg L
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases B : 0.996≤x i
    · simp [B,not_lt.mpr B]
    · simp [B,lt_of_not_ge B]
  have a0 : 0≤a := sum_nonneg (fun i _=>mul_nonneg (hw i) (hx i).1)
  have A := hold_gate_denominator w x 0.996 hw hW hx
  rw [←Aeq,←Gmeq] at A
  have hF : total≤gm+del+0.733*gp := by
    have Fd : del=(∑ i∈L,w i*fs (x i))-gm := by
      unfold del gm
      simp_rw [mul_sub,sum_sub_distrib]
    have B : (∑ i∈U,w i*fs (x i))≤0.733*gp := by
      unfold gp
      rw [mul_sum]
      exact sum_le_sum (fun i hi=>by
        simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (pointU i hi) (hw i))
    have J := split (fun i=>fs (x i))
    change _ = total at J
    linarith only [Fd,B,J]
  have hD1 : del≤0.042*gm := by
    unfold del gm
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (pointL i hi).1 (hw i)
  have hD2 : del≤(0.1257*(0.295/0.6112))*a := by
    have B := sum_le_sum (f:=fun i=>w i*(fs (x i)-g (x i))) (s:=L)
      (fun i hi=>mul_le_mul_of_nonneg_left (pointL i hi).2.1 (hw i))
    simp_rw [mul_left_comm (w _) 0.1257, ←mul_sum,mul_sub,mul_left_comm (w _) (0.295/0.6112),
      sum_sub_distrib] at B
    have C := split x
    have E := split (fun i=>h (x i))
    have G : 0≤∑ i∈U,w i*h (x i) := sum_nonneg (fun i _=>mul_nonneg (hw i) (hs i))
    have T := mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤(0.295/0.6112))
    change (∑ i∈L,w i*x i)+a=WAvg w x at C
    have LD : (∑ i∈L,w i*fs (x i))-(∑ i∈L,w i*g (x i))=del := by
      unfold del
      simp_rw [mul_sub,sum_sub_distrib]
    have LX : (∑ i∈L,(0.295/0.6112:ℝ)*(w i*x i))=(0.295/0.6112)*(∑ i∈L,w i*x i) := by rw [mul_sum]
    rw [LD,LX] at B
    norm_num [div_eq_mul_inv] at B T ⊢
    linarith only [B,T,C,E,G,he]
  have hL : 0.765*(0.6112-a)+9.5*del≤gm := by
    have B := sum_le_sum (s:=L) (fun i hi=>mul_le_mul_of_nonneg_left (pointL i hi).2.2 (hw i))
    simp_rw [mul_add,sum_add_distrib,mul_left_comm (w _) 0.765,mul_left_comm (w _) 9.5,←mul_sum] at B
    have X := split x
    change (∑ i∈L,w i*x i)+a=WAvg w x at X
    change 0.765*(∑ i∈L,w i*x i)+9.5*del≤gm at B
    linarith only [B,X,hm]
  have SM := scalar_first_low_class a gm gp del total ⟨a0,A.1⟩ gM0 gP0 t0 hF hD1 hD2 hL A.2
  have PS : gp^2+gm^2/(1-a)≤actualWeightedOptimizer w x tr := by
    rw [Aeq,Gpeq,Gmeq]
    exact original_weighted_gate w x tr hw hW hx 0.996
  have PO : (gm+gp)^2≤actualWeightedOptimizer w x tr := by
    have H := original_weighted_gate w x tr hw hW hx 0
    simp only [gAbove,gBelow,aAbove,WAvg,fun i=>(hx i).1,if_true,mul_zero,sum_const_zero,
      zero_pow (by decide : (2:ℕ)≠0),zero_div,add_zero] at H
    have E := split (fun i=>g (x i))
    change gm+gp=∑ i,w i*g (x i) at E
    rwa [E]
  have SO := SM.trans (max_le PO PS)
  have q0 : 0<sqrt (0.2177:ℝ) := sqrt_pos.2 (by norm_num)
  have SQ : (∑ i,w i*f (x i))=sqrt (0.2177:ℝ)*total := by
    unfold total
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold fs
    field_simp [q0.ne']
  have D := actual_debit_upper w x hw hx
  rw [SQ,mul_pow,sq_sqrt (by norm_num : (0:ℝ)≤0.2177)] at D
  exact D.trans (mul_le_mul_of_nonneg_left SO (by norm_num))
#print axioms first_debit_from_checked_cells

set_option maxHeartbeats 0 in
theorem first_low_cells_ok : intervalCheck certLo 22 0.05 0.996=true := by native_decide
set_option maxHeartbeats 0 in
theorem first_high_cells_ok : intervalCheck certHi 22 0.996 0.9999=true := by native_decide
#print axioms first_low_cells_ok
#print axioms first_high_cells_ok

theorem actual_second_tier_relaxed_debit {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (tr : I→C) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (hx : ∀ i,x i∈Icc (0:ℝ) 1) (hm : 0.6112≤WAvg w x)
    (he : WAvg w (fun i=>h (x i))≤0.295) :
    debit w x≤0.2177*actualWeightedOptimizer w x tr :=
  first_debit_from_checked_cells first_low_cells_ok first_high_cells_ok w x tr hw hW hx hm he
#print axioms actual_second_tier_relaxed_debit
end FranklV22YZE2SimpleDebit
