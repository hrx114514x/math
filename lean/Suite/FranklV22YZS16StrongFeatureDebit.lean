import Suite.FranklV22YZAffineDiagonalTail
import Suite.FranklV22YZActualExteriorDebit
import Suite.FranklV22YZFeatureTransfer
import Suite.FranklV22YZAdaptiveSecondTier
import Suite.FranklV22YZS12WeightedSourceGate
namespace FranklV22YZS16StrongFeatureDebit
open Real Set Finset
set_option maxHeartbeats 800000 in
theorem scalar_first_low_class (a U V delta F : ℝ)
    (ha : a∈Icc (0:ℝ) 1) (hU : 0≤U) (hV : 0≤V) (hF0 : 0≤F)
    (hf : F≤U+delta+0.704*V) (hD1 : delta≤0.054*U) (hD2 : delta≤(0.638*0.081)*a)
    (hL : 0.588*(0.6112-a)+10.25*delta≤U) (hDen : a=1→U=0) :
    F^2≤max ((U+V)^2) (V^2+U^2/(1-a)) := by
  by_cases H : delta≤0.296*V
  · exact (pow_le_pow_left₀ hF0 (by linarith only [hf,H]) 2).trans (le_max_left _ _)
  have d0 : 0<delta := lt_of_le_of_lt (by positivity : 0≤(0.296:ℝ)*V) (lt_of_not_ge H)
  have a0 : 0<a := by nlinarith only [ha.1,d0,hD2]
  have U0 : 0<U := by linarith only [hD1,d0]
  have a1 : a<1 := lt_of_le_of_ne ha.2 (fun q=>U0.ne' (hDen q))
  have VU : V≤(0.054/0.296)*U := by linarith only [lt_of_not_ge H,hD1]
  refine le_trans ?_ (le_max_right _ _)
  by_cases hA : 0.268≤a
  · have K : 0≤(0.054/0.296)*U-V := sub_nonneg.mpr VU
    have L : 0≤2*1.054*0.704*U-(1-0.704^2)*((0.054/0.296)*U+V) := by
      linarith only [VU,hU]
    have O : (1.054*U+0.704*V)^2≤V^2+U^2/0.732 := by
      have T := mul_nonneg K L
      ring_nf at T ⊢
      nlinarith only [T,sq_nonneg U]
    have R : U^2/0.732≤U^2/(1-a) :=
      div_le_div_of_nonneg_left (sq_nonneg U) (sub_pos.mpr a1) (by linarith only [hA])
    exact (pow_le_pow_left₀ hF0 (by linarith only [hf,hD1]) 2).trans (O.trans (add_le_add_left R _))
  · let z := delta/a
    let q := sqrt (1-a)
    have z0 : 0≤z := div_nonneg d0.le a0.le
    have zr : z≤0.638*0.081 := (div_le_iff₀ a0).2 hD2
    have zd : z*a=delta := div_mul_cancel₀ _ a0.ne'
    have q0 : 0<q := sqrt_pos.2 (sub_pos.mpr a1)
    have q2 : q^2=1-a := sq_sqrt (sub_nonneg.mpr a1.le)
    have qL : q≤1-a/2 := by
      apply sqrt_le_iff.mpr
      constructor <;> nlinarith only [ha.1,ha.2,sq_nonneg (a/2)]
    have Den : q*(1+q)≤2-1.5*a := by linarith only [q2,qL]
    have C0 : 0≤(2-1.5*a)/0.296-10.25*a := by
      ring_nf
      linarith only [lt_of_not_ge hA]
    have A : (z/0.296)*(2-1.5*a)≤0.588*(0.6112-a)+10.25*a*z := by
      have M := mul_le_mul_of_nonneg_left zr C0
      have R : ((2-1.5*a)/0.296-10.25*a)*(0.638*0.081)≤0.588*(0.6112-a) := by
        ring_nf
        linarith only [lt_of_not_ge hA,a0.le]
      have W := M.trans R
      ring_nf at W ⊢
      linarith only [W]
    have B : (z/0.296)*(q*(1+q))≤U := by
      have T := mul_le_mul_of_nonneg_left Den (div_nonneg z0 (by norm_num : (0:ℝ)≤0.296))
      exact (T.trans A).trans (by rw [show 10.25*a*z=10.25*(z*a) by ring,zd]; exact hL)
    have Q : (z/0.296*a)*q≤U*(1-q) := by
      apply le_of_mul_le_mul_right _ (by linarith only [q0] : 0<1+q)
      calc
        _ = ((z/0.296)*(q*(1+q)))*a := by ring
        _ ≤ U*a := mul_le_mul_of_nonneg_right B a0.le
        _ = U*(1-q^2) := by rw [q2]; ring
        _ = _ := by ring
    have FV : F≤U+z/0.296*a := by
      have L : V≤delta/0.296 := (le_div_iff₀ (by norm_num)).2 (by simpa only [mul_comm] using (lt_of_not_ge H).le)
      calc
        _ ≤ U+delta+0.704*V := hf
        _ ≤ U+delta+0.704*(delta/0.296) := add_le_add_left (mul_le_mul_of_nonneg_left L (by norm_num)) _
        _ = _ := by rw [←zd]; ring
    have RF : F≤U/q := by
      apply (le_div_iff₀ q0).2
      have B := mul_le_mul_of_nonneg_right FV q0.le
      linarith only [B,Q]
    exact (pow_le_pow_left₀ hF0 RF 2).trans (by rw [div_pow,q2]; linarith only [sq_nonneg V])
#print axioms scalar_first_low_class
end FranklV22YZS16StrongFeatureDebit
namespace FranklV22YZS16StrongFeatureDebit
open Real Set Finset FranklV22YZFeatureTransfer FranklV22ShiftEntropyConcave FranklV22ShiftRatEntropy
open FranklV22ShiftRatLog

def chiUpper (r : ℚ) : ℚ := Hhi (0.91*r)/0.91-Hlo r+r*upper 0.91

theorem chiUpper_sound (r : ℚ) (r0 : 0≤r) (ha : valid (0.91*r)) (hb : valid r) :
    chi (r:ℝ)≤(chiUpper r:ℝ) := by
  have A := (bounded_h _ ha).2
  have B := (bounded_h _ hb).1
  rw [FranklV22ShiftLateScalar.h_eq_bin] at A B
  have L := (directed_log (0.91:ℚ) (by norm_num) (by decide +kernel)).2
  have M := mul_le_mul_of_nonneg_right L (Rat.cast_nonneg.mpr r0)
  unfold chiUpper chi
  push_cast at A B M ⊢
  norm_num [div_eq_mul_inv] at A B M ⊢
  linarith only [A,B,M]

theorem chi_source_monotone : MonotoneOn chi (Set.Icc (0:ℝ) 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
  · have C : Continuous chi := by unfold chi; fun_prop
    exact C.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (chi_derivative hx.1 hx.2).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(chi_derivative hx.1 hx.2).deriv]
    unfold dchi
    apply sub_nonneg.mpr
    apply log_le_log (sub_pos.mpr hx.2)
    linarith only [hx.1]
theorem chi_zero : chi 0=0 := by norm_num [chi]
theorem chi_small_05 : chi 0.05≤0.158*0.05 := by
  have H := chiUpper_sound 0.05 (by norm_num) (by native_decide) (by native_decide)
  have B : (chiUpper (0.05:ℚ):ℝ)≤0.158*0.05 := by
    have Q : (chiUpper (0.05:ℚ):ℝ)≤((0.158*0.05:ℚ):ℝ) :=
      Rat.cast_le.mpr (show chiUpper (0.05:ℚ)≤0.158*0.05 by native_decide)
    norm_num at Q ⊢
    exact Q
  have V : chi (0.05:ℝ)≤(chiUpper (0.05:ℚ):ℝ) := by
    simpa only [show ((0.05:ℚ):ℝ)=0.05 by norm_num] using H
  exact V.trans B
theorem chi_one : chi 1≤0.239 := by
  have H := chiUpper_sound 1 (by norm_num) (by native_decide) (by native_decide)
  have B : (chiUpper (1:ℚ):ℝ)≤0.239 := by
    have Q : (chiUpper (1:ℚ):ℝ)≤((0.239:ℚ):ℝ) :=
      Rat.cast_le.mpr (show chiUpper (1:ℚ)≤0.239 by native_decide)
    norm_num at Q ⊢
    exact Q
  push_cast at H
  exact H.trans B

theorem chi_chord_from_zero (r x c : ℝ) (hr : r∈Set.Ioc (0:ℝ) 1)
    (hx : x∈Set.Icc (0:ℝ) r) (hC : chi r≤c*r) : chi x≤c*x := by
  have U : x/r≤1 := (div_le_one hr.1).2 hx.2
  have V : 0≤x/r := div_nonneg hx.1 hr.1.le
  have R : r∈Set.Icc (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
  have A := chi_convex.2 R (show (0:ℝ)∈Set.Icc 0 1 by norm_num)
    V (sub_nonneg.mpr U) (show x/r+(1-x/r)=1 by ring)
  change chi (x/r*r+(1-x/r)*0)≤x/r*chi r+(1-x/r)*chi 0 at A
  simp only [chi_zero,mul_zero,add_zero,div_mul_cancel₀ _ hr.1.ne'] at A
  refine A.trans ((mul_le_mul_of_nonneg_left hC V).trans_eq ?_)
  calc
    x/r*(c*r)=c*(x/r*r) := by ring
    _=c*x := by rw [div_mul_cancel₀ _ hr.1.ne']
#print axioms chi_chord_from_zero
end FranklV22YZS16StrongFeatureDebit
namespace FranklV22YZS16StrongFeatureDebit
open Real Set Finset FranklV22YZClosedRateCell FranklV22YZAdaptiveSecondTier
open FranklV22YZBreakpoints FranklV22ShiftEntropyConcave FranklV22YZExteriorGram
open FranklV22ShiftRatLog FranklV22ShiftRatEntropy FranklV22YZFeatureTransfer

noncomputable def fs (x : ℝ) := (1/sqrt 0.213)*f x
def fcap : ℚ := 2.166756950088

private theorem fs_factor_cap : (1/sqrt (0.213:ℝ))≤(fcap:ℝ) := by
  apply (div_le_iff₀ (sqrt_pos.2 (by norm_num))).2
  have T : (1/(fcap:ℝ))≤sqrt 0.213 :=
    (le_sqrt (by norm_num [fcap]) (by norm_num)).2 (by norm_num [fcap])
  exact (by simpa only [mul_comm] using (div_le_iff₀ (by norm_num [fcap] : (0:ℝ)<(fcap:ℝ))).1 T)

def certLo (l r : ℚ) : Bool :=
  let X := makeCell l r
  let F := fcap*(r*X.nhi)
  decide (X.Valid ∧ F≤1.054*X.glo ∧ valid (0.91*r) ∧ F≤X.glo+0.638*(0.158*l-chiUpper r)
    ∧ 10.25*F+0.588*r≤11.25*X.glo)
def certHi (l r : ℚ) : Bool :=
  let X := makeCell l r
  decide (X.Valid ∧ fcap*(r*X.nhi)≤0.704*X.glo)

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
    fs x-g x≤0.054*g x ∧ fs x-g x≤0.638*(0.158*x-chi x) ∧
      0.588*x+10.25*(fs x-g x)≤g x := by
  obtain ⟨H,A,VC,B,D⟩ := of_decide_eq_true C
  obtain ⟨F,G,J⟩ := site_box_bound l r x H hx
  have X : ((fcap*(r*(makeCell l r).nhi):ℚ):ℝ)≤((1.054*(makeCell l r).glo:ℚ):ℝ) := Rat.cast_le.mpr A
  have Y : ((fcap*(r*(makeCell l r).nhi):ℚ):ℝ)≤
      (((makeCell l r).glo+0.638*(0.158*l-chiUpper r):ℚ):ℝ) := Rat.cast_le.mpr B
  have Z : ((10.25*(fcap*(r*(makeCell l r).nhi))+0.588*r:ℚ):ℝ)≤
      ((11.25*(makeCell l r).glo:ℚ):ℝ) := Rat.cast_le.mpr D
  push_cast at F X Y Z
  have H0 : 0≤r := H.1.trans H.2.1.le
  have h0 : 0≤(l:ℝ) := Rat.cast_nonneg.mpr H.1
  have hr : (r:ℝ)≤1 := by exact_mod_cast H.2.2.1
  have Jχ := (chi_source_monotone ⟨h0.trans hx.1,hx.2.trans hr⟩ ⟨Rat.cast_nonneg.mpr H0,hr⟩ hx.2).trans
    (chiUpper_sound r H0 VC H.2.2.2.2.1)
  exact ⟨by linarith only [F,G,X],by linarith only [F,G,Jχ,Y,hx.1],by linarith only [F,G,Z,hx.2]⟩

theorem certHi_sound (l r : ℚ) (C : certHi l r=true) (x : ℝ)
    (hx : x∈Icc (l:ℝ) (r:ℝ)) : fs x≤0.704*g x := by
  obtain ⟨H,A⟩ := of_decide_eq_true C
  obtain ⟨F,G,J⟩ := site_box_bound l r x H hx
  have X : ((fcap*(r*(makeCell l r).nhi):ℚ):ℝ)≤((0.704*(makeCell l r).glo:ℚ):ℝ) := Rat.cast_le.mpr A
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
    fs x-g x≤0.054*g x ∧ fs x-g x≤0.638*(0.158*x-chi x) ∧
      0.588*x+10.25*(fs x-g x)≤g x := by
  rcases eq_or_lt_of_le hx.1 with E|X
  · rw [←E]
    norm_num [fs,g,f_eq,D,h,chi_zero]
  have x1 : x≤1 := hx.2.trans (by norm_num)
  have Xsq : x^2≤0.0025 := by
    have T := pow_le_pow_left₀ X.le hx.2 2
    norm_num at T ⊢
    exact T
  have A : (5.5:ℝ)≤-log 0.0025 := by
    rw [show (0.0025:ℝ)=(20^2)⁻¹ by norm_num,log_inv,log_pow,neg_neg]
    linarith only [log20_lower]
  have L := h_lower_small 5.5 0.0025 (x^2) (sq_pos_of_pos X) Xsq (by norm_num) A
  have G : (1/sqrt (0.213:ℝ))*x≤g x := by
    unfold g
    apply le_sqrt_of_sq_le
    rw [mul_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ)≤0.213),one_pow]
    nlinarith only [L,sq_nonneg x]
  have F : f x≤x := by
    rw [f_eq]
    exact (sqrt_le_sqrt (D_le_sq x X x1)).trans_eq (sqrt_sq X.le)
  have r0 : 0≤1/sqrt (0.213:ℝ) := by positivity
  have FD := (mul_le_mul_of_nonneg_left F r0).trans G
  change fs x≤g x at FD
  have C : x≤g x := by
    unfold g
    apply le_sqrt_of_sq_le
    linarith only [L,sq_nonneg x]
  have Gn : 0≤g x := sqrt_nonneg _
  have Z : chi x≤0.158*x := chi_chord_from_zero 0.05 x 0.158 (by norm_num) hx chi_small_05
  exact ⟨by linarith only [FD,Gn],by linarith only [FD,Z],by linarith only [FD,C,X.le]⟩

theorem first_high_tail (x : ℝ) (hx : x∈Icc (0.9999:ℝ) 1) : fs x≤0.704*g x := by
  have D := diag_very_high x hx
  have T : f x≤sqrt (7/80:ℝ)*g x := by
    rw [f_eq]
    unfold g
    rw [←sqrt_mul (by norm_num : (0:ℝ)≤7/80),pow_two]
    exact sqrt_le_sqrt D
  have N : (1/sqrt (0.213:ℝ))*sqrt (7/80)≤0.704 := by
    rw [one_div,inv_mul_eq_div]
    apply (div_le_iff₀ (sqrt_pos.2 (by norm_num))).2
    rw [show (0.704:ℝ)*sqrt 0.213=sqrt ((0.704:ℝ)^2*0.213) by
      rw [sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : (0:ℝ)≤0.704)]]
    exact sqrt_le_sqrt (by norm_num)
  unfold fs
  have Q := mul_le_mul_of_nonneg_left T (by positivity : 0≤1/sqrt (0.213:ℝ))
  rw [←mul_assoc] at Q
  exact Q.trans (mul_le_mul_of_nonneg_right N (sqrt_nonneg _))

theorem first_all_pointwise_lo (lo : intervalCheck certLo 22 0.05 0.998=true) (x : ℝ)
    (hx : x∈Icc (0:ℝ) 1) (X : x<0.998) :
    fs x-g x≤0.054*g x ∧ fs x-g x≤0.638*(0.158*x-chi x) ∧
      0.588*x+10.25*(fs x-g x)≤g x := by
  by_cases h : x≤0.05
  · exact first_low_tail x ⟨hx.1,h⟩
  · exact intervalCheck_sound certLo _ certLo_sound 22 0.05 0.998 lo x
      (by push_cast; exact ⟨(le_of_not_ge h),X.le⟩)
theorem first_all_pointwise_hi (hi : intervalCheck certHi 22 0.998 0.9999=true) (x : ℝ)
    (hx : x∈Icc (0:ℝ) 1) (X : 0.998≤x) : fs x≤0.704*g x := by
  by_cases h : x≤0.9999
  · exact intervalCheck_sound certHi _ certHi_sound 22 0.998 0.9999 hi x (by push_cast; exact ⟨X,h⟩)
  · exact first_high_tail x ⟨le_of_not_ge h,hx.2⟩
#print axioms first_all_pointwise_lo
#print axioms first_all_pointwise_hi

open FranklV22YZS12GateOptimizer FranklV22YZActualSecondPlane FranklV22YZActualExteriorDebit
open scoped BigOperators
set_option maxHeartbeats 2000000 in
theorem first_debit_from_checked_cells {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (lo : intervalCheck certLo 22 0.05 0.998=true) (hi : intervalCheck certHi 22 0.998 0.9999=true)
    (w x : I→ℝ) (tr : I→C) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (hx : ∀ i,x i∈Icc (0:ℝ) 1) (hm : 0.6112≤WAvg w x)
    (hFeature : 0.158*WAvg w x≤WAvg w (fun i=>chi (x i))) :
    debit w x≤0.213*actualWeightedOptimizer w x tr := by
  classical
  let L := univ.filter (fun i=>x i<0.998)
  let U := univ.filter (fun i=>(0.998:ℝ)≤x i)
  let a := ∑ i∈U,w i*x i
  let gm := ∑ i∈L,w i*g (x i)
  let gp := ∑ i∈U,w i*g (x i)
  let del := ∑ i∈L,w i*(fs (x i)-g (x i))
  let total := ∑ i,w i*fs (x i)
  have split (v : I→ℝ) : (∑ i∈L,w i*v i)+(∑ i∈U,w i*v i)=WAvg w v := by
    simpa [L,U,not_lt,WAvg] using
      sum_filter_add_sum_filter_not (s:=univ) (p:=fun i=>x i<0.998) (f:=fun i=>w i*v i)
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
  have Aeq : a=aAbove w x 0.998 := by
    unfold a aAbove WAvg U
    rw [sum_filter]
    simp_rw [mul_ite,mul_zero]
  have Gpeq : gp=gAbove w x 0.998 := by
    unfold gp gAbove WAvg U
    rw [sum_filter]
    simp_rw [mul_ite,mul_zero]
  have Gmeq : gm=gBelow w x 0.998 := by
    unfold gm gBelow WAvg L
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases B : 0.998≤x i
    · simp [B,not_lt.mpr B]
    · simp [B,lt_of_not_ge B]
  have a0 : 0≤a := sum_nonneg (fun i _=>mul_nonneg (hw i) (hx i).1)
  have A := hold_gate_denominator w x 0.998 hw hW hx
  rw [←Aeq,←Gmeq] at A
  have hF : total≤gm+del+0.704*gp := by
    have Fd : del=(∑ i∈L,w i*fs (x i))-gm := by
      unfold del gm
      simp_rw [mul_sub,sum_sub_distrib]
    have B : (∑ i∈U,w i*fs (x i))≤0.704*gp := by
      unfold gp
      rw [mul_sum]
      exact sum_le_sum (fun i hi=>by
        simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (pointU i hi) (hw i))
    have J := split (fun i=>fs (x i))
    change _ = total at J
    linarith only [Fd,B,J]
  have hD1 : del≤0.054*gm := by
    unfold del gm
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (pointL i hi).1 (hw i)
  have hD2 : del≤(0.638*0.081)*a := by
    have B := sum_le_sum (f:=fun i=>w i*(fs (x i)-g (x i))) (s:=L)
      (fun i hi=>mul_le_mul_of_nonneg_left (pointL i hi).2.1 (hw i))
    simp_rw [mul_left_comm (w _) 0.638, ←mul_sum,mul_sub,mul_left_comm (w _) 0.158,
      sum_sub_distrib] at B
    have C := split x
    have E := split (fun i=>chi (x i))
    have Aχ (i : I) : chi (x i)≤0.239*x i := chi_chord_from_zero 1 (x i) 0.239
      (by norm_num) (hx i) (by simpa only [mul_one] using chi_one)
    have G : (∑ i∈U,w i*chi (x i))≤0.239*a := by
      unfold a
      rw [mul_sum]
      exact sum_le_sum (fun i _=>by simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (Aχ i) (hw i))
    change (∑ i∈L,w i*x i)+a=WAvg w x at C
    have LD : (∑ i∈L,w i*fs (x i))-(∑ i∈L,w i*g (x i))=del := by
      unfold del
      simp_rw [mul_sub,sum_sub_distrib]
    have LX : (∑ i∈L,(0.158:ℝ)*(w i*x i))=0.158*(∑ i∈L,w i*x i) := by rw [mul_sum]
    rw [LD,LX] at B
    linarith only [B,C,E,G,hFeature]
  have hL : 0.588*(0.6112-a)+10.25*del≤gm := by
    have B := sum_le_sum (s:=L) (fun i hi=>mul_le_mul_of_nonneg_left (pointL i hi).2.2 (hw i))
    simp_rw [mul_add,sum_add_distrib,mul_left_comm (w _) 0.588,mul_left_comm (w _) 10.25,←mul_sum] at B
    have X := split x
    change (∑ i∈L,w i*x i)+a=WAvg w x at X
    change 0.588*(∑ i∈L,w i*x i)+10.25*del≤gm at B
    linarith only [B,X,hm]
  have SM := scalar_first_low_class a gm gp del total ⟨a0,A.1⟩ gM0 gP0 t0 hF hD1 hD2 hL A.2
  have PS : gp^2+gm^2/(1-a)≤actualWeightedOptimizer w x tr := by
    rw [Aeq,Gpeq,Gmeq]
    exact original_weighted_gate w x tr hw hW hx 0.998
  have PO : (gm+gp)^2≤actualWeightedOptimizer w x tr := by
    have H := original_weighted_gate w x tr hw hW hx 0
    simp only [gAbove,gBelow,aAbove,WAvg,fun i=>(hx i).1,if_true,mul_zero,sum_const_zero,
      zero_pow (by decide : (2:ℕ)≠0),zero_div,add_zero] at H
    have E := split (fun i=>g (x i))
    change gm+gp=∑ i,w i*g (x i) at E
    rwa [E]
  have SO := SM.trans (max_le PO PS)
  have q0 : 0<sqrt (0.213:ℝ) := sqrt_pos.2 (by norm_num)
  have SQ : (∑ i,w i*f (x i))=sqrt (0.213:ℝ)*total := by
    unfold total
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold fs
    field_simp [q0.ne']
  have D := actual_debit_upper w x hw hx
  rw [SQ,mul_pow,sq_sqrt (by norm_num : (0:ℝ)≤0.213)] at D
  exact D.trans (mul_le_mul_of_nonneg_left SO (by norm_num))
#print axioms first_debit_from_checked_cells

set_option maxHeartbeats 0 in
theorem first_low_cells_ok : intervalCheck certLo 22 0.05 0.998=true := by native_decide
set_option maxHeartbeats 0 in
theorem first_high_cells_ok : intervalCheck certHi 22 0.998 0.9999=true := by native_decide
#print axioms first_low_cells_ok
#print axioms first_high_cells_ok

theorem actual_feature_tier_strong_debit {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (tr : I→C) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (hx : ∀ i,x i∈Icc (0:ℝ) 1) (hm : 0.6112≤WAvg w x)
    (hFeature : 0.158*WAvg w x≤WAvg w (fun i=>chi (x i))) :
    debit w x≤0.213*actualWeightedOptimizer w x tr :=
  first_debit_from_checked_cells first_low_cells_ok first_high_cells_ok w x tr hw hW hx hm hFeature
#print axioms actual_feature_tier_strong_debit
end FranklV22YZS16StrongFeatureDebit
