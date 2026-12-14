import Suite.FranklV22YZE2SimpleDebit
import Suite.FranklV22YZS12GateUpper
namespace FranklV22YZS7HighMass
open FranklV22YZAdaptiveSecondTier FranklV22YZClosedRateCell FranklV22YZE2SimpleDebit
def om : ℚ := 0.21576*(1-1/(80^2:ℚ))
def diagBand (c l r : ℚ) : Bool :=
  let X := makeCell l r
  decide (X.Valid ∧ ((2.154:ℚ)*(r*X.nhi))≤c*X.glo)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem exact_low : intervalCheck (diagBand 1.065) 24 0.05 0.993=true := by native_decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem exact_high : intervalCheck (diagBand 0.80) 24 0.993 0.9999=true := by native_decide
#print axioms exact_low
#print axioms exact_high
end FranklV22YZS7HighMass
namespace FranklV22YZS7HighMass
open Real Set Finset FranklV22YZAdaptiveSecondTier FranklV22YZClosedRateCell FranklV22YZE2SimpleDebit
open FranklV22YZBreakpoints FranklV22ShiftEntropyConcave FranklV22YZExteriorGram
open FranklV22YZAffineDiagonalTail FranklV22ShiftRatLog
noncomputable def os (x : ℝ) := (1/sqrt (om:ℝ))*f x
private theorem factor_cap : (1/sqrt (om:ℝ))≤(2.154:ℝ) := by
  have T : (1/(2.154:ℝ))≤sqrt (om:ℝ) :=
    (le_sqrt (by norm_num) (by norm_num [om])).2 (by norm_num [om])
  apply (div_le_iff₀ (sqrt_pos.2 (by norm_num [om]))).2
  simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0:ℝ)<2.154)).1 T

theorem diagBand_sound (c l r : ℚ) (hc : diagBand c l r=true) (hc0 : 0≤c) (x : ℝ)
    (hx : x∈Icc (l:ℝ) (r:ℝ)) : os x≤(c:ℝ)*g x := by
  obtain ⟨H,C⟩ := of_decide_eq_true hc
  have A := actual_cell_enclosure (makeCell l r) H x hx.1 hx.2
  have F0 : 0≤f x := by rw [f_eq]; exact sqrt_nonneg _
  have S := mul_le_mul factor_cap A.2.1.2 F0 (by norm_num : (0:ℝ)≤2.154)
  have V : (((2.154:ℚ)*(r*(makeCell l r).nhi):ℚ):ℝ)≤((c*(makeCell l r).glo:ℚ):ℝ) := Rat.cast_le.mpr C
  push_cast at V S
  exact S.trans (V.trans (mul_le_mul_of_nonneg_left A.2.2.1.1 (Rat.cast_nonneg.mpr hc0)))

theorem actual_high_band (x : ℝ) (hx : x ∈ Icc (0.993:ℝ) 1) :
    os x≤0.80*g x := by
  by_cases X : x≤0.9999
  · exact intervalCheck_sound (diagBand 0.80) (fun x => os x≤0.80*g x) (fun l r C x h => by
      have T := diagBand_sound 0.80 l r C (by norm_num) x h
      norm_num at T ⊢
      exact T) 24 0.993 0.9999 exact_high x (by push_cast; exact ⟨hx.1,X⟩)
  · have H := diag_very_high x ⟨(le_of_not_ge X),hx.2⟩
    have A : f x≤sqrt (7/80:ℝ)*g x := by
      rw [f_eq]
      unfold g
      rw [←sqrt_mul (by norm_num : (0:ℝ)≤7/80),pow_two]
      exact sqrt_le_sqrt H
    have B : (2.154:ℝ)*sqrt (7/80:ℝ)≤0.80 := by
      have Q : sqrt (7/80:ℝ)≤0.80/2.154 :=
        sqrt_le_iff.mpr (by norm_num)
      nlinarith only [Q]
    unfold os
    calc
      _ ≤ 2.154*(sqrt (7/80:ℝ)*g x) := mul_le_mul factor_cap A (by rw [f_eq]; positivity) (by norm_num)
      _ = (2.154*sqrt (7/80:ℝ))*g x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right B (sqrt_nonneg _)

private theorem weak_log20 : (2.75:ℝ)≤log 20 := by
  have A := (directed_log 20 (by norm_num) (by decide +kernel)).1
  have B : (((2.75:ℚ):ℝ))≤(lower 20:ℝ) := Rat.cast_le.mpr (by decide +kernel : (2.75:ℚ)≤lower 20)
  norm_num at A B ⊢
  exact B.trans A
theorem actual_low_band (x : ℝ) (hx : x ∈ Icc (0:ℝ) 0.993) :
    os x≤1.065*g x := by
  by_cases X : 0.05≤x
  · exact intervalCheck_sound (diagBand 1.065) (fun x => os x≤1.065*g x) (fun l r C x h => by
      have T := diagBand_sound 1.065 l r C (by norm_num) x h
      norm_num at T ⊢
      exact T) 24 0.05 0.993 exact_low x (by push_cast; exact ⟨X,hx.2⟩)
  · rcases eq_or_lt_of_le hx.1 with E|Z
    · rw [←E]; norm_num [os,g,f_eq,D,h]
    have x1 : x≤1 := hx.2.trans (by norm_num)
    have Xsq : x^2≤0.0025 := by
      have T := pow_le_pow_left₀ Z.le (le_of_not_ge X) 2
      norm_num at T ⊢
      exact T
    have A : (5.5:ℝ)≤-log 0.0025 := by
      rw [show (0.0025:ℝ)=(20^2)⁻¹ by norm_num,log_inv,log_pow,neg_neg]
      linarith only [weak_log20]
    have H := h_lower_small 5.5 0.0025 (x^2) (sq_pos_of_pos Z) Xsq (by norm_num) A
    have B : 2.154*x≤g x := by
      unfold g
      apply le_sqrt_of_sq_le
      nlinarith only [H,sq_nonneg x]
    have F : f x≤x := by
      rw [f_eq]
      exact (sqrt_le_sqrt (D_le_sq x Z x1)).trans_eq (sqrt_sq Z.le)
    unfold os
    exact (mul_le_mul factor_cap F (by rw [f_eq]; positivity) (by norm_num)).trans
      (B.trans (le_mul_of_one_le_left (sqrt_nonneg _) (by norm_num)))
#print axioms actual_high_band
#print axioms actual_low_band
end FranklV22YZS7HighMass

namespace FranklV22YZS7HighMass
theorem actual_high_mass_dual (a U V F : ℝ)
    (ha : 0.4≤a) (ha' : a≤1) (hU : 0≤U) (hV : 0≤V)
    (hF : 0≤F) (h : F≤1.065*U+0.80*V) (hOne : a=1→U=0) :
    F^2 ≤ max ((U+V)^2) (V^2+U^2/(1-a)) := by
  by_cases H : F≤U+V
  · exact (pow_le_pow_left₀ hF H 2).trans (le_max_left _ _)
  have J : V≤0.325*U := by linarith only [h,lt_of_not_ge H]
  have U0 : 0<U := by linarith only [hU,hV,h,lt_of_not_ge H]
  have A₁ : a<1 := lt_of_le_of_ne ha' (fun x => U0.ne' (hOne x))
  have P : (1.065*U+0.80*V)^2≤V^2+U^2/0.6 := by
    have L : 0≤2*1.065*0.80*U-(1-0.80^2)*(0.325*U+V) := by
      linarith only [J,hU]
    have M := mul_nonneg (sub_nonneg.2 J) L
    ring_nf at M ⊢
    nlinarith only [M,sq_nonneg U]
  have Q : U^2/(0.6:ℝ)≤U^2/(1-a) := div_le_div_of_nonneg_left (sq_nonneg U) (sub_pos.2 A₁) (by linarith only [ha])
  exact (pow_le_pow_left₀ hF h 2).trans (P.trans ((add_le_add_left Q (V^2)).trans (le_max_right _ _)))
#print axioms actual_high_mass_dual
end FranklV22YZS7HighMass
namespace FranklV22YZS7HighMass
open Real Set Finset FranklV22YZActualExteriorDebit FranklV22YZActualSecondPlane
open FranklV22YZS12GateOptimizer FranklV22YZS12GateUpper FranklV22YZClosedRateCell
open FranklV22YZBreakpoints FranklV22ShiftEntropyConcave
theorem actual_s7_high_tail_mass_debit {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (tr : I→C) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (hx : ∀ i,x i∈Icc (0:ℝ) 1) (ha : 0.4≤aAbove w x 0.993) :
    debit w x≤(om:ℝ)*actualWeightedOptimizer w x tr := by
  classical
  let L := univ.filter (fun i=>x i<0.993)
  let U := univ.filter (fun i=>(0.993:ℝ)≤x i)
  let a := ∑ i∈U,w i*x i
  let gm := ∑ i∈L,w i*g (x i)
  let gp := ∑ i∈U,w i*g (x i)
  let total := ∑ i,w i*os (x i)
  have split (v : I→ℝ) : (∑ i∈L,w i*v i)+(∑ i∈U,w i*v i)=WAvg w v := by
    simpa [L,U,not_lt,WAvg] using
      sum_filter_add_sum_filter_not (s:=univ) (p:=fun i=>x i<0.993) (f:=fun i=>w i*v i)
  have pointL (i : I) (hi : i∈L) := actual_low_band (x i)
    ⟨(hx i).1, (mem_filter.mp hi).2.le⟩
  have pointU (i : I) (hu : i∈U) := actual_high_band (x i) ⟨(mem_filter.mp hu).2,(hx i).2⟩
  have gs (i : I) : 0≤g (x i) := sqrt_nonneg _
  have gM0 : 0≤gm := sum_nonneg (fun i _=>mul_nonneg (hw i) (gs i))
  have gP0 : 0≤gp := sum_nonneg (fun i _=>mul_nonneg (hw i) (gs i))
  have t0 : 0≤total := by
    unfold total os
    exact sum_nonneg (fun i _=>mul_nonneg (hw i)
      (mul_nonneg (by positivity) (by rw [f_eq]; exact sqrt_nonneg _)))
  have Aeq : a=aAbove w x 0.993 := by
    unfold a aAbove WAvg U
    rw [sum_filter]
    simp_rw [mul_ite,mul_zero]
  have Gpeq : gp=gAbove w x 0.993 := by
    unfold gp gAbove WAvg U
    rw [sum_filter]
    simp_rw [mul_ite,mul_zero]
  have Gmeq : gm=gBelow w x 0.993 := by
    unfold gm gBelow WAvg L
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases B : 0.993≤x i
    · simp [B,not_lt.mpr B]
    · simp [B,lt_of_not_ge B]
  have a0 : 0≤a := sum_nonneg (fun i _=>mul_nonneg (hw i) (hx i).1)
  have A := hold_gate_denominator w x 0.993 hw hW hx
  rw [←Aeq,←Gmeq] at A
  have hF : total≤1.065*gm+0.80*gp := by
    have B : (∑ i∈U,w i*os (x i))≤0.80*gp := by
      unfold gp
      rw [mul_sum]
      exact sum_le_sum (fun i hi=>by
        simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (pointU i hi) (hw i))
    have B₂ : (∑ i∈L,w i*os (x i))≤1.065*gm := by
      unfold gm
      rw [mul_sum]
      exact sum_le_sum (fun i hi=>by
        simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (pointL i hi) (hw i))
    have J := split (fun i=>os (x i))
    change _ = total at J
    linarith only [B,B₂,J]
  rw [←Aeq] at ha
  have SM := actual_high_mass_dual a gm gp total ha A.1 gM0 gP0 t0 hF A.2
  have PS : gp^2+gm^2/(1-a)≤actualWeightedOptimizer w x tr := by
    rw [Aeq,Gpeq,Gmeq]
    exact original_weighted_gate w x tr hw hW hx 0.993
  have PO : (gm+gp)^2≤actualWeightedOptimizer w x tr := by
    have H := original_weighted_gate w x tr hw hW hx 0
    simp only [gAbove,gBelow,aAbove,WAvg,fun i=>(hx i).1,if_true,mul_zero,sum_const_zero,
      zero_pow (by decide : (2:ℕ)≠0),zero_div,add_zero] at H
    have E := split (fun i=>g (x i))
    change gm+gp=∑ i,w i*g (x i) at E
    rwa [E]
  have SO := SM.trans (max_le PO PS)
  have q0 : 0<sqrt ((om:ℝ):ℝ) := sqrt_pos.2 (by norm_num [om])
  have SQ : (∑ i,w i*f (x i))=sqrt ((om:ℝ):ℝ)*total := by
    unfold total
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold os
    field_simp [q0.ne']
  have D := actual_debit_upper w x hw hx
  rw [SQ,mul_pow,sq_sqrt (by norm_num [om] : (0:ℝ)≤(om:ℝ))] at D
  exact D.trans (mul_le_mul_of_nonneg_left SO (by norm_num [om]))

#print axioms actual_s7_high_tail_mass_debit
end FranklV22YZS7HighMass
