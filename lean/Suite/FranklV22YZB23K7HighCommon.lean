import Suite.FranklV22YZB23K7LowCompact
import Suite.FranklV22YZLateAtomBox
namespace FranklV22YZB23K7HighCommon
open Real Set
open FranklV22YZB23K6CommonBranch (common g root)
open FranklV22YZB20ActualCommon
open FranklV22YZB20Monotone (cutoff_antitone common_upper_formula common_lower_formula)
open FranklV22YZB20ExactContact (contact_le_actual_cutoff)
open FranklV22YZB20CommonHinge (kfun_bitEntropy)
open FranklV22YZB20UpperCrossing (upperCrossing actual_upper_crossing)
open FranklV22ShiftActualMinorant (K_concave)
open FranklV22ShiftKernelJensen (kfun)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZLateS30RawAccount (originalK)
open FranklV22YZB18LiteralIdentity (dh)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateAtomBox (A0_antitone_closed)

theorem kfun_eq {x : ℝ} (X : 0<x) : kfun originalK (x*x)=x^2*g x := by
  rw [kfun_bitEntropy,←pow_two]
  unfold g A0
  field_simp [X.ne']
  <;> ring

theorem actual_high_common {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700)
    (QX : q≤x) (X1 : x≤1) :
    common q x =
      if sourceS^2*g q≤x^2*g x then root q x else
        (x^2*g x+sourceS^2*g q)/(sourceS*x) := by
  have S : sourceS∈Icc (0.6112:ℝ) 0.640 := by norm_num [sourceS]
  have S0 : 0<sourceS := by norm_num [sourceS]
  have Q0 : q∈Icc (0.629:ℝ) 0.800 := ⟨Q.1,by linarith [Q.2]⟩
  have SQ : sourceS≤q := by norm_num [sourceS]; linarith [Q.1]
  have QQ : q∈Ioc (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have XP := QQ.1.trans_le QX
  have XX : x∈Ioc (0:ℝ) 1 := ⟨XP,X1⟩
  have Q2 : q^2∈Icc (0:ℝ) 1 := ⟨sq_nonneg _,pow_le_one₀ QQ.1.le QQ.2⟩
  obtain ⟨TP,TM,TE,TL,TF⟩ := actual_common_root_parameters S Q0 SQ
  have K := original_common_k_range.1
  have Dh := original_hinge_price_range.1.le
  have B := actual_upper_crossing K TP Q2 TF
  have Bm := actual_upper_crossing K TM Q2 (TL.le.trans TF)
  have GQ : 0<g q := by
    change 0<sourceS*√(g q) at TP
    exact sqrt_pos.mp (pos_of_mul_pos_right TP S0.le)
  have TP2 : (tplus sourceS q)^2=sourceS^2*g q := by
    change (sourceS*√(g q))^2=_
    rw [mul_pow,sq_sqrt GQ.le]
  have FX := kfun_eq XP
  have HQ : q≤upperCrossing originalK (tplus sourceS q) :=
    contact_le_actual_cutoff ⟨QQ.1.le,QQ.2⟩ (by simpa only [pow_two] using TF)
  have Cut : x≤upperCrossing originalK (tplus sourceS q) ↔ sourceS^2*g q≤x^2*g x := by
    constructor
    · intro L
      have C := (K_concave originalK).convex_ge ((tplus sourceS q)^2)
      rw [convex_iff_ordConnected] at C
      have A : q*q∈{y∈Icc (0:ℝ) 1 | (tplus sourceS q)^2≤kfun originalK y} :=
        ⟨by simpa only [pow_two] using Q2,by simpa only [pow_two] using TF⟩
      have DB : (upperCrossing originalK (tplus sourceS q))^2≤1 := pow_le_one₀ B.pos.le B.upper.le
      have E : (upperCrossing originalK (tplus sourceS q))*(upperCrossing originalK (tplus sourceS q))∈
          {y∈Icc (0:ℝ) 1 | (tplus sourceS q)^2≤kfun originalK y} :=
        ⟨⟨mul_nonneg B.pos.le B.pos.le,by simpa only [pow_two] using DB⟩,B.value.ge⟩
      have M := (C.out A E ⟨mul_self_le_mul_self QQ.1.le QX,mul_self_le_mul_self XP.le L⟩).2
      rwa [TP2,FX] at M
    · intro H
      exact contact_le_actual_cutoff ⟨XP.le,X1⟩ (by simpa only [TP2,FX] using H)
  by_cases H : sourceS^2*g q≤x^2*g x
  · rw [if_pos H]
    have HX := Cut.mpr H
    have HY := HX.trans (cutoff_antitone TL.le B)
    have GX : 0≤g x := by
      apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos XP)
      exact (mul_nonneg (sq_nonneg _) GQ.le).trans H
    have XG : g x≤g q := by
      unfold g
      exact sub_le_sub_right (A0_antitone_closed
        ⟨sq_pos_of_pos QQ.1,pow_le_one₀ QQ.1.le QQ.2⟩
        ⟨sq_pos_of_pos XP,pow_le_one₀ XP.le X1⟩
        ((sq_le_sq₀ QQ.1.le XP.le).mpr QX)) _
    have Y := sqrt_le_sqrt XG
    have N : (0.18:ℝ)*√(g x)≤tplus sourceS q := by
      change (0.18:ℝ)*√(g x)≤sourceS*√(g q)
      exact (mul_le_mul_of_nonneg_left Y (by norm_num)).trans
        (mul_le_mul_of_nonneg_right (by norm_num [sourceS]) (sqrt_nonneg _))
    have D : (tplus sourceS q-tminus sourceS q)*(tplus sourceS q+tminus sourceS q)=dh*0.09 := by
      nlinarith only [TE]
    have E : 2*(tplus sourceS q-tminus sourceS q)*(x*√(g x))≤dh*x := by
      apply le_of_mul_le_mul_right _ (add_pos TP TM)
      have T : 2*(tplus sourceS q-tminus sourceS q)*(x*√(g x))*(tplus sourceS q+tminus sourceS q)=
          dh*x*(0.18*√(g x)) := by linear_combination (2*x*√(g x))*D
      rw [T]
      exact mul_le_mul_of_nonneg_left (N.trans (le_add_of_nonneg_right TM.le)) (mul_nonneg Dh XP.le)
    have R : √(kfun originalK (x*x))=x*√(g x) := by rw [FX,sqrt_mul (sq_nonneg _),sqrt_sq XP.le]
    unfold common commonKernel
    rw [common_lower_formula HX HY,R,min_eq_left (sub_nonneg.mpr E),add_zero]
    change (2*(sourceS*√(g q))*(x*√(g x)))/(sourceS*x)=root q x
    unfold root
    field_simp [S0.ne',XP.ne']
    <;> ring
  · rw [if_neg H]
    have L : upperCrossing originalK (tplus sourceS q)<x := lt_of_not_ge (fun U=>H (Cut.mp U))
    unfold common commonKernel
    rw [common_upper_formula TP.le TM.le TE Dh B Bm ⟨XP.le,X1⟩ (by linarith [Q.1]) L,FX,TP2]
end FranklV22YZB23K7HighCommon
#print axioms FranklV22YZB23K7HighCommon.actual_high_common
