import Suite.FranklV22YZLateFirstOuterConfig
import Suite.FranklV22YZLateOuterSmallTail
import Suite.FranklV22YZLateOuterTailRoot
import Suite.FranklV22YZLateOuterPairBoxes
import Suite.FranklV22YZLateAtomBox

namespace FranklV22YZLateAllowance136TailReal
open Real Set
open FranklV22YZIntervals
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (sourceΓ bitEntropy_eq_bin)
open FranklV22YZLateFirstOuterConfig
open FranklV22YZLateOuterNumerator (physicalOffset)
open FranklV22YZLateOuterSmallTail
open FranklV22YZLateOuterTailRoot
open FranklV22YZLateOuterPairBoxes (atomicSite twoAtoms)
open FranklV22YZLateTwoRootPrice
open FranklV22YZLateAtomBox (A0_antitone_closed)
open FranklV22YZLateTwoRootRaw (Bk)
open FranklV10MaskedCurvature (entropySlope)

noncomputable def cutoff : ℝ := 1/512
private theorem cutoff0 : 0<cutoff := by norm_num [cutoff]
private theorem cutoff1 : cutoff<1 := by norm_num [cutoff]
private theorem cutoff_log : log cutoff= -9*log 2 := by
  rw [show cutoff=((2:ℝ)^9)⁻¹ by norm_num [cutoff],log_inv,log_pow]
  norm_num

private theorem cutoff_entropySlope_large : (0.6:ℝ)≤entropySlope (cutoff*cutoff) := by
  have P : 0<cutoff*cutoff := mul_pos cutoff0 cutoff0
  have J : 0<1-cutoff*cutoff := by norm_num [cutoff]
  have E : entropySlope (cutoff*cutoff)=log ((1-cutoff*cutoff)/(cutoff*cutoff)) := by
    rw [log_div J.ne' P.ne']; rfl
  rw [E]
  have A : (2:ℝ)≤(1-cutoff*cutoff)/(cutoff*cutoff) := by norm_num [cutoff]
  exact (by linarith [log_two_gt_d9] : (0.6:ℝ)≤log 2).trans (log_le_log (by norm_num) A)

private theorem cutoff_Bk_small (k : ℝ) (K : 0≤k) : Bk k (cutoff*cutoff)<0.001 := by
  have P : cutoff*cutoff∈Ioo (0:ℝ) 1 := by norm_num [cutoff]
  have H := entropy_cap P
  unfold cap at H
  rw [log_mul cutoff0.ne' cutoff0.ne',cutoff_log] at H
  have Z : log (2:ℝ)<0.694 := by linarith [log_two_lt_d9]
  have K' := mul_nonneg K (mul_nonneg cutoff0.le cutoff0.le)
  unfold Bk
  norm_num [cutoff] at H K' ⊢
  linarith only [H,K',Z]

private theorem cutoff_coord_large : (6.2:ℝ)<A0 cutoff := by
  have S : 0≤ -(1-cutoff)*log (1-cutoff) := by
    have A : 0<1-cutoff := by norm_num [cutoff]
    have B : 1-cutoff<1 := by norm_num [cutoff]
    exact mul_nonneg (by linarith [log_neg A B] : 0≤-log (1-cutoff)) A.le |>.trans_eq (by ring)
  unfold A0
  rw [bitEntropy_eq_bin,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold negMulLog
  rw [cutoff_log]
  apply (lt_div_iff₀ cutoff0).2
  norm_num [cutoff] at S ⊢
  linarith only [S,log_two_gt_d9]

theorem original_outer_136_tail_affine_bound {α β k δ m τ η extra q x y w : ℝ}
    (αL : 1≤α) (αU : α≤1.001) (βL : 1.88≤β) (βU : β≤1.9)
    (k0 : 0≤k) (kU : k≤0.5) (δ0 : 0≤δ) (δU : δ≤0.254)
    (Mlo : 0.622≤m) (Mhi : m≤0.625) (Tlo : 0.548≤τ) (Thi : τ≤0.592)
    (Hlo : 0.002≤η) (Hhi : η≤0.006)
    (X : x∈Ioo (0:ℝ) 1) (xd : x≤cutoff)
    (Y : y∈Ioc (0:ℝ) 1) (Q : q∈Ioc (0:ℝ) 1) (qy : q≤y)
    (Ylo : 0.85≤y) (W : w∈Icc (0:ℝ) 1) (fit : w*A0 x+(1-w)*A0 y=A0 q)
    (A1 : A0 (0.622:ℝ)≤1.1) (A2 : A0 ((0.622:ℝ)^2)≤1.8) :
    sourceΓ*(k-τ^2)-extra-η+atomicSite α sourceΓ m k τ δ β η y+1.4*(A0 q-A0 y)≤
      twoAtoms α sourceΓ m k τ δ β η extra x y w := by
  let γ := sourceΓ
  let Vx := twoBranch (x/m) (A0 (x*x)-k) τ 0.09 δ m
  let Vy := twoBranch (y/m) (A0 (y*y)-k) τ 0.09 δ m
  let fy := atomicSite α γ m k τ δ β η y
  change γ*(k-τ^2)-extra-η+fy+1.4*(A0 q-A0 y)≤_
  have y0 := Y.1
  have G : γ=0.2224 := by norm_num [γ,sourceΓ,FranklV22YZEarlyRawTransfer.sourceS]
  have m0 : 0<m := by linarith only [Mlo]
  have τ0 : 0<τ := by linarith only [Tlo]
  have γ0 : 0≤γ := by rw [G]; norm_num
  have YL : m≤y := by linarith only [Mhi,Ylo]
  have η0 : 0≤η := by linarith only [Hlo]
  have M2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.622) Mlo 2
  have T2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.548) Tlo 2
  have P2 := mul_le_mul M2 T2 (by norm_num : (0:ℝ)≤0.548^2) (sq_nonneg m)
  have R : 0.001<m^2*τ^2-δ*0.09 := by linarith only [P2,δU]
  have Kcut := kU.trans (by norm_num : (0.5:ℝ)≤0.6)
  have Fee := original_D2_tail_constrained m0 τ0 δ0 (by norm_num : (0:ℝ)≤0.09)
    X.1 xd cutoff1 (Kcut.trans cutoff_entropySlope_large) ((cutoff_Bk_small k k0).trans R)
  have rootBound : (0.24:ℝ)≤τ^2-δ*0.09/m^2 := by
    have Q : δ*0.09/m^2≤0.06 := by
      apply (div_le_iff₀ (pow_pos m0 2)).2
      linarith only [δU,M2]
    linarith only [Q,T2]
  have YAt : (0.622:ℝ)≤y := by linarith only [Ylo]
  have A0Y : 0≤A0 y := by
    unfold A0; rw [bitEntropy_eq_bin]; exact div_nonneg (binEntropy_nonneg Y.1.le Y.2) Y.1.le
  have yA : A0 y≤1.1 := (A0_antitone_closed (by norm_num : (0.622:ℝ)∈Ioc 0 1) Y YAt).trans A1
  have yA2 : A0 (y*y)≤1.8 := by
    have Y2 : y*y∈Ioc (0:ℝ) 1 := ⟨mul_pos Y.1 Y.1,mul_le_one₀ Y.2 Y.1.le Y.2⟩
    apply (A0_antitone_closed (by norm_num : (0.622:ℝ)^2∈Ioc 0 1) Y2 ?_).trans A2
    rw [pow_two]; exact mul_le_mul YAt YAt (by norm_num) Y.1.le
  have QD : 5≤A0 cutoff-A0 y := by linarith only [cutoff_coord_large,yA]
  have QX : A0 cutoff≤A0 x := A0_antitone_closed ⟨X.1,X.2.le⟩ ⟨cutoff0,cutoff1.le⟩ xd
  have capU : cap cutoff≤(0.0142:ℝ) := by
    unfold cap
    rw [cutoff_log]
    norm_num [cutoff]
    linarith only [log_two_lt_d9]
  have capP : 0<cap cutoff := by
    unfold cap
    rw [cutoff_log]
    exact mul_pos cutoff0 (by linarith only [log_two_gt_d9])
  have Main : 2.4≤(γ*(τ^2-δ*0.09/m^2)+η)*m/cap cutoff := by
    apply (le_div_iff₀ capP).2
    have S : 0.2224*0.24+0.002≤γ*(τ^2-δ*0.09/m^2)+η := by
      rw [G]
      linarith only [rootBound,Hlo]
    have Q := mul_le_mul S Mlo (by norm_num : (0:ℝ)≤0.622)
      ((by norm_num : (0:ℝ)≤0.2224*0.24+0.002).trans S)
    linarith only [Q,capU]
  have yτ : m*τ^2/y≤τ^2 := by
    apply (div_le_iff₀ y0).2
    have A := mul_le_mul_of_nonneg_right YL (sq_nonneg τ)
    simpa only [mul_comm] using A
  have yD : (y/m)*(A0 (y*y)-k)≤1.8/m := by
    calc
      _ ≤ (y/m)*1.8 := mul_le_mul_of_nonneg_left (by linarith only [k0,yA2]) (div_nonneg Y.1.le m0.le)
      _ = y*1.8/m := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [Y.2]) m0.le
  have yP : Vy≤1.8/m+τ^2 := by
    unfold Vy twoBranch
    refine (min_le_left _ _).trans ((price_lower (div_pos y0 m0) τ0 (div_pos y0 m0) le_rfl).trans ?_)
    have E : τ^2/(y/m)=m*τ^2/y := by field_simp [m0.ne',y0.ne']; ring
    rw [E]
    exact add_le_add yD yτ
  have YS : fy≤3 := by
    unfold fy atomicSite
    change α*A0 (y*y)+γ*Vy-β*A0 y+η*m/y≤3
    have H1 := (mul_le_mul_of_nonneg_left yA2 (by linarith only [αL] : 0≤α)).trans
      (mul_le_mul_of_nonneg_right αU (by norm_num : (0:ℝ)≤1.8))
    have H2 := mul_le_mul_of_nonneg_left yP γ0
    have H3 : 0≤β*A0 y := mul_nonneg (by linarith only [βL]) A0Y
    have H4 : η*m/y≤η := by
      apply (div_le_iff₀ y0).2
      exact mul_le_mul_of_nonneg_left YL η0
    have DT : 1.8/m≤(1.8:ℝ)/0.622 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) Mlo
    have TT := pow_le_pow_left₀ τ0.le Thi 2
    rw [G] at H2 ⊢
    linarith only [H1,H2,H3,H4,DT,TT,Hhi]
  have debit : (β+max fy 0)/(A0 cutoff-A0 y)≤1 := by
    apply (div_le_iff₀ (by linarith only [QD] : 0<A0 cutoff-A0 y)).2
    have H := max_le YS (by norm_num : (0:ℝ)≤3)
    linarith only [H,βU,QD]
  have coeff : 1.4≤(γ*(τ^2-δ*0.09/m^2)+η)*m/cap cutoff-
      (β+max fy 0)/(A0 cutoff-A0 y) := by linarith only [Main,debit]
  have Ex : 0≤A0 q-A0 y := sub_nonneg.mpr (A0_antitone_closed Q Y qy)
  have U := S30_true_small_tail_payment (A:=α) (β:=β) (γ:=γ) (m:=m) (η:=η)
    (Vx:=Vx) (Vy:=Vy) (ρ:=τ^2-δ*0.09/m^2) X Y ⟨cutoff0,cutoff1⟩ xd W fit A0Y
    (by linarith only [QD]) QX (by linarith only [αL]) (by linarith only [αU,βL])
    (by linarith only [βU,αL]) γ0 η0 m0 (by linarith only [rootBound]) Fee
  change fy+(A0 q-A0 y)*((γ*(τ^2-δ*0.09/m^2)+η)*m/cap cutoff-
    (β+max fy 0)/(A0 cutoff-A0 y))≤_ at U
  have H := mul_le_mul_of_nonneg_left coeff Ex
  unfold twoAtoms
  change γ*(k-τ^2)-extra-η+fy+1.4*(A0 q-A0 y)≤_
  rw [fit]
  change _≤ α*(w^2*A0 (x*x)+2*w*(1-w)*A0 (x*y)+(1-w)^2*A0 (y*y))+
    γ*(k-τ^2+w*Vx+(1-w)*Vy)-β*A0 q-extra+
    η*(m*(w/x+(1-w)/y)-1)
  linear_combination U+H

end FranklV22YZLateAllowance136TailReal
#print axioms FranklV22YZLateAllowance136TailReal.original_outer_136_tail_affine_bound
