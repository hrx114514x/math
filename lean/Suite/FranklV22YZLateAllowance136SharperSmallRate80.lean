import Suite.FranklV22YZLateFirstOuterConfig
import Suite.FranklV22YZLateOuterSmallTail
import Suite.FranklV22YZLateSharpSmallTailPayment
import Suite.FranklV22YZLateOuterTailRoot
import Suite.FranklV22YZLateOuterPairBoxes
import Suite.FranklV22YZLateAtomBox
import Suite.FranklV22YZLatePairTailSeries

namespace FranklV22YZLateAllowance136SharperSmallRate80
open Real Set
open FranklV22YZIntervals
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (sourceΓ bitEntropy_eq_bin)
open FranklV22YZLateFirstOuterConfig
open FranklV22YZLateOuterNumerator (physicalOffset)
open FranklV22YZLateOuterSmallTail
open FranklV22YZLateSharpSmallTailPayment (sharp_small_tail_payment)
open FranklV22YZLateOuterTailRoot
open FranklV22YZLateOuterPairBoxes (atomicSite twoAtoms)
open FranklV22YZLateTwoRootPrice
open FranklV22YZLateAtomBox (A0_antitone_closed)
open FranklV22YZLateTwoRootRaw (Bk)
open FranklV10MaskedCurvature (entropySlope)
open FranklV22YZLatePairTailSeries (S29_mixed_kernel_gap)

noncomputable def cutoff : ℝ := 1/80
private theorem cutoff0 : 0<cutoff := by norm_num [cutoff]
private theorem cutoff1 : cutoff<1 := by norm_num [cutoff]
private theorem cutoff_log_lo : -6*log 2-0.25≤log cutoff := by
  have L : log (5/4:ℝ)≤0.25 := by
    have T := log_le_sub_one_of_pos (show (0:ℝ)<5/4 by norm_num)
    linarith
  rw [show cutoff=(((2:ℝ)^6)*(5/4))⁻¹ by norm_num [cutoff],log_inv,
    log_mul (by norm_num : (2:ℝ)^6≠0) (by norm_num : (5/4:ℝ)≠0),log_pow]
  norm_num
  linarith only [L]

private theorem cutoff_log_hi : log cutoff≤-6*log 2 := by
  have A : log (((2:ℝ)^6)⁻¹)= -6*log 2 := by
    rw [log_inv,log_pow]
    norm_num
  rw [←A]
  exact log_le_log cutoff0 (by norm_num [cutoff])

private theorem cutoff_entropySlope_large : (0.6:ℝ)≤entropySlope (cutoff*cutoff) := by
  have P : 0<cutoff*cutoff := mul_pos cutoff0 cutoff0
  have J : 0<1-cutoff*cutoff := by norm_num [cutoff]
  have E : entropySlope (cutoff*cutoff)=log ((1-cutoff*cutoff)/(cutoff*cutoff)) := by
    rw [log_div J.ne' P.ne']; rfl
  rw [E]
  have A : (2:ℝ)≤(1-cutoff*cutoff)/(cutoff*cutoff) := by norm_num [cutoff]
  exact (by linarith [log_two_gt_d9] : (0.6:ℝ)≤log 2).trans (log_le_log (by norm_num) A)

private theorem cutoff_Bk_small (k : ℝ) (K : 0≤k) : Bk k (cutoff*cutoff)<0.002 := by
  have P : cutoff*cutoff∈Ioo (0:ℝ) 1 := by norm_num [cutoff]
  have H := entropy_cap P
  unfold cap at H
  rw [log_mul cutoff0.ne' cutoff0.ne'] at H
  have Z : log (2:ℝ)<0.694 := by linarith [log_two_lt_d9]
  have K' := mul_nonneg K (mul_nonneg cutoff0.le cutoff0.le)
  unfold Bk
  have L := cutoff_log_lo
  norm_num [cutoff] at H K' L ⊢
  linarith only [H,K',Z,L]

private theorem cutoff_coord_large : (5.14:ℝ)<A0 cutoff := by
  have A : 0<1-cutoff := by norm_num [cutoff]
  have B : 1-cutoff<1 := by norm_num [cutoff]
  have U : log (1-cutoff)≤ -cutoff := by
    linarith only [log_le_sub_one_of_pos A]
  have S := mul_le_mul_of_nonneg_left (neg_le_neg U) A.le
  have P : cutoff*(1-cutoff)≤ -(1-cutoff)*log (1-cutoff) := by
    linarith only [S,show (1-cutoff)* -(-cutoff)=cutoff*(1-cutoff) by ring,
      show (1-cutoff)* -log (1-cutoff)= -(1-cutoff)*log (1-cutoff) by ring]
  unfold A0
  rw [bitEntropy_eq_bin,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold negMulLog
  apply (lt_div_iff₀ cutoff0).2
  have L := cutoff_log_hi
  norm_num [cutoff] at P L ⊢
  linarith only [P,log_two_gt_d9,L]

theorem actual_extended_small_rate_affine_bound {α β k δ m τ η extra q x y w : ℝ}
    (αL : 1≤α) (αU : α≤1.001) (βL : 1.88≤β) (βU : β≤1.9)
    (kL : 0.48≤k) (kU : k≤0.5) (δ0 : 0≤δ) (δU : δ≤0.254)
    (Mlo : 0.622≤m) (Mhi : m≤0.625) (Tlo : 0.548≤τ) (Thi : τ≤0.592)
    (Hlo : 0.002≤η) (Hhi : η≤0.006)
    (X : x∈Ioo (0:ℝ) 1) (xd : x≤cutoff)
    (Y : y∈Ioc (0:ℝ) 1) (Q : q∈Ioc (0:ℝ) 1) (qy : q≤y)
    (Ylo : 0.85≤y) (W : w∈Icc (0:ℝ) 1) (fit : w*A0 x+(1-w)*A0 y=A0 q)
    (A1 : A0 (0.85:ℝ)≤0.5) :
    sourceΓ*(k-τ^2)-extra-η+atomicSite α sourceΓ m k τ δ β η y+0.31*(A0 q-A0 y)≤
      twoAtoms α sourceΓ m k τ δ β η extra x y w := by
  let γ := sourceΓ
  let Vx := twoBranch (x/m) (A0 (x*x)-k) τ 0.09 δ m
  let Vy := twoBranch (y/m) (A0 (y*y)-k) τ 0.09 δ m
  let fy := atomicSite α γ m k τ δ β η y
  change γ*(k-τ^2)-extra-η+fy+0.31*(A0 q-A0 y)≤_
  have y0 := Y.1
  have k0 : 0≤k := by linarith only [kL]
  have G : γ=0.2224 := by norm_num [γ,sourceΓ,FranklV22YZEarlyRawTransfer.sourceS]
  have m0 : 0<m := by linarith only [Mlo]
  have τ0 : 0<τ := by linarith only [Tlo]
  have γ0 : 0≤γ := by rw [G]; norm_num
  have YL : m≤y := by linarith only [Mhi,Ylo]
  have η0 : 0≤η := by linarith only [Hlo]
  have M2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.622) Mlo 2
  have T2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.548) Tlo 2
  have P2 := mul_le_mul M2 T2 (by norm_num : (0:ℝ)≤0.548^2) (sq_nonneg m)
  have R : 0.002<m^2*τ^2-δ*0.09 := by linarith only [P2,δU]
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
  have yA : A0 y≤0.5 := (A0_antitone_closed (by norm_num : (0.85:ℝ)∈Ioc 0 1) Y Ylo).trans A1
  have yA2': A0 (y*y)≤2*A0 y := by
    have G := S29_mixed_kernel_gap Y (by norm_num : (1:ℝ)∈Ioc 0 1)
    have Z : A0 (1:ℝ)=0 := by simp [A0,bitEntropy_eq_bin]
    simp only [mul_one,Z,sub_zero] at G
    linarith only [G,div_nonneg (sq_nonneg (y-1)) (by norm_num : (0:ℝ)≤2)]
  have yA2 : A0 (y*y)≤1 := by linarith only [yA,yA2']
  have QD : 4.64≤A0 cutoff-A0 y := by linarith only [cutoff_coord_large,yA]
  have QX : A0 cutoff≤A0 x := A0_antitone_closed ⟨X.1,X.2.le⟩ ⟨cutoff0,cutoff1.le⟩ xd
  have capU : cap cutoff≤(0.068:ℝ) := by
    unfold cap
    have L := cutoff_log_lo
    norm_num [cutoff] at L ⊢
    linarith only [L,log_two_lt_d9]
  have capP : 0<cap cutoff := by
    unfold cap
    exact mul_pos cutoff0 (by linarith only [log_neg cutoff0 cutoff1])
  have Main : 0.505≤(γ*(τ^2-δ*0.09/m^2)+η)*m/cap cutoff := by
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
  have yD : (y/m)*(A0 (y*y)-k)≤0.52/m := by
    calc
      _ ≤ (y/m)*0.52 := mul_le_mul_of_nonneg_left (by linarith only [kL,yA2]) (div_nonneg Y.1.le m0.le)
      _ = y*0.52/m := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [Y.2]) m0.le
  have yP : Vy≤0.52/m+τ^2 := by
    unfold Vy twoBranch
    refine (min_le_left _ _).trans ((price_lower (div_pos y0 m0) τ0 (div_pos y0 m0) le_rfl).trans ?_)
    have E : τ^2/(y/m)=m*τ^2/y := by field_simp [m0.ne',y0.ne']; ring
    rw [E]
    exact add_le_add yD yτ
  have YS : fy≤0.34 := by
    unfold fy atomicSite
    change α*A0 (y*y)+γ*Vy-β*A0 y+η*m/y≤0.34
    have H1 := mul_le_mul_of_nonneg_left yA2' (by linarith only [αL] : 0≤α)
    have H3 := mul_le_mul_of_nonneg_right (show 2*α-β≤0.122 by linarith only [αU,βL]) A0Y
    have H3' := mul_le_mul_of_nonneg_left yA (by norm_num : (0:ℝ)≤0.122)
    have H2 := mul_le_mul_of_nonneg_left yP γ0
    have H4 : η*m/y≤η := by
      apply (div_le_iff₀ y0).2
      exact mul_le_mul_of_nonneg_left YL η0
    have DT : 0.52/m≤(0.52:ℝ)/0.622 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) Mlo
    have TT := pow_le_pow_left₀ τ0.le Thi 2
    rw [G] at H2 ⊢
    linarith only [H1,H2,H3,H3',H4,DT,TT,Hhi]
  have debit : (α+max fy 0)/(A0 cutoff-A0 y)≤0.29 := by
    apply (div_le_iff₀ (by linarith only [QD] : 0<A0 cutoff-A0 y)).2
    have H := max_le YS (by norm_num : (0:ℝ)≤0.34)
    linarith only [H,αU,QD]
  have coeff : 0.31≤(γ*(τ^2-δ*0.09/m^2)+η)*m/cap cutoff-
      (α+max fy 0)/(A0 cutoff-A0 y)+(2*α-β) := by linarith only [Main,debit,αL,βU]
  have Ex : 0≤A0 q-A0 y := sub_nonneg.mpr (A0_antitone_closed Q Y qy)
  have U := sharp_small_tail_payment (A:=α) (β:=β) (γ:=γ) (m:=m) (η:=η)
    (Vx:=Vx) (Vy:=Vy) (ρ:=τ^2-δ*0.09/m^2) X Y ⟨cutoff0,cutoff1⟩ xd W fit A0Y
    (by linarith only [QD]) QX (by linarith only [αL]) (by linarith only [αU,βL])
    (by linarith only [βU,αL]) γ0 η0 m0 (by linarith only [rootBound]) Fee
  change fy+(A0 q-A0 y)*((γ*(τ^2-δ*0.09/m^2)+η)*m/cap cutoff-
    (α+max fy 0)/(A0 cutoff-A0 y)+(2*α-β))≤_ at U
  have H := mul_le_mul_of_nonneg_left coeff Ex
  unfold twoAtoms
  change γ*(k-τ^2)-extra-η+fy+0.31*(A0 q-A0 y)≤_
  rw [fit]
  change _≤ α*(w^2*A0 (x*x)+2*w*(1-w)*A0 (x*y)+(1-w)^2*A0 (y*y))+
    γ*(k-τ^2+w*Vx+(1-w)*Vy)-β*A0 q-extra+
    η*(m*(w/x+(1-w)/y)-1)
  linear_combination U+H

end FranklV22YZLateAllowance136SharperSmallRate80
#print axioms FranklV22YZLateAllowance136SharperSmallRate80.actual_extended_small_rate_affine_bound

