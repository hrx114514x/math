import Suite.FranklV22YZB23K6ActualQuotient
import Suite.FranklS31SmallRateTail
import Suite.FranklV22YZLateOuterNumeratorBoxes
namespace FranklV22YZB23K6SmallTail
open Real Set
open FranklV22YZB23K6ActualQuotient (V w)
open FranklV22YZB23K6CommonCurvature (U)
open FranklV22YZB23K6Reciprocal (R a1 z)
open FranklV22YZEarlyTangent (A0)
open FranklS31SmallRateTail (A0_le_one_sub_log A0_nonneg)
open FranklV22YZLateOuterNumerator (A0_antitone_actual)
open FranklV22YZB23K6ActualMomentFull (original_w_bounds)
open FranklV22YZB21K2Whole (original_K2_full_base_slice)
open FranklV22YZB21ActualTwoRateFormula (S2)
open FranklV22YZEarlyRawTransfer (sourceS)

theorem log_lower_2square {q : ℝ} (Q : q∈Ioo (0:ℝ) 1) : 2*q^2≤-log (1-q) := by
  let F := fun y : ℝ=>-log (1-y)-2*y^2
  have D (y : ℝ) (Y : y∈Icc 0 q) : HasDerivAt F ((1-2*y)^2/(1-y)) y := by
    have H := (((hasDerivAt_id y).const_sub (1:ℝ)).log (sub_pos.mpr (Y.2.trans_lt Q.2)).ne').neg.sub
      (((hasDerivAt_id y).pow 2).const_mul (2:ℝ))
    convert H using 1
    simp only [id_eq,mul_one]
    field_simp [(sub_pos.mpr (Y.2.trans_lt Q.2)).ne']
    <;> ring
  have M : MonotoneOn F (Icc (0:ℝ) q) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun y Y=>(D y Y).continuousAt.continuousWithinAt
    · exact fun y Y=>(D y (interior_subset Y)).differentiableAt.differentiableWithinAt
    · intro y Y
      have H : y∈Icc (0:ℝ) q := interior_subset Y
      rw [(D y H).deriv]
      exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr (H.2.trans Q.2.le))
  have H := M ⟨le_rfl,Q.1.le⟩ ⟨Q.1.le,le_rfl⟩ Q.1.le
  simp [F] at H
  linarith only [H]

theorem tail_exp {x : ℝ} (X : x∈Ioc (0:ℝ) (1/2^28)) :
    let t := -log x
    let u := t-28*log 2
    0≤u ∧ t≤20+u ∧ exp t=(1/x) ∧ (2:ℝ)^28*(1+u)≤exp t ∧
      (1+t)^2≤exp t := by
  let t := -log x
  let τ : ℝ := 28*log 2
  let u := t-τ
  have E : exp τ=(2:ℝ)^28 := by
    unfold τ
    rw [show (28:ℝ)=(28:ℕ) by norm_num,exp_nat_mul,exp_log (by norm_num)]
  have T : exp t=1/x := by unfold t; rw [exp_neg,exp_log X.1,one_div]
  have L : τ≤t := by
    apply exp_le_exp.mp
    rw [E,T]
    apply (le_div_iff₀ X.1).mpr
    have W := mul_le_mul_of_nonneg_left X.2 (show 0≤(2:ℝ)^28 by positivity)
    norm_num at W
    norm_num
    linarith only [W]
  have U : 0≤u := sub_nonneg.mpr L
  have τ0 : 0≤τ := by unfold τ; exact mul_nonneg (by norm_num) (log_nonneg (by norm_num))
  have τ20 : τ≤20 := by unfold τ; linarith only [log_two_lt_d9]
  have Et : exp t=(2:ℝ)^28*exp u := by rw [←E,←exp_add]; congr 1; dsimp [u]; ring
  have H := mul_le_mul_of_nonneg_left (add_one_le_exp u) (show 0≤(2:ℝ)^28 by positivity)
  have H2 := (sq_le_sq₀ (add_nonneg (div_nonneg U (by norm_num)) (by norm_num) : 0≤u/2+1) (exp_nonneg _)).mpr (add_one_le_exp (u/2))
  rw [←exp_nat_mul] at H2
  norm_num at H2
  have U2 : exp u≥1+u^2/4 := by
    have E : (2:ℝ)*(u/2)=u := by ring
    rw [E] at H2
    refine le_trans ?_ H2
    rw [show (u/2+1)^2=1+u^2/4+u by ring]
    exact le_add_of_nonneg_right U
  have P := mul_le_mul_of_nonneg_left U2 (show 0≤(2:ℝ)^28 by positivity)
  have B : (1+t)^2≤(21+u)^2 :=
    (sq_le_sq₀ (add_nonneg (by norm_num) (τ0.trans L)) (by linarith only [U])).mpr (by dsimp [u]; linarith only [τ20])
  change 0≤u ∧ t≤20+u ∧ exp t=1/x ∧ (2:ℝ)^28*(1+u)≤exp t ∧ (1+t)^2≤exp t
  refine ⟨U,by change t≤20+(t-τ); linarith only [τ20],T,?_,?_⟩
  · rw [Et]
    simpa only [add_comm] using H
  · rw [Et]
    refine B.trans ?_
    refine le_trans ?_ P
    norm_num
    nlinarith only [sq_nonneg (u-21),sq_nonneg u]

theorem actual_small_tail_R {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700)
    (X : x∈Ioc (0:ℝ) (1/2^28)) : 1/(2*x)≤R q x := by
  have Q' : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have X' : x∈Ioo (0:ℝ) 1 := ⟨X.1,X.2.trans_lt (by norm_num)⟩
  have XQ : x≤q := by have A := X.2; norm_num at A; linarith [Q.1]
  have F : 0≤A0 x-A0 q := sub_nonneg.mpr (A0_antitone_actual X' Q' XQ)
  have F1 : A0 x-A0 q≤1-log x := by
    linarith only [A0_nonneg ⟨Q'.1,Q'.2.le⟩,A0_le_one_sub_log ⟨X'.1,X'.2.le⟩]
  have D : a1 q≤ -2 := by
    unfold a1
    exact (div_le_iff₀ (sq_pos_of_pos Q'.1)).mpr (by linarith only [log_lower_2square Q'])
  have Z : -(1-log x)/2≤z q x := by
    unfold z
    apply (le_div_iff_of_neg (D.trans_lt (by norm_num))).mpr
    have F0 : 0≤1-log x := F.trans F1
    have A := mul_le_mul_of_nonpos_left D (show -(1-log x)/2≤0 by linarith)
    linarith only [A,F1]
  have L : 1/q≤2 := by
    apply (div_le_iff₀ Q'.1).mpr
    linarith [Q.1]
  have Q2 : (0.629:ℝ)^2≤q^2 := (sq_le_sq₀ (by norm_num) Q'.1.le).mpr Q.1
  have N : 0≤1-log x := F.trans F1
  have HZ : -(1-log x)/(2*(0.629:ℝ)^2)≤z q x/q^2 := by
    calc
      _ = (-(1-log x)/2)/(0.629:ℝ)^2 := by ring
      _ ≤ (-(1-log x)/2)/q^2 :=
        by
          simp only [neg_div,neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (by linarith only [N]) (by norm_num) Q2
      _ ≤ z q x/q^2 := div_le_div_of_nonneg_right Z (sq_nonneg _)
  obtain ⟨U,T,E,EL,_⟩ := tail_exp X
  have Pay : 2+(1-log x)/(2*(0.629:ℝ)^2)≤(1/x)/2 := by
    rw [E] at EL
    norm_num at EL ⊢
    linarith only [U,T,EL]
  unfold R
  have EQ : 1/(2*x)=(1/x)/2 := by ring
  rw [EQ]
  have J := add_le_add L (neg_le_neg HZ)
  have JJ := J.trans (by simpa only [neg_div,neg_neg] using Pay)
  have g {a b c : ℝ} (H : b + -c ≤ a/2) : a/2≤a-b+c := by linarith only [H]
  exact g JJ

theorem small_tail_scalar_payment {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700)
    (X : x∈Ioc (0:ℝ) (1/2^28))
    (Utail : -6*(-log x)-41≤U q x)
    (Vtail : V q x≤60*(1-log x)^2) :
    (0.000075:ℝ)<S2 sourceS q/sourceS^2-0.000010*w q+
      U q x-w q*V q x/R q x+0.000010*R q x := by
  have Rlow := actual_small_tail_R Q X
  have R0 := (div_pos (by norm_num : (0:ℝ)<1) (mul_pos (by norm_num) X.1)).trans_le Rlow
  obtain ⟨W,W'⟩ := original_w_bounds Q
  change 0≤w q at W
  change w q<0.21 at W'
  have Debit : w q*V q x/R q x≤120*x*(1-log x)^2 := by
    apply (div_le_iff₀ R0).mpr
    have A := mul_le_mul_of_nonneg_left Vtail W
    have B := mul_le_mul_of_nonneg_right (show w q≤1 by linarith only [W']) (show 0≤60*(1-log x)^2 by positivity)
    have C := mul_le_mul_of_nonneg_left Rlow (show 0≤120*x*(1-log x)^2 from mul_nonneg (mul_nonneg (by norm_num) X.1.le) (sq_nonneg _))
    have E : 120*x*(1-log x)^2*(1/(2*x))=60*(1-log x)^2 := by field_simp [X.1.ne']; ring
    rw [E] at C
    linarith only [A,B,C]
  obtain ⟨Z,T,E,L,S⟩ := tail_exp X
  rw [E] at L S
  have H := mul_le_mul_of_nonneg_left S X.1.le
  have HX : x*(1/x)=1 := by field_simp [X.1.ne']
  rw [HX] at H
  have E' : 1/(2*x)=(1/x)/2 := by ring
  rw [E'] at Rlow
  have K := original_K2_full_base_slice ⟨Q.1,by linarith [Q.2]⟩
  have P := (div_lt_div_iff_of_pos_right (by norm_num [sourceS] : 0<sourceS^2)).mpr K
  norm_num [sourceS] at P ⊢
  rw [one_div] at L Rlow
  have HH : x*(1-log x)^2≤1 := by simpa only [sub_eq_add_neg] using H
  have P' : 6*(-log x)+41+120+1 < (0.000010:ℝ)*R q x := by
    linarith only [Z,T,L,Rlow]
  linarith only [P,W',Utail,Debit,HH,P']
end FranklV22YZB23K6SmallTail
#print axioms FranklV22YZB23K6SmallTail.actual_small_tail_R
#print axioms FranklV22YZB23K6SmallTail.small_tail_scalar_payment

