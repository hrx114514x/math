import Suite.FranklV22YZB23K6SmallTail
import Suite.FranklV22YZB23K6Head
import Suite.FranklV22YZB23K6PositiveMoment
namespace FranklV22YZB23K6SmallTailV
open Real Set
open FranklV22YZIntervals
open FranklV22YZFastJet (fastCentered fastCentered_sound)
open FranklV22YZB23K6Head (B1 val_B1)
open FranklV22YZB23K6PositiveMoment (actual_b_nonneg)
open FranklV22YZB23K6ActualMomentTail (actual_M)
open FranklV22YZB23K6Moment (b component)
open FranklV22YZB22Support (coeff4)
open FranklV22YZB23K6Reciprocal (z a1)
open FranklV22YZB23K6ActualQuotient (V)
open FranklV22YZB23K6SmallTail (log_lower_2square)
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateOuterNumerator (A0_antitone_actual)
open FranklS31SmallRateTail (A0_nonneg A0_le_one_sub_log)
def pass (Q : QInterval) : Bool :=
  match fastCentered B1 (point 0) Q with
  | none => false
  | some J => decide (J.hi<(20:ℚ))
def cover : ℕ→QInterval→Bool
  | 0,Q => pass Q
  | n+1,Q => pass Q || (cover n (left Q) && cover n (right Q))
theorem cover_sound (n : ℕ) {Q : QInterval} {q : ℝ} (HQ : Holds Q q)
    (QR : q∈Icc (0.629:ℝ) 0.800) (OK : cover n Q=true) : b q 0<20 := by
  have P {Q : QInterval} (A : Holds Q q) (B : pass Q=true) : b q 0<20 := by
    unfold pass at B
    cases E : fastCentered B1 (point 0) Q with
    | none => simp [E] at B
    | some J =>
      rw [E,decide_eq_true_eq] at B
      have H := (fastCentered_sound B1 (point 0) Q E (point_ok 0) A).2
      rw [val_B1 QR] at H
      exact H.trans_lt (by exact_mod_cast B)
  induction n generalizing Q with
  | zero => exact P HQ OK
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp OK with A|A
    · exact P HQ A
    obtain ⟨B,C⟩ := Bool.and_eq_true_iff.mp A
    rcases box_cases HQ with L|R
    · exact ih L B
    · exact ih R C
def Qb : QInterval := ⟨0.629,0.700⟩
theorem cert : cover 7 Qb=true := by native_decide

theorem b_scaled_upper {q : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700) (n : ℕ) :
    b q n*((n:ℝ)+1)^2≤20 := by
  rcases n with _ | (_ | n)
  · have H : Holds Qb q := ⟨by exact_mod_cast Q.1,by exact_mod_cast Q.2⟩
    simpa using (cover_sound 7 H ⟨Q.1,by linarith [Q.2]⟩ cert).le
  · have C : coeff4 q≤(0.712:ℝ) := by unfold coeff4; linarith [Q.2]
    have H : b q 1=FranklV22YZB18LiteralIdentity.M/6+coeff4 q := by norm_num [b]
    rw [H]
    norm_num
    linarith only [actual_M.2,C]
  · have D : 0<((n+1+1:ℕ):ℝ)+1 := by positivity
    have H : n+1+1≠0 := by omega
    have J : n+1+1≠1 := by omega
    simp only [b,H,J,if_false,sub_zero,add_zero]
    calc
      _ ≤ (10/((((n+1+1:ℕ):ℝ)+1)*(((n+1+1:ℕ):ℝ)+2)))*(((n+1+1:ℕ):ℝ)+1)^2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right actual_M.2 (by positivity)) (sq_nonneg _)
      _ ≤ 20 := by
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity)).mpr
        have B : 0≤(((n+1+1:ℕ):ℝ)+1) := D.le
        have K := sq_nonneg (((n+1+1:ℕ):ℝ)+1)
        nlinarith only [B,K]

theorem actual_small_tail_V {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700)
    (X : x∈Ioc (0:ℝ) (1/2^28)) : V q x≤60*(1-log x)^2 := by
  have QQ : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have XQ : x≤q := by have L := X.2; norm_num at L; linarith [Q.1]
  have XX : x∈Ioo (0:ℝ) 1 := ⟨X.1,XQ.trans_lt QQ.2⟩
  have G : 0≤A0 x-A0 q := sub_nonneg.mpr (A0_antitone_actual XX QQ XQ)
  have F : A0 x-A0 q≤1-log x := by
    linarith only [A0_nonneg ⟨QQ.1,QQ.2.le⟩,A0_le_one_sub_log ⟨XX.1,XX.2.le⟩]
  have D : a1 q≤ -2 := by
    unfold a1
    exact (div_le_iff₀ (sq_pos_of_pos QQ.1)).mpr (by linarith only [log_lower_2square QQ])
  have Z0 : z q x≤0 := div_nonpos_of_nonneg_of_nonpos G (D.trans (by norm_num))
  have Z1 : -(1-log x)/2≤z q x := by
    unfold z
    apply (le_div_iff_of_neg (D.trans_lt (by norm_num))).mpr
    have A := mul_le_mul_of_nonpos_left D (show -(1-log x)/2≤0 by linarith only [G,F])
    linarith only [A,F]
  have Qnon : 0≤q := QQ.1.le
  have LN : 0≤1-log x := by linarith [log_nonpos X.1.le XX.2.le]
  have L : 1≤1-log x := by linarith only [log_nonpos X.1.le XX.2.le]
  have C (n : ℕ) : |component (n+1) q x|≤((n:ℝ)+1)*q^n*(1-log x) := by
    unfold component
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    have Q0 : 0≤q^n := pow_nonneg QQ.1.le _
    have Qe : q^(n+1)≤q^n := by rw [pow_succ]; exact mul_le_of_le_one_right Q0 QQ.2.le
    have X0 : 0≤x^(n+1) := pow_nonneg X.1.le _
    have X1 := pow_le_pow_left₀ X.1.le XQ (n+1)
    have QF : q^n≤((n:ℝ)+1)*q^n*(1-log x) :=
      (by nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) Q0] :
        q^n≤((n:ℝ)+1)*q^n).trans
        (le_mul_of_one_le_right (by positivity) L)
    have A := mul_le_mul_of_nonneg_left Z0 (show 0≤((n:ℝ)+1)*q^n by positivity)
    have B := mul_le_mul_of_nonneg_left Z1 (show 0≤((n:ℝ)+1)*q^n by positivity)
    apply abs_le.mpr
    constructor
    · linarith only [Qe,X0,QF,A]
    · nlinarith only [X1,B,show 0≤((n:ℝ)+1)*q^n*(1-log x) by positivity]
  let K := 20*(1-log x)^2
  have P (n : ℕ) : b q n*(component (n+1) q x)^2≤K*(q^2)^n := by
    have H := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤((n:ℝ)+1)*q^n*(1-log x))).mpr (C n)
    rw [sq_abs] at H
    have B := mul_le_mul_of_nonneg_left H (actual_b_nonneg Q n)
    have T := mul_le_mul_of_nonneg_right (b_scaled_upper Q n) (show 0≤(q^n)^2*(1-log x)^2 by positivity)
    have E : (q^n)^2=(q^2)^n := by rw [←pow_mul,←pow_mul,Nat.mul_comm n 2]
    unfold K
    rw [←E]
    nlinarith only [B,T]
  have Q2 : q^2<1 := pow_lt_one₀ QQ.1.le QQ.2 two_ne_zero
  have S := summable_geometric_of_lt_one (sq_nonneg q) Q2
  have B := S.mul_left K
  have V0 : Summable (fun n : ℕ=>b q n*(component (n+1) q x)^2) :=
    Summable.of_nonneg_of_le (fun n=>mul_nonneg (actual_b_nonneg Q n) (sq_nonneg _)) P B
  unfold V
  refine (V0.tsum_le_tsum P B).trans ?_
  rw [S.tsum_mul_left,tsum_geometric_of_lt_one (sq_nonneg q) Q2]
  have E : (0.51:ℝ)≤1-q^2 := by
    have W := (sq_le_sq₀ QQ.1.le (by norm_num : (0:ℝ)≤0.700)).mpr Q.2
    nlinarith only [W]
  rw [←one_div]
  calc
    _ ≤ K*(1/(0.51:ℝ)) := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) E)
      (by dsimp [K]; positivity)
    _ ≤ _ := by
      dsimp [K]
      norm_num
      nlinarith only [sq_nonneg (1-log x)]
end FranklV22YZB23K6SmallTailV
#print axioms FranklV22YZB23K6SmallTailV.actual_small_tail_V

