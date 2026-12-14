import Suite.FranklV22YZLateS30RawPayments
import Suite.FranklV22YZExteriorPrices

namespace FranklV22YZExteriorPosting
open Set Real FranklV10MaskedKLDefect FranklV10MaskedCurvature
open FranklV22YZLateS30RawPayments (bernSupport)
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22YZEarlyOrientationVariational (kl_matches_Bernoulli)

theorem reference_antitone {s r t : ℝ} (S : 0<s) (SR : s≤r) (RT : r≤t) (R : r<1) :
    KL t r≤KL t s := by
  have D {v : ℝ} (V : v∈Ioo (0:ℝ) 1) :
      HasDerivAt (KL t) ((1-t)/(1-v)-t/v) v := by
    unfold KL
    have A := (hasDerivAt_log V.1.ne')
    have B := (hasDerivAt_log (sub_pos.mpr V.2).ne').comp v ((hasDerivAt_id v).const_sub 1)
    convert (((A.const_sub (log t)).const_mul t).add
      ((B.const_sub (log (1-t))).const_mul (1-t))) using 1 <;>
      simp only [id_eq,mul_neg,mul_one] <;> ring
  have H : AntitoneOn (KL t) (Icc s r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro v V
      exact (D ⟨S.trans_le V.1,V.2.trans_lt R⟩).continuousAt.continuousWithinAt
    · intro v V
      rw [interior_Icc] at V
      exact (D ⟨S.trans V.1,V.2.trans R⟩).differentiableAt.differentiableWithinAt
    · intro v V
      rw [interior_Icc] at V
      have v0 := S.trans V.1
      have v1 := V.2.trans R
      rw [(D ⟨v0,v1⟩).deriv]
      apply sub_nonpos.mpr
      apply (div_le_div_iff₀ (sub_pos.mpr v1) v0).2
      have W := V.2.le.trans RT
      linarith only [show (1-t)*v-t*(1-v)=v-t by ring,W]
  exact H ⟨le_rfl,SR⟩ ⟨SR,le_rfl⟩ SR

/-- KL curvature on the upper half of the probability interval, including
the actual test probability 1 by continuity. -/
theorem upper_half_quadratic {s t : ℝ} (S : (1/2:ℝ)≤s) (ST : s≤t) (T : t≤1) (S1 : s<1) :
    (t-s)^2/(2*s*(1-s))≤KL t s := by
  have s0 : 0<s := by linarith only [S]
  let M := 1/(s*(1-s))
  let F := fun x=>bernKL s x-(M/2)*(x-s)^2
  let G := fun x=>bernKL' s x-M*(x-s)
  let J := fun x : ℝ=>1/(x*(1-x))-M
  have Fd {x : ℝ} (x0 : 0<x) (x1 : x<1) : HasDerivAt F (G x) x := by
    have H := (bernKL_derivative (s:=s) x0 x1).sub
      ((((hasDerivAt_id x).sub_const s).pow 2).const_mul (M/2))
    convert H using 1
    unfold G
    norm_num
    ring
  have Gd {x : ℝ} (x0 : 0<x) (x1 : x<1) : HasDerivAt G (J x) x := by
    have H := (bernKL_prime_derivative (s:=s) x0 x1).sub
      (((hasDerivAt_id x).sub_const s).const_mul M)
    simpa only [J,mul_one] using H
  have Fc : Continuous F := by
    unfold F bernKL FranklV10MaskedConstants.bitEntropy FranklV10Coupling.entropyTerm
    have h1 := continuous_negMulLog
    have h2 := continuous_negMulLog.comp (show Continuous (fun x : ℝ=>1-x) by fun_prop)
    unfold negMulLog at h1 h2
    fun_prop
  have C : ConvexOn ℝ (Icc s 1) F := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f':=G) (f'':=J) (convex_Icc _ _) Fc.continuousOn
    · intro x X
      rw [interior_Icc] at X
      exact (Fd (s0.trans X.1) X.2).hasDerivWithinAt
    · intro x X
      rw [interior_Icc] at X
      exact (Gd (s0.trans X.1) X.2).hasDerivWithinAt
    · intro x X
      rw [interior_Icc] at X
      apply sub_nonneg.mpr
      have P : 0<x*(1-x) := mul_pos (s0.trans X.1) (sub_pos.mpr X.2)
      have E : x*(1-x)≤s*(1-s) := by
        have V := mul_nonneg (sub_nonneg.mpr X.1.le)
          (show 0≤x+s-1 by linarith only [S,X.1])
        nlinarith only [V]
      exact div_le_div_of_nonneg_left zero_le_one P E
  have Fs : F s=0 := by unfold F bernKL FranklV10MaskedConstants.bitEntropy FranklV10Coupling.entropyTerm; ring
  have Gs : G s=0 := by unfold G bernKL' entropySlope; ring
  have F0 : 0≤F t := by
    rcases eq_or_lt_of_le ST with E|E
    · rw [←E,Fs]
    · have A := Fd s0 S1
      rw [Gs] at A
      have V := C.le_slope_of_hasDerivAt ⟨le_rfl,S1.le⟩ ⟨ST,T⟩ E A
      rw [slope_def_field,Fs,sub_zero] at V
      simpa only [zero_mul] using (le_div_iff₀ (sub_pos.mpr E)).mp V
  rw [kl_matches_Bernoulli]
  have B := sub_nonneg.mp F0
  change (M/2)*(t-s)^2≤bernKL s t at B
  have Q : (t-s)^2/(2*s*(1-s)) = (M/2)*(t-s)^2 := by
    unfold M
    field_simp [s0.ne',(sub_pos.mpr S1).ne'] <;> ring <;> simp
  exact Q.le.trans B

theorem actual_B3_binary_KL_overflow_charge {t C r s : ℝ}
    (T : t∈Icc (0:ℝ) 1) (SC : (1/2:ℝ)≤r) (RC : r<C) (CT : C≤t)
    (SR : s≤r) (Sup : bernSupport t s) :
    (2*(C-r)/(r*(1-r)))*(t-C) ≤ KL t s := by
  have r1 : r<1 := RC.trans_le (CT.trans T.2)
  have r0 : 0<r := by linarith only [SC]
  have t0 : 0<t := r0.trans (RC.trans_le CT)
  have s0 := Sup.1 t0
  have E : 4*(C-r)*(t-C)≤(t-r)^2 := by nlinarith only [sq_nonneg (t-2*C+r)]
  have P : 0<2*r*(1-r) := mul_pos (mul_pos (by norm_num) r0) (sub_pos.mpr r1)
  calc
    _ = (4*(C-r)*(t-C))/(2*r*(1-r)) := by
      field_simp [r0.ne',(sub_pos.mpr r1).ne'] <;> ring
    _ ≤ (t-r)^2/(2*r*(1-r)) := div_le_div_of_nonneg_right E P.le
    _ ≤ KL t r := upper_half_quadratic SC (RC.le.trans CT) T.2 r1
    _ ≤ _ := reference_antitone s0 SR (RC.le.trans CT) r1

section References
open FranklV22YZExteriorPrices (rE)

noncomputable def splitGivenUnion (x y : ℝ) := (x+y-2*x*y)/(1-x*y)

theorem actual_high_sole_reference_bound {x y U ε : ℝ}
    (X : x∈Icc (0:ℝ) U) (Y : y∈Icc (0:ℝ) ε) (U1 : U≤1) (E1 : ε<1) :
    x*(1-y)/(1-x*y) ≤ x ∧ x ≤ U := by
  have x1 := X.2.trans U1
  have y1 := Y.2.trans_lt E1
  have xy : x*y<1 := (mul_le_of_le_one_left Y.1 x1).trans_lt y1
  constructor
  · apply (div_le_iff₀ (sub_pos.mpr xy)).2
    have L := mul_nonneg (mul_nonneg X.1 Y.1) (sub_nonneg.mpr x1)
    nlinarith only [L]
  · exact X.2

private theorem split_ref_mono_left {x u y : ℝ} (_X0 : 0≤x) (XU : x≤u) (U1 : u≤1)
    (Y0 : 0≤y) (Y1 : y<1) : splitGivenUnion x y≤splitGivenUnion u y := by
  have xy : x*y<1 := (mul_le_of_le_one_left Y0 (XU.trans U1)).trans_lt Y1
  have uy : u*y<1 := (mul_le_of_le_one_left Y0 U1).trans_lt Y1
  unfold splitGivenUnion
  apply (div_le_div_iff₀ (sub_pos.mpr xy) (sub_pos.mpr uy)).2
  have L := mul_nonneg (sub_nonneg.mpr XU) (sq_nonneg (1-y))
  nlinarith only [L]

private theorem split_ref_comm (x y : ℝ) : splitGivenUnion x y=splitGivenUnion y x := by
  unfold splitGivenUnion
  congr 1 <;> ring

theorem actual_split_reference_bound {x y U ε : ℝ}
    (X : x∈Icc (0:ℝ) U) (Y : y∈Icc (0:ℝ) ε) (U1 : U<1) (E1 : ε<1) :
    splitGivenUnion x y ≤ splitGivenUnion U ε := by
  have P := split_ref_mono_left X.1 X.2 U1.le Y.1 (Y.2.trans_lt E1)
  have Q := split_ref_mono_left Y.1 Y.2 E1.le (X.1.trans X.2) U1
  rw [split_ref_comm y U,split_ref_comm ε U] at Q
  exact P.trans Q

theorem actual_menu_reference_below_cap :
    ((1/2:ℚ)≤rE 0.020 ∧ rE 0.020<0.9342 ∧ (0.925:ℚ)<0.9342) ∧
    ((1/2:ℚ)≤rE 0.005 ∧ rE 0.005<0.9350 ∧ (0.925:ℚ)<0.9350) ∧
    ((1/2:ℚ)≤rE 0.034 ∧ rE 0.034<0.9330 ∧ (0.925:ℚ)<0.9330) ∧
    ((1/2:ℚ)≤rE 0.055 ∧ rE 0.055<0.9328 ∧ (0.925:ℚ)<0.9328) := by
  norm_num [rE]

end References

end FranklV22YZExteriorPosting
#print axioms FranklV22YZExteriorPosting.actual_B3_binary_KL_overflow_charge
#print axioms FranklV22YZExteriorPosting.actual_split_reference_bound
#print axioms FranklV22YZExteriorPosting.actual_menu_reference_below_cap

