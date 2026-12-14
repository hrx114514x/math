import Suite.FranklV22YZB18CountSupport
import Suite.FranklV22YZB18SlopePriceFull

namespace FranklV22YZB18CountMinimizer
open Real Set Finset
open FranklV22YZEarlyRawTransfer (sourceA)
open FranklV22YZB18LiteralIdentity (W)
open FranklV22YZB18CountConvexity
open FranklV22YZB18SlopePrice (Da sourceA_gt_twice_trigger)
open FranklV10MaskedCurvature (entropySlope)
open FranklV22YZLateB18CountInterface (edge)

theorem slope_antitone {u v : ℝ} (U : u∈Ioo (0:ℝ) 1) (V : v∈Ioo (0:ℝ) 1) (H : u≤v) :
    entropySlope v≤entropySlope u := by
  unfold entropySlope
  exact sub_le_sub (log_le_log (sub_pos.mpr V.2) (sub_le_sub_left H 1)) (log_le_log U.1 H)

theorem upper_count_not_minimizer {b ell : ℝ} (B : b∈Ioo (0:ℝ) 1) :
    ∃ t∈Icc (edge b) (1-b), W ell b t < W ell b (1-b) := by
  have b1 := sub_pos.mpr B.2
  have eas : 0<edge b ∧ edge b<1-b := by
    have U : √b ∈ Ioo (0:ℝ) 1 :=
      ⟨sqrt_pos.mpr B.1,by simpa only [sqrt_one] using sqrt_lt_sqrt B.1.le B.2⟩
    have X := sq_sqrt B.1.le
    have H := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) U.1) (sub_pos.mpr U.2)
    have Q := sq_pos_of_pos (sub_pos.mpr U.2)
    unfold edge
    constructor <;> nlinarith only [X,H,Q]
  let h4 := pt b (1/4) (1-b)
  let h8 := pt b (1/8) (1-b)
  let C := (0.03:ℝ)*(1/4)*entropySlope h4+0.97*(1/8)*entropySlope h8
  let H := (ell-C+1)/sourceA
  let s := exp H/(1+exp H)
  have S : s∈Ioo (0:ℝ) 1 := by
    have P := exp_pos H
    have Q : 0<1+exp H := by linarith
    exact ⟨div_pos P Q,(div_lt_one Q).mpr (by linarith)⟩
  let r := max s ((1+edge b/(1-b))/2)
  have r0 : 0<r := S.1.trans_le (le_max_left _ _)
  have r1 : r<1 := by
    apply max_lt S.2
    have Q := (div_lt_one b1).mpr eas.2
    linarith
  let t := (1-b)*r
  have T : t∈Ioo (0:ℝ) (1-b) := ⟨mul_pos b1 r0,by simpa using mul_lt_mul_of_pos_left r1 b1⟩
  have ET : edge b≤t := by
    have Q := (div_lt_one b1).mpr eas.2
    have R := (show (1+edge b/(1-b))/2≤r from le_max_right _ _)
    change edge b≤(1-b)*r
    rw [mul_comm]
    apply (div_le_iff₀ b1).mp
    linarith only [Q,R]
  have V : vv b t=r := by
    unfold vv t
    field_simp [b1.ne']
  have slope_s : entropySlope s = -H := by
    have D : 0<1+exp H := by linarith [exp_pos H]
    unfold entropySlope s
    rw [show 1-exp H/(1+exp H)=1/(1+exp H) by field_simp [D.ne'] <;> ring]
    rw [log_div one_ne_zero D.ne',log_div (exp_pos H).ne' D.ne',log_exp,log_one]
    ring
  have R := slope_antitone S ⟨r0,r1⟩ (le_max_left _ _)
  rw [slope_s,←V] at R
  have SA : 0 < sourceA := by linarith [sourceA_gt_twice_trigger]
  have PN4 : pt b (1/4) (1-b)∈Ioo (0:ℝ) 1 := by
    unfold pt
    exact ⟨by linarith [B.1],by linarith [B.2]⟩
  have PN8 : pt b (1/8) (1-b)∈Ioo (0:ℝ) 1 := by
    unfold pt
    exact ⟨by linarith [B.1],by linarith [B.2]⟩
  have L4 := slope_antitone (pt_legal ⟨B.1.le,B.2⟩ (by norm_num) T) PN4
    (show pt b (1/4) t≤pt b (1/4) (1-b) by unfold pt; linarith [T.2])
  have L8 := slope_antitone (pt_legal ⟨B.1.le,B.2⟩ (by norm_num) T) PN8
    (show pt b (1/8) t≤pt b (1/8) (1-b) by unfold pt; linarith [T.2])
  have D : 0 < deriv (W ell b) t := by
    rw [(W_first ⟨B.1.le,B.2⟩ T).deriv]
    have HH : sourceA*H = ell-C+1 := by
      unfold H
      field_simp [SA.ne']
    have LL := mul_le_mul_of_nonneg_left R SA.le
    rw [mul_neg,HH] at LL
    unfold C h4 h8 at LL
    unfold first
    linarith only [LL,L4,L8]
  have Wt := original_W_quadratic_support (ell:=ell) ⟨B.1.le,B.2⟩ T
    (show (1-b)∈Icc (0:ℝ) (1-b) from ⟨b1.le,le_rfl⟩)
  have Da0 : 0≤Da := sub_nonneg.mpr FranklV22YZLateS30RawAccount.sourceA_above_weighted_trigger
  have Q : 0≤2*Da*((1-b-t)^2/(1-b)) := by positivity
  exact ⟨t,⟨ET,T.2.le⟩,by linarith only [Wt,Q,mul_pos D (sub_pos.mpr T.2)]⟩

theorem continuous_W (ell b : ℝ) : Continuous (W ell b) := by
  have E : Continuous FranklV10MaskedConstants.bitEntropy := by
    rw [show FranklV10MaskedConstants.bitEntropy = Real.binEntropy from
      funext FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
    exact Real.binEntropy_continuous
  unfold W FranklV22YZB18LiteralIdentity.K0
  have H₁ : Continuous (fun t:ℝ=>0.03*FranklV10MaskedConstants.bitEntropy (b+1/4*t)) :=
    continuous_const.mul (E.comp (continuous_const.add (continuous_const.mul continuous_id)))
  have H₂ : Continuous (fun t:ℝ=>0.97*FranklV10MaskedConstants.bitEntropy (b+1/8*t)) :=
    continuous_const.mul (E.comp (continuous_const.add (continuous_const.mul continuous_id)))
  have H₃ : Continuous (fun t:ℝ=>sourceA*((1-b)*FranklV10MaskedConstants.bitEntropy (t/(1-b)))) :=
    continuous_const.mul (continuous_const.mul (E.comp (continuous_id.div_const _)))
  exact ((H₁.add H₂).sub H₃).sub (continuous_const.mul continuous_id)

theorem actual_count_minimizer_in_open_coarse {b ell : ℝ} (B : b∈Ioo (0:ℝ) 1) :
    ∃ τ∈Ioo (0:ℝ) (1-b), edge b≤τ ∧
      ∀ s∈Icc (edge b) (1-b), W ell b τ≤W ell b s := by
  have U : √b ∈ Ioo (0:ℝ) 1 :=
    ⟨sqrt_pos.mpr B.1,by simpa only [sqrt_one] using sqrt_lt_sqrt B.1.le B.2⟩
  have X := sq_sqrt B.1.le
  have H := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) U.1) (sub_pos.mpr U.2)
  have e0 : 0<edge b := by unfold edge; nlinarith only [X,H]
  obtain ⟨t,T,TL⟩ := upper_count_not_minimizer (ell:=ell) B
  obtain ⟨τ,TA,Min⟩ := (isCompact_Icc : IsCompact (Icc (edge b) (1-b))).exists_isMinOn
    ⟨t,T⟩ (continuous_W ell b).continuousOn
  have TU : τ<1-b := lt_of_le_of_ne TA.2 (fun E=>not_lt_of_ge (E ▸ Min T) TL)
  exact ⟨τ,⟨e0.trans_le TA.1,TU⟩,TA.1,fun _ S=>Min S⟩

end FranklV22YZB18CountMinimizer
#print axioms FranklV22YZB18CountMinimizer.upper_count_not_minimizer
#print axioms FranklV22YZB18CountMinimizer.actual_count_minimizer_in_open_coarse

