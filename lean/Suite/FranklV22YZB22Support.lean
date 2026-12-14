import Suite.FranklV22YZB19ActualJensen
import Suite.FranklV22YZB21ActualCountFitContact
import Suite.FranklV22YZB39ActualSlope
namespace FranklV22YZB22Support
open Real Set Filter
open scoped Topology
open FranklV22YZB18LiteralIdentity (W K0)
open FranklV22YZB18SlopePrice (Da edgeD)
open FranklV22YZB18CountConvexity (original_W_quadratic_support)
open FranklV22YZB18ActualCountEnvelope (φ actual_count_envelope_attained)
open FranklV22YZB19ActualJensen (actual_B19_count_envelope_concave)
open FranklV22YZB19ActualCalibrationWindow (sourceA_lower)
open FranklV22YZB19EdgeDerivative (g1 edgeW edgeW_deriv)
open FranklV22YZB19BranchJoin (after_join_is_edge)
open FranklV22YZB18CalibratedCountEndpoints (ellAt calibration actual_calibrated_zero_count)
open FranklV22YZB21ActualCountFitContact (original_calibrated_fit_positive_edge_slope)
open FranklV22YZB39ActualSlope (G anchored)
open FranklV22YZLateB18CountInterface (edge)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV10MaskedConstants (bitEntropy)

noncomputable def ell (q : ℝ) := ellAt sourceS q
noncomputable def baseG (q : ℝ) := G sourceS q (q^2)
noncomputable def slopeG (q : ℝ) := (g1 (ell q) (q^2)-baseG q)/q^2
noncomputable def coeff4 (q : ℝ) := 0.25+6.5*(q-0.629)
noncomputable def GH4 (q p : ℝ) :=
  baseG q+slopeG q*(p-q^2)-coeff4 q*(p-q^2)^2

theorem anchorG_antitone {l p r : ℝ} (L : l∈Icc (0.58:ℝ) 0.80)
    (P : 0<p) (PR : p≤r) (R : r≤1) :
    (φ l r-φ l 0)/r≤(φ l p-φ l 0)/p := by
  have RP := P.trans_le PR
  have a : 0≤1-p/r := sub_nonneg.mpr ((div_le_one RP).mpr PR)
  have b : 0≤p/r := div_nonneg P.le RP.le
  have H := (actual_B19_count_envelope_concave L).2
    (show (0:ℝ)∈Icc 0 1 by norm_num) (show r∈Icc 0 1 from ⟨RP.le,R⟩)
    a b (show (1-p/r)+p/r=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add] at H
  rw [div_mul_cancel₀ _ RP.ne'] at H
  apply (div_le_div_iff₀ RP P).mpr
  have K := mul_le_mul_of_nonneg_right H RP.le
  have E : (p/r)*r=p := div_mul_cancel₀ _ RP.ne'
  linear_combination K - (φ l r-φ l 0)*E

theorem exact_right_envelope {l : ℝ} : φ l 1=0 := by
  unfold φ
  simp [edge,W,K0,bitEntropy,FranklV10Coupling.entropyTerm]

theorem trial_lower {l p τ : ℝ} (P : p∈Ioo (0:ℝ) 1) (T : τ∈Ioo (0:ℝ) (1-p)) :
    W l p τ-(1-p)*(deriv (W l p) τ)^2/(8*Da)≤φ l p := by
  obtain ⟨t,U,_,H,_⟩ := actual_count_envelope_attained (ell:=l) P
  have S := original_W_quadratic_support (ell:=l) ⟨P.1.le,P.2⟩ T ⟨U.1.le,U.2.le⟩
  have A : 0<Da := by unfold Da; linarith only [sourceA_lower]
  have B := sub_pos.mpr P.2
  let d := deriv (W l p) τ
  have C : -((1-p)*d^2/(8*Da))≤d*(t-τ)+2*Da*((t-τ)^2/(1-p)) := by
    apply (mul_le_mul_right (show 0<8*Da*(1-p) by positivity)).mp
    have X : (1-p)*d^2/(8*Da)*(8*Da*(1-p))=((1-p)*d)^2 := by field_simp [A.ne']; ring
    have Y : ((t-τ)^2/(1-p))*(1-p)=(t-τ)^2 := div_mul_cancel₀ _ B.ne'
    rw [neg_mul,X]
    nlinarith only [sq_nonneg (4*Da*(t-τ)+(1-p)*d),congrArg (fun z : ℝ=>16*Da^2*z) Y]
  rw [←H]
  change W l p τ-(1-p)*d^2/(8*Da)≤W l p t
  linarith only [C,S]

theorem support_four_center_derivative {q : ℝ}
    (Q : q∈Icc (0.629:ℝ) 0.800) :
    HasDerivAt (G sourceS q) (slopeG q) (q^2) := by
  have M : sourceS∈Icc (0.6112:ℝ) 0.640 := by norm_num [sourceS]
  have P : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have PP : q^2∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos P.1,pow_lt_one₀ P.1.le P.2 two_ne_zero⟩
  have L : ell q<edgeD (√(q^2)) := by
    rw [sqrt_sq P.1.le]
    exact original_calibrated_fit_positive_edge_slope M Q
  have B : 0<1-q := sub_pos.mpr P.2
  have aux (a : ℝ) (A : a∈Icc (1/8:ℝ) (1/4)) :
      ContinuousAt (fun u:ℝ=>log ((1+(1-2*a)*u)/(2*a+(1-2*a)*u))) q := by
    have L := mul_nonneg (show 0≤1-2*a by linarith [A.2]) P.1.le
    have N : 0<2*a+(1-2*a)*q := by linarith [A.1]
    have R : 0<1+(1-2*a)*q := by linarith
    exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.div
        (continuous_const.add (continuous_const.mul continuous_id)).continuousAt N.ne').log
      (div_pos R N).ne'
  have Z : ContinuousAt (fun u:ℝ=>log (u/(1-u))) q :=
    (continuous_id.continuousAt.div
      (continuous_const.sub continuous_id).continuousAt B.ne').log (div_pos P.1 B).ne'
  have CE : ContinuousAt edgeD q := by
    unfold edgeD
    exact (((continuousAt_const.mul Z).add continuousAt_const).add
      (continuousAt_const.mul (aux (1/4) (by norm_num)))).add
      (continuousAt_const.mul (aux (1/8) (by norm_num)))
  have C : ContinuousAt (fun p : ℝ=>edgeD (√p)) (q^2) := by
    have CE' : ContinuousAt edgeD (√(q^2)) := by rwa [sqrt_sq P.1.le]
    exact CE'.comp continuous_sqrt.continuousAt
  have En : ∀ᶠ p in 𝓝 (q^2), φ (ell q) p=edgeW (ell q) p := by
    filter_upwards [Ioo_mem_nhds PP.1 PP.2,(continuousAt_const (y:=ell q)).eventually_lt C L] with t T Y
    exact after_join_is_edge T Y.le
  have D := (edgeW_deriv (ell:=ell q) PP).congr_of_eventuallyEq En
  have J := (D.sub_const (φ (ell q) 0)).div (hasDerivAt_id (q^2)) PP.1.ne'
  convert J using 1
  simp only [slopeG,baseG,G,anchored,ell,id_eq,mul_one]
  field_simp [PP.1.ne']
  <;> ring
  <;> simp

theorem exact_support_four_contact {q : ℝ} :
    GH4 q (q^2)=G sourceS q (q^2) := by simp [GH4,baseG]


theorem original_K4_right_trial_consumer {q p r t : ℝ}
    (Q : q∈Icc (0.629:ℝ) 0.800) (P : 0<p) (PR : p≤r)
    (R : r∈Ioo (0:ℝ) 1) (T : t∈Ioo (0:ℝ) (1-r)) :
    (W (ell q) r t-(1-r)*(deriv (W (ell q) r) t)^2/(8*Da)-φ (ell q) 0)/r
      ≤ G sourceS q p := by
  have S : sourceS∈Icc (0.6112:ℝ) 0.640 := by norm_num [sourceS]
  have L := FranklV22YZB19ActualCalibrationWindow.original_B19_calibration_window S Q
  exact (div_le_div_of_nonneg_right (sub_le_sub_right (trial_lower R T) _) R.1.le).trans
    (anchorG_antitone ⟨L.1.le,L.2.le⟩ P PR R.2.le)

theorem original_K4_literal_lower_energy_contact {q : ℝ} :
    FranklV22YZB18LiteralIdentity.M*bitEntropy (q^2)+φ (ell q) 0+q^2*GH4 q (q^2) =
      FranklV22YZB18LiteralIdentity.M*bitEntropy (q^2)+φ (ell q) (q^2) := by
  by_cases Q0 : q=0
  · subst q
    simp
  rw [exact_support_four_contact]
  unfold G anchored ell
  rw [show q^2*((φ (ellAt sourceS q) (q^2)-φ (ellAt sourceS q) 0)/q^2)=
      φ (ellAt sourceS q) (q^2)-φ (ellAt sourceS q) 0 by
    rw [mul_comm,div_mul_cancel₀ _ (pow_ne_zero _ Q0)]]
  ring

end FranklV22YZB22Support
#print axioms FranklV22YZB22Support.anchorG_antitone
#print axioms FranklV22YZB22Support.trial_lower
#print axioms FranklV22YZB22Support.support_four_center_derivative
