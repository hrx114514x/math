import Suite.FranklV22YZB22K5LowerTrial
import Suite.FranklV22YZActualTwoAxisCenter
import Suite.FranklV22YZEarlyDirectedFull

namespace FranklV22YZB22K5RationalTrial
open Real Set
open FranklV22YZB22Support (ell original_K4_right_trial_consumer)
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB22K5LowerTrial (extra extra_literal GHp literal_GH4p literal_phi0)
open FranklV22YZB22K4Endpoint (phi0E lambdaE t0)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZB18LiteralIdentity (W K0)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB18CountConvexity (first W_first pt vv)
open FranklV22YZB18CalibratedCountEndpoints (ellAt calibration)
open FranklV22YZB18SlopePrice (Da)
open FranklV22YZEarlyRawTransfer (sourceS sourceA)
open FranklV10MaskedCurvature (entropySlope)
open FranklV22YZB21K3CompactProgram (dhE actual_calibrated_slope_formula)
open FranklV22YZB21K3Mean (E val add sub mul div h c m q o z w2 w3 aE l)
open FranklV22YZEarlyActualJetProgram (opR)
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZActualTwoAxisCenter (centered centered_sound)
open FranklV22YZEarlyDirectedFull (left right box_cases)
local infixl:65 " +. " => add
local infixl:65 " -. " => sub
local infixl:70 " *. " => mul
local infixl:70 " /. " => div
set_option maxHeartbeats 2300000

noncomputable def F (v q p : ℝ) :=
  let t := (1-p)*v
  W (ell q) p t-φ (ell q) 0-p*GH5 q p-(1-p)*(first p (ell q) t)^2/(8*Da)

theorem genuine_rational_trial {v q p : ℝ} (Q : q∈Icc (0.700:ℝ) 0.800)
    (P : p∈Ioo (0:ℝ) 1) (V : v∈Ioo (0:ℝ) 1) (H : 0<F v q p) :
    GH5 q p<G sourceS q p := by
  let t := (1-p)*v
  have T : t∈Ioo (0:ℝ) (1-p) :=
    ⟨mul_pos (sub_pos.mpr P.2) V.1,mul_lt_of_lt_one_right (sub_pos.mpr P.2) V.2⟩
  have A := original_K4_right_trial_consumer ⟨by linarith [Q.1],Q.2⟩ P.1 le_rfl P T
  change (W (ell q) p t-(1-p)*(deriv (W (ell q) p) t)^2/(8*Da)-φ (ell q) 0)/p≤G sourceS q p at A
  rw [(W_first ⟨P.1.le,P.2⟩ T).deriv] at A
  apply lt_of_lt_of_le _ A
  apply (lt_div_iff₀ P.1).mpr
  change 0<W (ell q) p t-φ (ell q) 0-p*GH5 q p-(1-p)*(first p (ell q) t)^2/(8*Da) at H
  linarith only [H]

def tE (v : ℚ) := (o -. m) *. c v
def zz (v a : ℚ) := m +. c a *. tE v
def gradE (v : ℚ) := w2 *. c (1/4) *. dhE (zz v (1/4)) +.
  w3 *. c (1/8) *. dhE (zz v (1/8)) -. aE *. dhE (c v) -. lambdaE
def WE (v : ℚ) := w2 *. h (zz v (1/4)) +. w3 *. h (zz v (1/8)) -.
  aE *. ((o -. m) *. h (c v)) -. lambdaE *. tE v
def FE (v : ℚ) := WE v -. phi0E -. m *. GHp -.
  (o -. m) *. E.sq (gradE v) /. (c 8 *. (aE -. c 0.12875)) +. extra

theorem literal {v : ℚ} {p q : ℝ} (Q : q∈Icc (0.700:ℝ) 0.800) (P : p<1) :
    val p q (FE v)=F (v:ℝ) q p := by
  have S : sourceS∈Ioo (0:ℝ) 1 := by norm_num [sourceS]
  have V : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  change val p q (sub (sub (sub (WE v) phi0E) (mul m GHp)) _) + val p q extra = _
  rw [extra_literal Q]
  simp only [sub,mul,div,val,opR,FranklV22YZB21K3Mean.m,
    FranklV22YZB21K3Mean.o,FranklV22YZB21K3Mean.c,Rat.cast_ofScientific,Rat.cast_ofNat]
  rw [literal_phi0 Q,literal_GH4p Q]
  unfold F first W K0 pt vv ell
  dsimp only
  rw [show ((1-p)*(v:ℝ))/(1-p)=(v:ℝ) by field_simp [(sub_pos.mpr P).ne']]
  rw [actual_calibrated_slope_formula S V]
  simp only [val,WE,gradE,lambdaE,dhE,zz,tE,t0,
    FranklV22YZB21K3Mean.aE,FranklV22YZB21K3Mean.w2,FranklV22YZB21K3Mean.w3,
    FranklV22YZB21K3Mean.z,FranklV22YZB21K3Mean.o,FranklV22YZB21K3Mean.s,
    FranklV22YZB21K3Mean.c,FranklV22YZB21K3Mean.m,FranklV22YZB21K3Mean.q,
    add,sub,mul,div,h,l,opR,FranklV22YZB21K3Mean.l,
    FranklV22ShiftLateScalar.h_eq_bin,←FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
  unfold Da entropySlope calibration sourceA sourceS
  norm_num [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat] <;> ring

/-- Each rational trial is a candidate only. A true bit certifies the
actual directed score plus its curvature debt and domain conditions. -/
def pass (v : ℚ) (P Q : QInterval) : Bool :=
  if 0<v ∧ v<1 then
    match centered (FE v) P Q with
    | none => false
    | some J => decide (0<J.lo)
  else false

theorem pass_sound {v : ℚ} {P Q : QInterval} {p q : ℝ}
    (HP : Holds P p) (HQ : Holds Q q) (PR : p∈Ioo (0:ℝ) 1)
    (QR : q∈Icc (0.700:ℝ) 0.800) (OK : pass v P Q=true) :
    GH5 q p<G sourceS q p := by
  unfold pass at OK
  split at OK
  · next V =>
    cases H : centered (FE v) P Q with
    | none => simp [H] at OK
    | some J =>
      rw [H,decide_eq_true_eq] at OK
      have positive := (Rat.cast_pos.mpr OK).trans_le (centered_sound (FE v) P Q H HP HQ).1
      rw [literal QR PR.2] at positive
      exact genuine_rational_trial QR PR ⟨by exact_mod_cast V.1,by exact_mod_cast V.2⟩ positive
  · contradiction

end FranklV22YZB22K5RationalTrial
#print axioms FranklV22YZB22K5RationalTrial.pass_sound
