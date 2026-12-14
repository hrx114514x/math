import Suite.FranklV22YZB22K5Coefficient
namespace FranklV22YZB22K5LowerTrial
open Real Set
open FranklV22YZB22Support (ell GH4 original_K4_right_trial_consumer)
open FranklV22YZB22K5EntropyContact (GH5 D D1 D_at_zero lambda5)
open FranklV22YZB22K5Coefficient (D1E)
open FranklV22YZB21K3Mean (l)
open FranklV22YZB22K4Endpoint (literal_endpoint_ast phi0E lambdaE t0 G0E G1E)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZB18LiteralIdentity (W K0)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB18CountConvexity (first W_first pt vv)
open FranklV22YZB18CalibratedCountEndpoints (ellAt calibration calibration_legal actual_calibrated_zero_count)
open FranklV22YZB18SlopePrice (Da)
open FranklV22YZEarlyRawTransfer (sourceS sourceA)
open FranklV10MaskedCurvature (entropySlope)
open FranklV22YZB21K3CompactProgram (dhE actual_calibrated_slope_formula)
open FranklV22YZB21K3Mean (E val jet jet_sound add sub mul div h c m q o z w2 w3 aE)
open FranklV22YZEarlyActualJetProgram (opR)
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZEarlyActualJet (Jet)
open FranklV22YZEarlyActualJetSourceBridge (liftSeeds fixed_seed moving_seed)
local infixl:65 " +. " => add
local infixl:65 " -. " => sub
local infixl:70 " *. " => mul
local infixl:70 " /. " => div
set_option maxHeartbeats 2300000

theorem literal_phi0 {u q : ℝ} (Q : q∈Icc (0.700:ℝ) 0.800) :
    val u q phi0E=φ (ell q) 0 := by
  have S : sourceS∈Ioo (0:ℝ) 1 := by norm_num [sourceS]
  have V : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  unfold ell
  rw [←(actual_calibrated_zero_count sourceS q 0 S V (by norm_num)).1,
      actual_calibrated_slope_formula S V]
  simp only [val,phi0E,lambdaE,dhE,FranklV22YZB22K4Endpoint.t0,
    FranklV22YZB21K3Mean.aE,FranklV22YZB21K3Mean.w2,FranklV22YZB21K3Mean.w3,
    FranklV22YZB21K3Mean.z,FranklV22YZB21K3Mean.o,FranklV22YZB21K3Mean.s,FranklV22YZB21K3Mean.c,
    FranklV22YZB21K3Mean.q,add,sub,mul,div,h,FranklV22YZB21K3Mean.l,opR,
    FranklV22ShiftLateScalar.h_eq_bin,←FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
  unfold W K0 entropySlope calibration sourceA sourceS
  norm_num [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]


noncomputable def trial (q p : ℝ) := (1-p)*calibration sourceS q
noncomputable def F (q p : ℝ) :=
  W (ell q) p (trial q p)-φ (ell q) 0-p*GH5 q p-
    (1-p)*(first p (ell q) (trial q p))^2/(8*Da)

theorem legal_trial {q p : ℝ} (Q : q∈Icc (0.700:ℝ) 0.800) (P : p<1) :
    trial q p∈Ioo (0:ℝ) (1-p) := by
  have S : sourceS∈Ioo (0:ℝ) 1 := by norm_num [sourceS]
  have V : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have H := calibration_legal S V
  exact ⟨mul_pos (sub_pos.mpr P) H.1,mul_lt_of_lt_one_right (sub_pos.mpr P) H.2⟩

theorem true_zero_cancellation {q : ℝ} (Q : q∈Icc (0.700:ℝ) 0.800) :
    F q 0=0 := by
  have S : sourceS∈Ioo (0:ℝ) 1 := by norm_num [sourceS]
  have V : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have A := (actual_calibrated_zero_count sourceS q 0 S V (by norm_num)).1
  have D : first 0 (ell q) (calibration sourceS q)=0 := by
    unfold first pt vv ell
    rw [actual_calibrated_slope_formula S V]
    simp only [zero_add,sub_zero,div_one,sub_self]
  unfold F trial ell at ⊢
  simp only [sub_zero,one_mul,zero_mul,A,sub_self]
  rw [show first 0 (ellAt sourceS q) (calibration sourceS q)=0 from D]
  simp

theorem original_K5_lower_trial_positive {q p : ℝ} (Q : q∈Icc (0.700:ℝ) 0.800)
    (P : p∈Ioo (0:ℝ) 1) (H : 0<F q p) : GH5 q p<G sourceS q p := by
  have S : sourceS∈Ioo (0:ℝ) 1 := by norm_num [sourceS]
  have V : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have A := original_K4_right_trial_consumer ⟨by linarith [Q.1],Q.2⟩ P.1 le_rfl P (legal_trial Q P.2)
  change (W (ell q) p (trial q p)-(1-p)*(deriv (W (ell q) p) (trial q p))^2/(8*Da)-
    φ (ell q) 0)/p ≤ G sourceS q p at A
  rw [(W_first ⟨P.1.le,P.2⟩ (legal_trial Q P.2)).deriv] at A
  apply lt_of_lt_of_le _ A
  apply (lt_div_iff₀ P.1).mpr
  unfold F at H
  linarith only [H]

def tE := (o -. m) *. t0
def zz (a : ℚ) := m +. c a *. tE
def GHp := G0E +. G1E *. (m -. E.sq q) -.
  (c 0.25 +. c 6.5 *. (q -. c 0.629)) *. E.sq (m -. E.sq q)
def gradE := w2 *. c (1/4) *. dhE (zz (1/4)) +.
  w3 *. c (1/8) *. dhE (zz (1/8)) -. aE *. dhE t0 -. lambdaE
def WE := w2 *. h (zz (1/4)) +. w3 *. h (zz (1/8)) -.
  aE *. ((o -. m) *. h t0) -. lambdaE *. tE
theorem literal_GH4p {p q : ℝ} (Q : q∈Icc (0.700:ℝ) 0.800) :
    val p q GHp=GH4 q p := by
  have A := literal_endpoint_ast (p:=p) ⟨by linarith [Q.1],Q.2⟩
  have EQ : val p q FranklV22YZB22K4Endpoint.marginE =
      -val p q phi0E-val p q GHp := by
    simp only [FranklV22YZB22K4Endpoint.marginE,FranklV22YZB22K4Endpoint.p0,GHp,
      add,sub,mul,FranklV22YZB21K3Mean.m,FranklV22YZB21K3Mean.q,FranklV22YZB21K3Mean.c,
      val,opR,Rat.cast_zero,zero_sub]
  rw [EQ,literal_phi0 Q] at A
  linarith only [A]

theorem mul_D (p : ℝ) : p*D p=p+(1-p)*log (1-p) := by
  rcases eq_or_ne p 0 with rfl|H
  · simp [D]
  · rw [D,if_neg H]
    field_simp

def lam := c 0.505 +. c 2.25 *. (q -. c 0.700)
def dCenter := o +. (o -. E.sq q) *. l (o -. E.sq q) /. E.sq q
def dp := m +. (o -. m) *. l (o -. m)
def extra := lam *. (dp -. m *. (dCenter +. D1E *. (m -. E.sq q))) -.
  m *. ((c 0.25 +. c 6.5 *. (q -. c 0.629)) *. E.sq (m -. E.sq q))
def FE := WE -. phi0E -. m *. GHp -. 
  (o -. m) *. E.sq gradE /. (c 8 *. (aE -. c 0.12875)) +. extra

theorem extra_literal {p q : ℝ} (Q : q∈Icc (0.700:ℝ) 0.800) :
    val p q extra = p*GH4 q p-p*GH5 q p := by
  have Z : q^2≠0 := pow_ne_zero _ (by linarith [Q.1])
  simp only [extra,lam,dCenter,dp,D1E,add,sub,mul,div,
    FranklV22YZB21K3Mean.q,FranklV22YZB21K3Mean.m,FranklV22YZB21K3Mean.c,
    FranklV22YZB21K3Mean.o,l,val,opR]
  unfold GH4 GH5 FranklV22YZB22Support.coeff4 lambda5 D1
  rw [show D (q^2)=1+(1-q^2)*log (1-q^2)/(q^2) by rw [D,if_neg Z]]
  have M := mul_D p
  norm_num [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
  linear_combination -(0.505+2.25*(q-0.700))*M

theorem literal_trial_margin {p q : ℝ} (Q : q∈Icc (0.700:ℝ) 0.800) (P : p<1) :
    val p q FE=F q p := by
  have S : sourceS∈Ioo (0:ℝ) 1 := by norm_num [sourceS]
  have V : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  change val p q (sub (sub (sub WE phi0E) (mul m GHp)) _) + val p q extra = _
  rw [extra_literal Q]
  simp only [sub,mul,div,val,opR,FranklV22YZB21K3Mean.m,
    FranklV22YZB21K3Mean.o,FranklV22YZB21K3Mean.c,Rat.cast_ofScientific,Rat.cast_ofNat]
  rw [literal_phi0 Q,literal_GH4p Q]
  unfold F first W K0 pt vv ell
  rw [show trial q p/(1-p)=calibration sourceS q by
    unfold trial
    field_simp [(sub_pos.mpr P).ne']]
  rw [actual_calibrated_slope_formula S V]
  simp only [val,WE,gradE,lambdaE,dhE,zz,tE,t0,
    FranklV22YZB21K3Mean.aE,FranklV22YZB21K3Mean.w2,FranklV22YZB21K3Mean.w3,
    FranklV22YZB21K3Mean.z,FranklV22YZB21K3Mean.o,FranklV22YZB21K3Mean.s,
    FranklV22YZB21K3Mean.c,FranklV22YZB21K3Mean.m,FranklV22YZB21K3Mean.q,
    add,sub,mul,div,h,FranklV22YZB21K3Mean.l,opR,
    FranklV22ShiftLateScalar.h_eq_bin,←FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
  unfold trial Da entropySlope calibration sourceA sourceS
  norm_num [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
  ring

end FranklV22YZB22K5LowerTrial
#print axioms FranklV22YZB22K5LowerTrial.true_zero_cancellation
#print axioms FranklV22YZB22K5LowerTrial.original_K5_lower_trial_positive
#print axioms FranklV22YZB22K5LowerTrial.literal_trial_margin
