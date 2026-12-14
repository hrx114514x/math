import Suite.FranklV22YZB22K5Coefficient
import Suite.FranklV22YZEarlyDirectedFull
namespace FranklV22YZB22K5Endpoint
open Set Real
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZB22K5EntropyContact
open FranklV22YZB22K5Coefficient (literal_G1 lambdaE D1E)
open FranklV22YZB22K4Endpoint (literal_endpoint_ast marginE p0)
open FranklV22YZB22Support
open FranklV22YZB21K3Mean (E val add sub mul div c m q o l)
open FranklV22YZEarlyActualJetProgram (opR)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB19ActualCalibrationWindow (original_B19_calibration_window)
open FranklV22YZEarlyDirectedFull (left right box_cases)
local infixl:65 " +. " => add
local infixl:65 " -. " => sub
local infixl:70 " *. " => mul
local infixl:70 " /. " => div
set_option maxHeartbeats 2000000

def dE (x : E) : E := o +. (o -. x) *. l (o -. x) /. x

def endE : E := marginE -.
  (c 0.25 +. c 6.5 *. (q -. c 0.629)) *. E.sq (m -. p0) +.
  lambdaE *. (dE (c 0.9999) -. dE p0 -. D1E *. (m -. p0))

theorem lit {p q : ℝ} (Q : q∈Icc (0.700:ℝ) 0.800) :
    val p q endE = -φ (ell q) 0 -
      (baseG q+slopeG q*(p-q^2)-lambda5 q*(D 0.9999-D (q^2)-D1 (q^2)*(p-q^2))) := by
  have QR : q∈Icc (0.629:ℝ) 0.800 := ⟨by linarith [Q.1],Q.2⟩
  have Z : q^2≠0 := pow_ne_zero _ (by linarith [Q.1])
  simp only [endE,dE,lambdaE,D1E,p0,add,sub,mul,div,
    FranklV22YZB21K3Mean.q,FranklV22YZB21K3Mean.m,FranklV22YZB21K3Mean.c,
    FranklV22YZB21K3Mean.o,l,val,opR, literal_endpoint_ast QR]
  unfold GH4 coeff4 lambda5 D D1
  rw [if_neg Z,if_neg (by norm_num : (0.9999:ℝ)≠0)]
  norm_num [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
  ring

theorem D_lower {p : ℝ} (P : p∈Icc (0.9999:ℝ) 1) : D 0.9999 ≤ D p := by
  rcases eq_or_lt_of_le P.2 with H|H
  · rw [H,D_at_one]
    unfold D
    rw [if_neg (by norm_num : (0.9999:ℝ)≠0)]
    have L := log_nonpos (by norm_num : 0≤1-(0.9999:ℝ)) (by norm_num : 1-(0.9999:ℝ)≤1)
    have B := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num : 0≤1-(0.9999:ℝ)) L) (by norm_num : (0:ℝ)≤0.9999)
    linarith only [B]
  have Mono : MonotoneOn D (Icc (0.9999:ℝ) p) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x X
      exact (D_deriv ⟨by linarith [X.1],X.2.trans_lt H⟩).continuousAt.continuousWithinAt
    · intro x X
      have Y := interior_subset X
      exact (D_deriv ⟨by linarith [Y.1],Y.2.trans_lt H⟩).differentiableAt.differentiableWithinAt
    · intro x X
      have Y := interior_subset X
      have A : x∈Ioo (0:ℝ) 1 := ⟨by linarith [Y.1],Y.2.trans_lt H⟩
      rw [(D_deriv A).deriv]
      unfold D1
      apply div_nonneg _ (sq_nonneg _)
      have L := log_le_sub_one_of_pos (sub_pos.mpr A.2)
      linarith only [L]
  exact Mono ⟨le_rfl,P.1⟩ ⟨P.1,le_rfl⟩ P.1

open FranklV22YZB21K3Mean (jet jet_sound)
open FranklV22YZEarlyActualJet (Jet)
open FranklV22YZEarlyActualJetSourceBridge (liftSeeds fixed_seed moving_seed)
open FranklV22YZEarlyActualCenter (signed_line)
open FranklV22YZIntervals (point point_ok add_ok sub_ok)
open FranklV22YZEarlyActualJet (rmul rmul_ok)
def mid (I : QInterval) : ℚ := (I.lo+I.hi)/2
def centered (P I : QInterval) : Option QInterval := do
  let c := mid I
  let V ← jet (liftSeeds P 0) (liftSeeds (point c) 0) endE
  let D ← jet (liftSeeds P 0) (liftSeeds I 1) endE
  return FranklV22YZIntervals.add V.val (rmul D.der (FranklV22YZIntervals.sub I (point c)))

theorem centered_sound (P I : QInterval) {B : QInterval} (H : centered P I=some B)
    {p q : ℝ} (HP : Holds P p) (Q : Holds I q) : Holds B (val p q endE) := by
  have N : I.lo≤I.hi := by exact_mod_cast Q.1.trans Q.2
  let c := mid I
  have HQ : Holds I (c:ℝ) := by
    have J : I.lo≤c ∧ c≤I.hi := by dsimp [c,mid]; constructor <;> linarith only [N]
    exact ⟨by exact_mod_cast J.1,by exact_mod_cast J.2⟩
  unfold centered at H
  cases E : jet (liftSeeds P 0) (liftSeeds (point (mid I)) 0) endE with
  | none => simp [E] at H
  | some V =>
    cases F : jet (liftSeeds P 0) (liftSeeds I 1) endE with
    | none => simp [E,F] at H
    | some D =>
      simp [E,F] at H
      subst B
      have S := (jet_sound (fixed_seed HP (0:ℝ)) (fixed_seed (point_ok c) 0) endE E).1
      obtain ⟨d,HD,R⟩ := signed_line (fun u=>val p u endE) I D.der (c:ℝ) q HQ Q
        (fun u U=>(jet_sound (fixed_seed HP u) (moving_seed U) endE F).2)
      have J := rmul_ok HD (sub_ok Q (point_ok c))
      rw [show val p q endE=val p (c:ℝ) endE+d*(q-(c:ℝ)) by linarith only [R]]
      exact add_ok S J

def pass (P Q : QInterval) : Bool :=
  match centered P Q with
  | none => false
  | some J => decide (0<J.lo)

theorem pass_sound {P Q : QInterval} {p q : ℝ}
    (HP : Holds P p) (HQ : Holds Q q) (PR : p∈Icc (0.9999:ℝ) 1)
    (QR : q∈Icc (0.700:ℝ) 0.800) (OK : pass P Q=true) :
    GH5 q p<G sourceS q p := by
  unfold pass at OK
  cases H : centered P Q with
  | none => simp [H] at OK
  | some J =>
    rw [H,decide_eq_true_eq] at OK
    have V := (centered_sound P Q H HP HQ).1
    rw [lit QR] at V
    have B := (Rat.cast_pos.mpr OK).trans_le V
    have M : sourceS∈Icc (0.6112:ℝ) 0.640 := by norm_num [sourceS]
    have Q0 : q∈Icc (0.629:ℝ) 0.800 := ⟨by linarith [QR.1],QR.2⟩
    have L := original_B19_calibration_window M Q0
    have A := anchorG_antitone ⟨L.1.le,L.2.le⟩ (by linarith [PR.1] : 0<p) PR.2 (le_refl (1:ℝ))
    change (φ (ell q) 1-φ (ell q) 0)/1≤G sourceS q p at A
    rw [exact_right_envelope,zero_sub,div_one] at A
    have C := mul_le_mul_of_nonneg_left (D_lower PR) (show 0≤lambda5 q by unfold lambda5; linarith [QR.1])
    unfold GH5
    linarith only [A,B,C]

def cover (P : QInterval) : ℕ → QInterval → Bool
  | 0,Q => pass P Q
  | n+1,Q => pass P Q || (cover P n (left Q) && cover P n (right Q))

theorem cover_sound (n : ℕ) {P Q : QInterval} {p q : ℝ}
    (HP : Holds P p) (HQ : Holds Q q) (PR : p∈Icc (0.9999:ℝ) 1)
    (QR : q∈Icc (0.700:ℝ) 0.800) (OK : cover P n Q=true) :
    GH5 q p < G sourceS q p := by
  induction n generalizing Q with
  | zero => exact pass_sound HP HQ PR QR OK
  | succ n ih =>
    rw [cover] at OK
    rcases Bool.or_eq_true_iff.mp OK with T|T
    · exact pass_sound HP HQ PR QR T
    obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp T
    rcases box_cases HQ with L|R
    · exact ih L T
    · exact ih R U
end FranklV22YZB22K5Endpoint
#print axioms FranklV22YZB22K5Endpoint.cover_sound
