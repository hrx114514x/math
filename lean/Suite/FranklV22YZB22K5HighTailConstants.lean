import Suite.FranklV22YZB22K5UpperDirectDerivative

namespace FranklV22YZB22K5HighTailConstants
open Real Set
open FranklV22YZIntervals (QInterval Holds point point_ok)
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZFastJet (fastCentered fastCentered_sound)
open FranklV22YZB21K3Mean (E val h l add sub mul div)
open FranklV22YZB22K4Endpoint (lambdaE phi0E G1E t0)
open FranklV22YZB22K5Coefficient (literal_G1 D1E)
open FranklV22YZB22K5UpperDirectDerivative (lam literal_D1_center)
open FranklV22YZB22K5EntropyContact (lambda5 D1)
open FranklV22YZB22K5OffContact (literal_phi0)
open FranklV22YZB22Support (ell slopeG)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB18CalibratedCountEndpoints (ellAt calibration)
open FranklV22YZB21K3CompactProgram (dhE actual_calibrated_slope_formula)
open FranklV22YZEarlyActualJetProgram (opR)
open FranklV22YZEarlyRawTransfer (sourceS sourceA)
open FranklV10MaskedCurvature (entropySlope)
set_option maxHeartbeats 1400000

theorem literal_l {x q : ℝ} (Q : q∈Icc (0.700:ℝ) 0.800) :
    val x q lambdaE=ell q := by
  have S : sourceS∈Ioo (0:ℝ) 1 := by norm_num [sourceS]
  have V : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  unfold ell
  rw [actual_calibrated_slope_formula S V]
  simp only [val,lambdaE,t0,dhE,
    FranklV22YZB21K3Mean.aE,FranklV22YZB21K3Mean.w2,FranklV22YZB21K3Mean.w3,
    FranklV22YZB21K3Mean.z,FranklV22YZB21K3Mean.o,FranklV22YZB21K3Mean.s,
    FranklV22YZB21K3Mean.c,FranklV22YZB21K3Mean.q,
    add,sub,mul,div,h,l,opR,FranklV22ShiftLateScalar.h_eq_bin,
    ←FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
  unfold entropySlope calibration sourceA sourceS
  norm_num [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
  <;> ring

def shiftE : E := add G1E (mul lam D1E)
theorem literal_shift {x q : ℝ} (H : q∈Icc (0.700:ℝ) 0.800) :
    val x q shiftE=slopeG q+lambda5 q*D1 (q^2) := by
  have L : val x q lam=lambda5 q := by
    unfold lam lambda5
    simp only [val,FranklV22YZB21K3Mean.c,FranklV22YZB21K3Mean.q,add,mul,sub,opR]
    norm_num
  change val x q G1E+val x q lam*val x q D1E=_
  rw [literal_G1 H,L,literal_D1_center]

@[irreducible] def leftBound (Q : QInterval) : Option QInterval := fastCentered lambdaE (point (1/2)) Q
@[irreducible] def midBound (Q : QInterval) : Option QInterval := fastCentered phi0E (point (1/2)) Q
@[irreducible] def rightBound (Q : QInterval) : Option QInterval := fastCentered shiftE (point (1/2)) Q

def combine : Option QInterval → Option QInterval → Option QInterval →
    Option (QInterval×QInterval×QInterval)
  | some A, some B, some C => some (A,B,C)
  | _, _, _ => none

@[irreducible] def score (Q : QInterval) : Option (QInterval×QInterval×QInterval) :=
  combine (leftBound Q) (midBound Q) (rightBound Q)

def tile (Q : QInterval) : Bool :=
  match score Q with
  | none => false
  | some (A,B,C) => decide (A.hi≤0.75 ∧ B.hi≤ -0.49 ∧ -1.48≤C.lo)

def cover : ℕ→QInterval→Bool
  | 0,Q=>tile Q
  | n+1,Q=>tile Q || (cover n (left Q) && cover n (right Q))

set_option maxRecDepth 7000 in
theorem tile_sound {Q : QInterval} {q : ℝ} (HQ : Holds Q q)
    (QR : q∈Icc (0.700:ℝ) 0.800) (T : tile Q=true) :
    ell q≤0.75 ∧ φ (ell q) 0≤ -0.49 ∧ -1.48≤slopeG q+lambda5 q*D1 (q^2) := by
  unfold tile at T
  cases J : leftBound Q with
  | none => rw [score,J] at T; simp only [combine, Bool.false_eq_true] at T
  | some A =>
    cases K : midBound Q with
    | none => rw [score,J,K] at T; simp only [combine, Bool.false_eq_true] at T
    | some B =>
      cases E : rightBound Q with
      | none => rw [score,J,K,E] at T; simp only [combine, Bool.false_eq_true] at T
      | some C =>
        have SC : score Q=some (A,B,C) := by
          rw [score,J,K,E]; rfl
        rw [SC] at T
        have W : A.hi≤(0.75:ℚ) ∧ B.hi≤(-0.49:ℚ) ∧ (-1.48:ℚ)≤C.lo :=
          of_decide_eq_true T
        have AJ := (fastCentered_sound lambdaE (point (1/2)) Q (by rw [leftBound] at J; exact J) (point_ok _) HQ).2
        have BK := (fastCentered_sound phi0E (point (1/2)) Q (by rw [midBound] at K; exact K) (point_ok _) HQ).2
        have CE := (fastCentered_sound shiftE (point (1/2)) Q (by rw [rightBound] at E; exact E) (point_ok _) HQ).1
        rw [literal_l QR] at AJ
        rw [literal_phi0 QR] at BK
        rw [literal_shift QR] at CE
        have A' : (A.hi:ℝ)≤0.75 := by
          simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K:=ℝ)).mpr W.1
        have B' : (B.hi:ℝ)≤ -0.49 := by
          simpa only [Rat.cast_neg,Rat.cast_ofScientific] using (Rat.cast_le (K:=ℝ)).mpr W.2.1
        have C' : (-1.48:ℝ)≤(C.lo:ℝ) := by
          simpa only [Rat.cast_neg,Rat.cast_ofScientific] using (Rat.cast_le (K:=ℝ)).mpr W.2.2
        exact ⟨AJ.trans A', BK.trans B',C'.trans CE⟩

theorem cover_sound (n : ℕ) {Q : QInterval} {q : ℝ} (HQ : Holds Q q)
    (QR : q∈Icc (0.700:ℝ) 0.800) (T : cover n Q=true) :
    ell q≤0.75 ∧ φ (ell q) 0≤ -0.49 ∧ -1.48≤slopeG q+lambda5 q*D1 (q^2) := by
  induction n generalizing Q with
  | zero => exact tile_sound HQ QR T
  | succ n ih =>
    rw [cover] at T
    rcases Bool.or_eq_true_iff.mp T with A|B
    · exact tile_sound HQ QR A
    obtain ⟨A,C⟩ := Bool.and_eq_true_iff.mp B
    rcases box_cases HQ with H|H
    · exact ih H A
    · exact ih H C

def Qb : QInterval := ⟨0.700,0.800⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem exact_constants : cover 10 Qb=true := by native_decide

theorem actual_high_tail_constants {q : ℝ} (Q : q∈Icc (0.700:ℝ) 0.800) :
    ell q≤0.75 ∧ φ (ell q) 0≤ -0.49 ∧ -1.48≤slopeG q+lambda5 q*D1 (q^2) := by
  exact cover_sound 10 ⟨by exact_mod_cast Q.1,by exact_mod_cast Q.2⟩ Q exact_constants

end FranklV22YZB22K5HighTailConstants
#print axioms FranklV22YZB22K5HighTailConstants.actual_high_tail_constants
