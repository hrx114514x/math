import Suite.FranklV22YZB22K5HighTailConstants
import Suite.FranklV22YZB22K5HighTail095Entropy

namespace FranklV22YZB22K5HighTail095Constants
open Set
open FranklV22YZIntervals (QInterval Holds point point_ok)
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZFastJet (fastCentered fastCentered_sound)
open FranklV22YZB21K3Mean (E val add sub mul c)
open FranklV22YZEarlyActualJetProgram (opR)
open FranklV22YZB22K4Endpoint (lambdaE phi0E)
open FranklV22YZB22K5UpperDirectDerivative (lam)
open FranklV22YZB22K5HighTailConstants (shiftE literal_l literal_shift)
open FranklV22YZB22K5OffContact (literal_phi0)
open FranklV22YZB22K5EntropyContact (D1 lambda5 GH5)
open FranklV22YZB22Support (ell slopeG)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZB22K5HighTail095Entropy (actual_K5_high_tail_095_with_constants)
local infixl:65 " +. " => add
local infixl:65 " -. " => sub
local infixl:70 " *. " => mul
set_option maxHeartbeats 1500000

def marginE : E :=
  c 0.87125 *. (c 2.99 +. c 1.073375) -. c 0.04118 -. lambdaE -. phi0E -.
    lam *. c 2.99 +. shiftE

theorem literal_margin {u q : ℝ} (Q : q∈Icc (0.700:ℝ) 0.800) :
    val u q marginE=0.87125*(2.99+1.073375)-0.04118-ell q-φ (ell q) 0-
      lambda5 q*2.99+(slopeG q+lambda5 q*D1 (q^2)) := by
  have L : val u q lam=lambda5 q := by
    unfold lam lambda5
    simp only [val,c,FranklV22YZB21K3Mean.q,add,mul,sub,opR]
    norm_num
  unfold marginE
  simp only [val,add,sub,mul,c,opR]
  rw [literal_l Q,literal_phi0 Q,L,literal_shift Q]
  norm_num

@[irreducible] def leftBound (Q : QInterval) : Option QInterval := fastCentered lambdaE (point (1/2)) Q
@[irreducible] def midBound (Q : QInterval) : Option QInterval := fastCentered shiftE (point (1/2)) Q
@[irreducible] def rightBound (Q : QInterval) : Option QInterval := fastCentered marginE (point (1/2)) Q

def combine : Option QInterval → Option QInterval → Option QInterval →
    Option (QInterval×QInterval×QInterval)
  | some A, some B, some C => some (A,B,C)
  | _, _, _ => none

@[irreducible] def score (Q : QInterval) : Option (QInterval×QInterval×QInterval) :=
  combine (leftBound Q) (midBound Q) (rightBound Q)

def tile (Q : QInterval) : Bool :=
  match score Q with
  | none => false
  | some (A,B,C) => decide (0≤A.lo ∧ B.hi≤0 ∧ 0<C.lo)

def cover : ℕ→QInterval→Bool
  | 0,Q=>tile Q
  | n+1,Q=>tile Q || (cover n (left Q) && cover n (right Q))

set_option maxRecDepth 7000 in
theorem tile_sound {Q : QInterval} {q : ℝ} (HQ : Holds Q q)
    (QR : q∈Icc (0.700:ℝ) 0.800) (T : tile Q=true) :
    0≤ell q ∧ slopeG q+lambda5 q*D1 (q^2)≤0 ∧
        0<0.87125*(2.99+1.073375)-0.04118-ell q-φ (ell q) 0-
        lambda5 q*2.99+(slopeG q+lambda5 q*D1 (q^2)) := by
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
        have SC : score Q=some (A,B,C) := by rw [score,J,K,E]; rfl
        rw [SC] at T
        have W : 0≤A.lo ∧ B.hi≤0 ∧ 0<C.lo := of_decide_eq_true T
        have JA := (fastCentered_sound lambdaE (point (1/2)) Q (by rw [leftBound] at J; exact J) (point_ok _) HQ).1
        have KB := (fastCentered_sound shiftE (point (1/2)) Q (by rw [midBound] at K; exact K) (point_ok _) HQ).2
        have EC := (fastCentered_sound marginE (point (1/2)) Q (by rw [rightBound] at E; exact E) (point_ok _) HQ).1
        rw [literal_l QR] at JA
        rw [literal_shift QR] at KB
        rw [literal_margin QR] at EC
        exact ⟨(by exact_mod_cast W.1 : (0:ℝ)≤(A.lo:ℝ)).trans JA,
          KB.trans (by exact_mod_cast W.2.1),
          (Rat.cast_pos.mpr W.2.2).trans_le EC⟩

theorem cover_sound (n : ℕ) {Q : QInterval} {q : ℝ} (HQ : Holds Q q)
    (QR : q∈Icc (0.700:ℝ) 0.800) (T : cover n Q=true) :
    0≤ell q ∧ slopeG q+lambda5 q*D1 (q^2)≤0 ∧
        0<0.87125*(2.99+1.073375)-0.04118-ell q-φ (ell q) 0-
        lambda5 q*2.99+(slopeG q+lambda5 q*D1 (q^2)) := by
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
set_option maxRecDepth 12500 in
set_option maxHeartbeats 4000000 in
theorem exact_coupled_margin : cover 10 Qb=true := by native_decide

theorem actual_K5_high_tail_all_fit_095 {p q : ℝ} (P : p∈Icc (0.95:ℝ) 1)
    (Q : q∈Icc (0.700:ℝ) 0.800) : GH5 q p < G sourceS q p := by
  obtain ⟨L,S,F⟩ := cover_sound 10 ⟨by exact_mod_cast Q.1,by exact_mod_cast Q.2⟩ Q exact_coupled_margin
  exact actual_K5_high_tail_095_with_constants P Q L S F

end FranklV22YZB22K5HighTail095Constants
#print axioms FranklV22YZB22K5HighTail095Constants.actual_K5_high_tail_all_fit_095
