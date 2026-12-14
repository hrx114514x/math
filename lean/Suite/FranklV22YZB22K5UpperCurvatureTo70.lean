import Suite.FranklV22YZB22K5ContactProgram
import Suite.FranklV22YZB22K5UpperFast

namespace FranklV22YZB22K5UpperCurvatureTo70
open Real Set
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZB22K5ContactProgram (curvE literal_curv_ast)
open FranklV22YZB22K5EntropyContact (GH5 D2 lambda5 original_K5_contact_from_paid_curvature)
open FranklV22YZB22K4Contact (edgeAnchorDD)
open FranklV22YZB22Support (ell)
open FranklV22YZB18SlopePrice (edgeD edgeD_mono)
open FranklV22YZB21ActualCountFitContact (original_calibrated_fit_positive_edge_slope)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZFastJet (fastCentered fastCentered_sound)
set_option maxHeartbeats 1500000

def missed (U Q : QInterval) : Bool :=
  decide (U.hi<Q.lo ∨ 0≤U.lo ∧ (0.70:ℚ)<U.lo^2)

theorem missed_sound {U Q : QInterval} {u q : ℝ} (HU : Holds U u) (HQ : Holds Q q)
    (L : q≤u) (R : u^2≤0.70) (H : missed U Q=true) : False := by
  have J : U.hi<Q.lo ∨ 0≤U.lo ∧ (0.70:ℚ)<U.lo^2 := of_decide_eq_true H
  rcases J with A|⟨A,B⟩
  · exact (not_lt_of_ge (HQ.1.trans (L.trans HU.2))) (by exact_mod_cast A)
  · have A' : (0:ℝ)≤(U.lo:ℝ) := by exact_mod_cast A
    have B' : (0.70:ℝ)<(U.lo:ℝ)^2 := by
      simpa only [Rat.cast_pow,Rat.cast_ofScientific] using (Rat.cast_lt (K:=ℝ)).mpr B
    have C := (sq_le_sq₀ A' (A'.trans HU.1)).mpr HU.1
    exact (not_lt_of_ge (C.trans R)) B'

def tile (U Q : QInterval) : Bool :=
  missed U Q || (match fastCentered curvE U Q with
    | none => false
    | some J => decide (0<J.lo))

def cover : ℕ→QInterval→QInterval→Bool
  | 0,U,Q=>tile U Q
  | n+1,U,Q=>tile U Q ||
    if U.hi-U.lo≤Q.hi-Q.lo then cover n U (left Q) && cover n U (right Q)
    else cover n (left U) Q && cover n (right U) Q

theorem tile_sound {U Q : QInterval} {u q : ℝ} (HU : Holds U u) (HQ : Holds Q q)
    (UR : u∈Ioo (0:ℝ) 1) (QR : q∈Icc (0.700:ℝ) 0.800)
    (L : q≤u) (R : u^2≤0.70) (H : tile U Q=true) :
    0<edgeAnchorDD q (u^2)+lambda5 q*D2 (u^2) := by
  rcases Bool.or_eq_true_iff.mp H with M|T
  · exact False.elim (missed_sound HU HQ L R M)
  cases E : fastCentered curvE U Q with
  | none => simp [E] at T
  | some J =>
    have B : 0<J.lo := by simpa [E] using T
    have A := (Rat.cast_pos.mpr B).trans_le (fastCentered_sound curvE U Q E HU HQ).1
    rw [literal_curv_ast UR QR] at A
    exact pos_of_mul_pos_right A ((pow_nonneg (sq_nonneg u) _) : 0≤(u^2)^3)

theorem cover_sound (n : ℕ) {U Q : QInterval} {u q : ℝ} (HU : Holds U u) (HQ : Holds Q q)
    (UR : u∈Ioo (0:ℝ) 1) (QR : q∈Icc (0.700:ℝ) 0.800)
    (L : q≤u) (R : u^2≤0.70) (H : cover n U Q=true) :
    0<edgeAnchorDD q (u^2)+lambda5 q*D2 (u^2) := by
  induction n generalizing U Q with
  | zero => exact tile_sound HU HQ UR QR L R H
  | succ n ih =>
    rw [cover] at H
    rcases Bool.or_eq_true_iff.mp H with A|B
    · exact tile_sound HU HQ UR QR L R A
    split at B
    · obtain ⟨A,C⟩ := Bool.and_eq_true_iff.mp B
      rcases box_cases HQ with X|X
      · exact ih HU X A
      · exact ih HU X C
    · obtain ⟨A,C⟩ := Bool.and_eq_true_iff.mp B
      rcases box_cases HU with X|X
      · exact ih X HQ A
      · exact ih X HQ C

theorem from_upper_curvature {p q : ℝ} (Q : q∈Icc (0.700:ℝ) 0.800)
    (P : p∈Icc (q^2) 0.70)
    (C : ∀ z∈Icc (q^2) 0.70, 0≤edgeAnchorDD q z+lambda5 q*D2 z) :
    GH5 q p≤G sourceS q p := by
  have Z : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have L : (0:ℝ)<q^2 := sq_pos_of_pos Z.1
  have R : q^2≤0.70 := P.1.trans P.2
  have M : sourceS∈Icc (0.6112:ℝ) 0.640 := by norm_num [sourceS]
  have E := original_calibrated_fit_positive_edge_slope M ⟨by linarith [Q.1],Q.2⟩
  refine original_K5_contact_from_paid_curvature Q
    (fun z Z' => ⟨L.trans_le Z'.1,Z'.2.trans_lt (by norm_num)⟩) ⟨le_rfl,R⟩ P ?_ C
  intro z Z'
  have V : √z∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr (L.trans_le Z'.1),
    by simpa using sqrt_lt_sqrt (L.trans_le Z'.1).le (Z'.2.trans_lt (by norm_num : (0.70:ℝ)<1))⟩
  have Y : q≤√z := by simpa only [sqrt_sq Z.1.le] using sqrt_le_sqrt Z'.1
  exact E.le.trans (edgeD_mono Z V Y)

end FranklV22YZB22K5UpperCurvatureTo70
#print axioms FranklV22YZB22K5UpperCurvatureTo70.cover_sound
#print axioms FranklV22YZB22K5UpperCurvatureTo70.from_upper_curvature
