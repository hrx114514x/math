import Suite.FranklV22YZB22K4ContactProgram
namespace FranklV22YZB22K4OffContact
open Real Set
open FranklV22YZB22Support
open FranklV22YZB22K4Contact (edgeAnchor)
open FranklV22YZB22K4ContactProgram (WE enclose enclose_sound)
open FranklV22YZB22K4Endpoint (G0E G1E phi0E literal_endpoint_ast lambdaE)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB18LiteralIdentity (W K0)
open FranklV22YZB18SlopePrice (edgeD edgeD_mono Da)
open FranklV22YZB19BranchJoin (after_join_is_edge)
open FranklV22YZB19EdgeDerivative (edgeW)
open FranklV22YZB21ActualCountFitContact (original_calibrated_fit_positive_edge_slope)
open FranklV22YZB39ActualSlope (G anchored)
open FranklV22YZEarlyRawTransfer (sourceS sourceA)
open FranklV22YZB18CalibratedCountEndpoints (ellAt calibration actual_calibrated_zero_count)
open FranklV22YZB21K3CompactProgram (actual_calibrated_slope_formula dhE)
open FranklV22YZB21K3Mean (E val add sub mul div h c m q o z w2 w3 aE)
open FranklV22YZEarlyActualJetProgram (opR)
open FranklV22YZIntervals (QInterval Holds)
open FranklV10MaskedCurvature (entropySlope)
local infixl:65 " +. " => add
local infixl:65 " -. " => sub
local infixl:70 " *. " => mul
local infixl:70 " /. " => div
set_option maxHeartbeats 2000000

theorem actual_edge_above_fit {q p : ℝ}
    (Q : q∈Icc (0.629:ℝ) 0.700) (P : p∈Ioo (0:ℝ) 1) (O : q^2≤p) :
    φ (ell q) p=edgeW (ell q) p := by
  have M : sourceS∈Icc (0.6112:ℝ) 0.640 := by norm_num [sourceS]
  have V : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have U : √p∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr P.1,by simpa using sqrt_lt_sqrt P.1.le P.2⟩
  have A : q≤√p := by simpa only [sqrt_sq V.1.le] using sqrt_le_sqrt O
  have B := original_calibrated_fit_positive_edge_slope M ⟨Q.1,Q.2.trans (by norm_num)⟩
  exact after_join_is_edge P (B.le.trans (edgeD_mono V U A))

/-- A trial proposed in the normalized count coordinate v is safe even
when it is below the fine lower edge, because the quadratic bound was
proved throughout the entire coarse interval. -/
theorem original_K4_normalized_trial_consumer {q p r v : ℝ}
    (Q : q∈Icc (0.629:ℝ) 0.700) (P : 0<p) (PR : p≤r)
    (R : r∈Ioo (0:ℝ) 1) (V : v∈Ioo (0:ℝ) 1) :
    let t := (1-r)*v
    (W (ell q) r t-(1-r)*(deriv (W (ell q) r) t)^2/(8*Da)-φ (ell q) 0)/r ≤ G sourceS q p := by
  dsimp only
  have D := sub_pos.mpr R.2
  exact original_K4_right_trial_consumer ⟨Q.1,Q.2.trans (by norm_num)⟩ P PR R
    ⟨mul_pos D V.1,mul_lt_of_lt_one_right D V.2⟩

def GH4E := G0E +. G1E *. (E.sq m -. E.sq q) -.
  (c 0.25 +. c 6.5 *. (q -. c 0.629)) *. E.sq (E.sq m -. E.sq q)
def edgeMarginE := WE -. phi0E -. E.sq m *. GH4E

theorem literal_phi0 {u q : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700) :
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

theorem literal_WE {u q : ℝ} (U : u∈Ioo (0:ℝ) 1) (Q : q∈Icc (0.629:ℝ) 0.700) :
    val u q WE=edgeW (ell q) (u^2) := by
  have S : sourceS∈Ioo (0:ℝ) 1 := by norm_num [sourceS]
  have V : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have P : u^2∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos U.1,pow_lt_one₀ U.1.le U.2 two_ne_zero⟩
  unfold edgeW ell
  rw [FranklV22YZB22K4ContactProgram.uEdge U,actual_calibrated_slope_formula S V]
  simp only [val,WE,lambdaE,dhE,FranklV22YZB22K4Endpoint.t0,
    FranklV22YZB22K4ContactProgram.zz,FranklV22YZB22K4ContactProgram.te,
    FranklV22YZB22K4ContactProgram.ve,FranklV22YZB22K4ContactProgram.pE,
    FranklV22YZB21K3Mean.aE,FranklV22YZB21K3Mean.w2,FranklV22YZB21K3Mean.w3,
    FranklV22YZB21K3Mean.z,FranklV22YZB21K3Mean.o,FranklV22YZB21K3Mean.s,
    FranklV22YZB21K3Mean.c,FranklV22YZB21K3Mean.m,FranklV22YZB21K3Mean.q,
    add,sub,mul,div,h,FranklV22YZB21K3Mean.l,opR,
    FranklV22ShiftLateScalar.h_eq_bin,←FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
  unfold W K0 entropySlope calibration sourceA sourceS
  rw [show 2*u*(1-u)/(1-u^2)=2*u/(1+u) by
    field_simp [(sub_pos.mpr P.2).ne',show 1+u≠0 by linarith [U.1]]
    <;> ring]
  norm_num [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]

theorem literal_GH4_square {u q : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700) :
    val u q GH4E=GH4 q (u^2) := by
  have A := literal_endpoint_ast (p:=u^2) ⟨Q.1,Q.2.trans (by norm_num : (0.700:ℝ)≤0.800)⟩
  have EQ : val (u^2) q FranklV22YZB22K4Endpoint.marginE =
      -val (u^2) q phi0E-val u q GH4E := by
    have Y0 : val (u^2) q G0E=val u q G0E := rfl
    have Y1 : val (u^2) q G1E=val u q G1E := rfl
    simp only [FranklV22YZB22K4Endpoint.marginE,FranklV22YZB22K4Endpoint.p0,GH4E,
      add,sub,mul,FranklV22YZB21K3Mean.m,FranklV22YZB21K3Mean.q,FranklV22YZB21K3Mean.c,
      val,opR,Y0,Y1,Rat.cast_zero]
    ring
  rw [EQ,literal_phi0 Q] at A
  linarith only [A]

theorem literal_edge_margin {u q : ℝ} (U : u∈Ioo (0:ℝ) 1) (Q : q∈Icc (0.629:ℝ) 0.700)
    (O : q^2≤u^2) :
    val u q edgeMarginE=u^2*(G sourceS q (u^2)-GH4 q (u^2)) := by
  have P : u^2∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos U.1,pow_lt_one₀ U.1.le U.2 two_ne_zero⟩
  change val u q WE-val u q phi0E-u^2*val u q GH4E=_
  rw [literal_WE U Q,literal_phi0 Q,literal_GH4_square Q]
  change _=u^2*((φ (ell q) (u^2)-φ (ell q) 0)/u^2-GH4 q (u^2))
  rw [actual_edge_above_fit Q P O]
  field_simp [P.1.ne']
  <;> ring

def pass (U Q : QInterval) : Bool :=
  match enclose edgeMarginE U Q with
  | none => false
  | some J => decide (0<J.lo)
def mid (X : QInterval) := (X.lo+X.hi)/2
def tile : ℕ→QInterval→QInterval→Bool
  | 0,U,Q => pass U Q
  | n+1,U,Q => pass U Q || (tile n ⟨U.lo,mid U⟩ Q && tile n ⟨mid U,U.hi⟩ Q)

theorem tile_sound (n : ℕ) (U Q : QInterval) (H : tile n U Q=true)
    {u q : ℝ} (HU : Holds U u) (HQ : Holds Q q)
    (UR : u∈Ioo (0:ℝ) 1) (QR : q∈Icc (0.629:ℝ) 0.700) (O : q^2≤u^2) :
    GH4 q (u^2)<G sourceS q (u^2) := by
  have P (U : QInterval) (HU : Holds U u) (C : pass U Q=true) :
      GH4 q (u^2)<G sourceS q (u^2) := by
    unfold pass at C
    cases E : enclose edgeMarginE U Q with
    | none => simp [E] at C
    | some J =>
      have L : 0<J.lo := by simpa [E] using C
      have G' := (Rat.cast_pos.mpr L).trans_le (enclose_sound E HU HQ).1
      rw [literal_edge_margin UR QR O] at G'
      exact sub_pos.mp (pos_of_mul_pos_right G' (sq_nonneg u))
  induction n generalizing U with
  | zero => exact P U HU H
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp H with A|B
    · exact P U HU A
    obtain ⟨L,R⟩ := Bool.and_eq_true_iff.mp B
    by_cases C : u≤(mid U:ℝ)
    · exact ih ⟨U.lo,mid U⟩ L ⟨HU.1,C⟩
    · exact ih ⟨mid U,U.hi⟩ R ⟨(lt_of_not_ge C).le,HU.2⟩
end FranklV22YZB22K4OffContact
#print axioms FranklV22YZB22K4OffContact.original_K4_normalized_trial_consumer
#print axioms FranklV22YZB22K4OffContact.literal_edge_margin
#print axioms FranklV22YZB22K4OffContact.tile_sound
