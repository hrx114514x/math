import Suite.FranklV22YZB22K5UpperCenterAdaptive
import Suite.FranklV22YZB22K5ContactProgram

namespace FranklV22YZB22K5GuardedEdge
open Real Set
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB22K5OffContact (edgeMarginE literal_WE literal_phi0 literal_GH5_square GH5E)
open FranklV22YZB22K4ContactProgram (WE good good_sound)
open FranklV22YZB22K5ContactProgram (guardE literal_guard_ast)
open FranklV22YZB22K4Endpoint (phi0E)
open FranklV22YZB22Support (ell)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB18SlopePrice (edgeD)
open FranklV22YZB19BranchJoin (after_join_is_edge)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZB21K3Mean (val)
open FranklV22YZActualTwoAxisCenter (centered centered_sound)
open FranklV22YZEarlyDirectedFull (left right box_cases)
set_option maxHeartbeats 920000

theorem literal_guarded_edge_margin {u q : ℝ}
    (U : u ∈ Ioo (0:ℝ) 1) (Q : q ∈ Icc (0.700:ℝ) 0.800)
    (Gd : ell q ≤ edgeD u) :
    val u q edgeMarginE = u^2*(G sourceS q (u^2)-GH5 q (u^2)) := by
  have P : u^2 ∈ Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos U.1,pow_lt_one₀ U.1.le U.2 two_ne_zero⟩
  have B := Gd
  rw [←sqrt_sq U.1.le] at B
  change val u q WE-val u q phi0E-u^2*val u q GH5E=_
  rw [literal_WE U Q,literal_phi0 Q,literal_GH5_square U Q]
  change _=u^2*((φ (ell q) (u^2)-φ (ell q) 0)/u^2-GH5 q (u^2))
  rw [after_join_is_edge P B]
  unfold FranklV22YZB19EdgeDerivative.edgeW
  field_simp [P.1.ne']
  <;> ring

def missed (U Q : QInterval) : Bool :=
  decide (0≤U.lo ∧ Q.hi^2-0.055≤U.lo^2)

theorem missed_sound {U Q : QInterval} {u q : ℝ}
    (HU : Holds U u) (HQ : Holds Q q)
    (Q0 : 0≤q) (D : u^2<q^2-0.055) (H : missed U Q=true) : False := by
  have h : 0≤U.lo ∧ Q.hi^2-0.055≤U.lo^2 := of_decide_eq_true H
  have L : (0:ℝ)≤(U.lo:ℝ) := by exact_mod_cast h.1
  have A := (sq_le_sq₀ L (L.trans HU.1)).mpr HU.1
  have B := (sq_le_sq₀ Q0 (Q0.trans HQ.2)).mpr HQ.2
  have C : (Q.hi:ℝ)^2-(0.055:ℝ)≤(U.lo:ℝ)^2 := by
    simpa only [Rat.cast_sub,Rat.cast_pow,Rat.cast_ofScientific] using (Rat.cast_le (K:=ℝ)).mpr h.2
  linarith only [A,B,C,D]

def tile (U Q : QInterval) : Bool :=
  missed U Q || ((good guardE U Q ||
      (match centered guardE U Q with | none=>false | some J=>decide (0<J.lo))) &&
    FranklV22YZB22K5UpperCenterAdaptive.centeredPass U Q)

def cover : ℕ→QInterval→QInterval→Bool
  | 0,U,Q=>tile U Q
  | n+1,U,Q=>tile U Q ||
    if U.hi-U.lo≤Q.hi-Q.lo then cover n U (left Q) && cover n U (right Q)
    else cover n (left U) Q && cover n (right U) Q

theorem tile_exact {U Q : QInterval} {u q : ℝ}
    (HU : Holds U u) (HQ : Holds Q q) (UR : u∈Ioo (0:ℝ) 1)
    (QR : q∈Icc (0.700:ℝ) 0.800) (D : u^2<q^2-0.055)
    (H : tile U Q=true) : GH5 q (u^2)<G sourceS q (u^2) := by
  rcases Bool.or_eq_true_iff.mp H with M|J
  · exact False.elim (missed_sound HU HQ (by linarith [QR.1]) D M)
  obtain ⟨A,B⟩ := Bool.and_eq_true_iff.mp J
  have C : 0<val u q guardE := by
    rcases Bool.or_eq_true_iff.mp A with C|C
    · exact good_sound C HU HQ
    · cases E : centered guardE U Q with
      | none => simp [E] at C
      | some I =>
        have L : 0<I.lo := by simpa [E] using C
        exact (Rat.cast_pos.mpr L).trans_le (centered_sound guardE U Q E HU HQ).1
  rw [literal_guard_ast UR QR] at C
  unfold FranklV22YZB22K5UpperCenterAdaptive.centeredPass at B
  cases E : centered edgeMarginE U Q with
  | none => simp [E] at B
  | some I =>
    have L : 0<I.lo := by simpa [E] using B
    have R := (Rat.cast_pos.mpr L).trans_le (centered_sound edgeMarginE U Q E HU HQ).1
    rw [literal_guarded_edge_margin UR QR (sub_pos.mp C).le] at R
    exact sub_pos.mp (pos_of_mul_pos_right R (sq_nonneg u))

theorem cover_exact (n : ℕ) {U Q : QInterval} {u q : ℝ}
    (HU : Holds U u) (HQ : Holds Q q) (UR : u∈Ioo (0:ℝ) 1)
    (QR : q∈Icc (0.700:ℝ) 0.800) (D : u^2<q^2-0.055)
    (H : cover n U Q=true) : GH5 q (u^2)<G sourceS q (u^2) := by
  induction n generalizing U Q with
  | zero => exact tile_exact HU HQ UR QR D H
  | succ n ih =>
    rw [cover] at H
    rcases Bool.or_eq_true_iff.mp H with A|B
    · exact tile_exact HU HQ UR QR D A
    split at B
    · obtain ⟨A,C⟩ := Bool.and_eq_true_iff.mp B
      rcases box_cases HQ with X|X
      · exact ih HU X A
      · exact ih HU X C
    · obtain ⟨A,C⟩ := Bool.and_eq_true_iff.mp B
      rcases box_cases HU with X|X
      · exact ih X HQ A
      · exact ih X HQ C

end FranklV22YZB22K5GuardedEdge
#print axioms FranklV22YZB22K5GuardedEdge.cover_exact
