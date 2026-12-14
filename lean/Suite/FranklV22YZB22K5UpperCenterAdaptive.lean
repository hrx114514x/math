import Suite.FranklV22YZB22K5OffContact
import Suite.FranklV22YZEarlyDirectedFull
import Suite.FranklV22YZActualTwoAxisCenter

namespace FranklV22YZB22K5UpperCenterAdaptive
open Real Set
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB22K5OffContact (pass tile_sound edgeMarginE literal_edge_margin)
open FranklV22YZActualTwoAxisCenter (centered centered_sound)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)

/-- The exact upper-off-contact target is curved. A directed box below
that target is irrelevant, and no numerical check is required for it. -/
def missed (U Q : QInterval) : Bool :=
  decide (0≤Q.lo ∧ U.hi^2≤Q.lo^2+0.055)

theorem missed_sound {U Q : QInterval} {u q : ℝ}
    (HU : Holds U u) (HQ : Holds Q q) (UR : u∈Ioo (0:ℝ) 1)
    (O : q^2+0.055<u^2) (H : missed U Q=true) : False := by
  unfold missed at H
  have h := of_decide_eq_true H
  have L : (0:ℝ)≤(Q.lo:ℝ) := by exact_mod_cast h.1
  have q0 : 0≤q := L.trans HQ.1
  have U0 : 0≤(U.hi:ℝ) := UR.1.le.trans HU.2
  have Qsq := (sq_le_sq₀ L q0).2 HQ.1
  have Usq := (sq_le_sq₀ UR.1.le U0).2 HU.2
  have C : (U.hi:ℝ)^2≤(Q.lo:ℝ)^2+(0.055:ℝ) := by
    simpa only [Rat.cast_add,Rat.cast_pow,Rat.cast_ofScientific] using (Rat.cast_le (K:=ℝ)).2 h.2
  linarith only [Qsq,Usq,C,O]

def centeredPass (U Q : QInterval) : Bool :=
  match centered edgeMarginE U Q with
  | none => false
  | some J => decide (0<J.lo)

def tile (U Q : QInterval) : Bool := missed U Q || (pass U Q || centeredPass U Q)

def cover : ℕ→QInterval→QInterval→Bool
  | 0,U,Q=>tile U Q
  | n+1,U,Q=>tile U Q ||
    if U.hi-U.lo≤Q.hi-Q.lo then cover n U (left Q) && cover n U (right Q)
    else cover n (left U) Q && cover n (right U) Q

theorem tile_exact {U Q : QInterval} {u q : ℝ}
    (HU : Holds U u) (HQ : Holds Q q) (UR : u∈Ioo (0:ℝ) 1)
    (QR : q∈Icc (0.700:ℝ) 0.800) (O : q^2+0.055<u^2)
    (H : tile U Q=true) :
    GH5 q (u^2)<G sourceS q (u^2) := by
  rcases Bool.or_eq_true_iff.mp H with A|B
  · exact False.elim (missed_sound HU HQ UR O A)
  · rcases Bool.or_eq_true_iff.mp B with R|S
    · exact tile_sound 0 U Q R HU HQ UR QR (by linarith only [O])
    · unfold centeredPass at S
      cases E : centered edgeMarginE U Q with
      | none => simp [E] at S
      | some J =>
        have L : 0<J.lo := by simpa [E] using S
        have G' := (Rat.cast_pos.mpr L).trans_le (centered_sound edgeMarginE U Q E HU HQ).1
        rw [literal_edge_margin UR QR (by linarith only [O])] at G'
        exact sub_pos.mp (pos_of_mul_pos_right G' (sq_nonneg u))

theorem cover_exact (n : ℕ) {U Q : QInterval} {u q : ℝ}
    (HU : Holds U u) (HQ : Holds Q q) (UR : u∈Ioo (0:ℝ) 1)
    (QR : q∈Icc (0.700:ℝ) 0.800) (O : q^2+0.055<u^2)
    (H : cover n U Q=true) :
    GH5 q (u^2)<G sourceS q (u^2) := by
  induction n generalizing U Q with
  | zero => exact tile_exact HU HQ UR QR O H
  | succ n ih =>
    rw [cover] at H
    rcases Bool.or_eq_true_iff.mp H with A|B
    · exact tile_exact HU HQ UR QR O A
    split at B
    · obtain ⟨A,C⟩ := Bool.and_eq_true_iff.mp B
      rcases box_cases HQ with X|X
      · exact ih HU X A
      · exact ih HU X C
    · obtain ⟨A,C⟩ := Bool.and_eq_true_iff.mp B
      rcases box_cases HU with X|X
      · exact ih X HQ A
      · exact ih X HQ C

end FranklV22YZB22K5UpperCenterAdaptive
#print axioms FranklV22YZB22K5UpperCenterAdaptive.cover_exact
