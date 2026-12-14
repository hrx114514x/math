import Suite.FranklV22YZFastJet
import Suite.FranklV22YZB22K5UpperCenterAdaptive

namespace FranklV22YZB22K5UpperFast
open Real Set
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB22K5OffContact (edgeMarginE literal_edge_margin)
open FranklV22YZB22K5UpperCenterAdaptive (missed missed_sound)
open FranklV22YZFastJet (fastCentered fastCentered_sound)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)

def centeredPass (U Q : QInterval) : Bool :=
  match fastCentered edgeMarginE U Q with
  | none => false
  | some J => decide (0<J.lo)

def tile (U Q : QInterval) : Bool := missed U Q || centeredPass U Q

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
  unfold centeredPass at B
  cases E : fastCentered edgeMarginE U Q with
  | none => simp [E] at B
  | some J =>
    have L : 0<J.lo := by simpa [E] using B
    have G' := (Rat.cast_pos.mpr L).trans_le (fastCentered_sound edgeMarginE U Q E HU HQ).1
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

end FranklV22YZB22K5UpperFast
#print axioms FranklV22YZB22K5UpperFast.cover_exact
