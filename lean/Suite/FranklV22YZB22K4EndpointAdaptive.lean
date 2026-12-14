import Suite.FranklV22YZB22K4Endpoint
import Suite.FranklV22YZEarlyDirectedFull

namespace FranklV22YZB22K4EndpointAdaptive
open Set
open FranklV22YZIntervals
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZB22Support (GH4)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZB22K4Endpoint (pass4 endpoint_certificate_sound)

/-- p near 1 is short already. A q-only partition avoids needless duplication
of fixed calibration quantities and uses exactly the canonical interval AST. -/
def qCover (P : QInterval) : ℕ → QInterval → Bool
  | 0,Q => pass4 P Q
  | n+1,Q => pass4 P Q || (qCover P n (left Q) && qCover P n (right Q))

theorem qCover_sound (n : ℕ) {P Q : QInterval} {p q : ℝ}
    (HP : Holds P p) (HQ : Holds Q q) (PR : p∈Ioc (0:ℝ) 1)
    (QR : q∈Icc (0.629:ℝ) 0.800) (OK : qCover P n Q=true) :
    GH4 q p < G sourceS q p := by
  induction n generalizing Q with
  | zero =>
    exact endpoint_certificate_sound OK HP HQ PR QR
  | succ n ih =>
    rw [qCover] at OK
    rcases Bool.or_eq_true_iff.mp OK with T|T
    · exact endpoint_certificate_sound T HP HQ PR QR
    obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp T
    rcases box_cases HQ with L|R
    · exact ih L T
    · exact ih R U

end FranklV22YZB22K4EndpointAdaptive
#print axioms FranklV22YZB22K4EndpointAdaptive.qCover_sound
