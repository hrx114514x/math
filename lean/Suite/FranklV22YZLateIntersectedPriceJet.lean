import Suite.FranklV22YZLateUnifiedPriceJet

namespace FranklV22YZLateIntersectedPriceJet
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateActualPriceBranchDerivative
open FranklV22YZLateTwoRootPrice (price)
open FranklV22YZLateUnifiedPriceJet
open FranklV22YZLateSmoothPriceCoverJet (hullPriceJet hullPriceJet_sound)

def meetBox (I J : QInterval) : QInterval := ⟨max I.lo J.lo,min I.hi J.hi⟩
theorem meetBox_ok {I J : QInterval} {v : ℝ} (H : Holds I v) (K : Holds J v) :
    Holds (meetBox I J) v := by
  unfold Holds meetBox at *
  push_cast
  exact ⟨max_le H.1 K.1,le_min H.2 K.2⟩

/-- Keep the older strict and seam checks. When both directed estimates
are available, their intersection is never wider than either estimate. -/
def intersectedPriceJet (M A X D DZ : QInterval) : Option (QInterval×QInterval) :=
  match hullPriceJet M A X D DZ,unifiedPriceJet M A X D DZ with
  | some p,some q=>some (meetBox p.1 q.1,meetBox p.2 q.2)
  | some p,none=>some p
  | none,some q=>some q
  | none,none=>none

theorem meetBox_refines_left (I J : QInterval) :
    I.lo≤(meetBox I J).lo ∧ (meetBox I J).hi≤I.hi :=
  ⟨le_max_left _ _,min_le_left _ _⟩

theorem intersectedPriceJet_sound {M A X D DZ P DP : QInterval} {m a x k : ℝ}
    (HM : Holds M m) (HA : Holds A a) (HX : Holds X x)
    (HD : Holds D (rateDifference k x)) (HZ : Holds DZ (rateDifferenceDeriv x))
    (X0 : x∈Ioo (0:ℝ) 1)
    (E : intersectedPriceJet M A X D DZ=some (P,DP)) :
    Holds P (price (x/m) (rateDifference k x) a) ∧
    ∃ d, Holds DP d ∧ HasDerivAt (fun t=>price (t/m) (rateDifference k t) a) d x := by
  unfold intersectedPriceJet at E
  split at E
  · next p q hp hq =>
    injection E with Eq
    cases Eq
    obtain ⟨H,d,HD',Ed⟩ := hullPriceJet_sound HM HA HX HD HZ X0 hp
    obtain ⟨K,e,HE,Ee⟩ := unifiedPriceJet_sound HM HA HX HD HZ X0 hq
    have Q := Ed.unique Ee
    exact ⟨meetBox_ok H K,d,meetBox_ok HD' (Q.symm ▸ HE),Ed⟩
  · next p hp _ =>
    injection E with Eq
    cases Eq
    exact hullPriceJet_sound HM HA HX HD HZ X0 hp
  · next q _ hq =>
    injection E with Eq
    cases Eq
    exact unifiedPriceJet_sound HM HA HX HD HZ X0 hq
  · contradiction

end FranklV22YZLateIntersectedPriceJet
#print axioms FranklV22YZLateIntersectedPriceJet.intersectedPriceJet_sound
