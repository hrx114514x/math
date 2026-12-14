import Suite.FranklV22YZB22K5Endpoint

namespace FranklV22YZActualTwoAxisCenter
open FranklV22YZIntervals (QInterval Holds point point_ok add_ok sub_ok)
open FranklV22YZB21K3Mean (E val jet jet_sound)
open FranklV22YZEarlyActualJet (rmul rmul_ok)
open FranklV22YZEarlyActualJetSourceBridge (liftSeeds fixed_seed moving_seed)
open FranklV22YZEarlyActualCenter (signed_line)

def mid (I : QInterval) : ℚ := (I.lo+I.hi)/2

/-- Sound two-axis mean-value enclosure. Anchor one mixed rectangle
axis before the second derivative bound to avoid duplicating dependency. -/
def centered (f : E) (U Q : QInterval) : Option QInterval := do
  let u := mid U
  let q := mid Q
  let B ← jet (liftSeeds (point u) 0) (liftSeeds (point q) 0) f
  let Dx ← jet (liftSeeds U 1) (liftSeeds Q 0) f
  let Dy ← jet (liftSeeds (point u) 0) (liftSeeds Q 1) f
  return FranklV22YZIntervals.add
    (FranklV22YZIntervals.add B.val (rmul Dx.der (FranklV22YZIntervals.sub U (point u))))
    (rmul Dy.der (FranklV22YZIntervals.sub Q (point q)))

theorem midpoint_in {I : QInterval} {x : ℝ} (H : Holds I x) : Holds I (mid I:ℝ) := by
  have N : I.lo≤I.hi := by exact_mod_cast H.1.trans H.2
  have J : I.lo≤mid I ∧ mid I≤I.hi := by unfold mid; constructor <;> linarith only [N]
  exact ⟨by exact_mod_cast J.1,by exact_mod_cast J.2⟩

theorem centered_sound (f : E) (U Q : QInterval) {B : QInterval} (C : centered f U Q=some B)
    {u q : ℝ} (HU : Holds U u) (HQ : Holds Q q) : Holds B (val u q f) := by
  let x := mid U
  let y := mid Q
  have HX : Holds U (x:ℝ) := midpoint_in HU
  have HY : Holds Q (y:ℝ) := midpoint_in HQ
  unfold centered at C
  cases T : jet (liftSeeds (point x) 0) (liftSeeds (point y) 0) f with
  | none => simp [x,y,T] at C
  | some V =>
    cases R : jet (liftSeeds U 1) (liftSeeds Q 0) f with
    | none => simp [x,y,T,R] at C
    | some X =>
      cases S : jet (liftSeeds (point x) 0) (liftSeeds Q 1) f with
      | none => simp [x,y,T,R,S] at C
      | some Y =>
        simp [x,y,T,R,S] at C
        subst B
        have J := (jet_sound (fixed_seed (point_ok x) (0:ℝ))
          (fixed_seed (point_ok y) 0) f T).1
        obtain ⟨dx,DX,EX⟩ :=
          signed_line (fun t=>val t q f) U X.der (x:ℝ) u HX HU
            (fun t H=>(jet_sound (moving_seed H) (fixed_seed HQ t) f R).2)
        obtain ⟨dy,DY,EY⟩ :=
          signed_line (fun t=>val (x:ℝ) t f) Q Y.der (y:ℝ) q HY HQ
            (fun t H=>(jet_sound (fixed_seed (point_ok x) t) (moving_seed H) f S).2)
        have AX := rmul_ok DX (sub_ok HU (point_ok x))
        have AY := rmul_ok DY (sub_ok HQ (point_ok y))
        rw [show val u q f = (val (x:ℝ) (y:ℝ) f+dx*(u-(x:ℝ)))+dy*(q-(y:ℝ))
          by linarith only [EX,EY]]
        exact add_ok (add_ok J AX) AY

end FranklV22YZActualTwoAxisCenter
#print axioms FranklV22YZActualTwoAxisCenter.centered_sound
