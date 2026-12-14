import Suite.FranklV22YZEarlyActualJetMeanMonotone
import Suite.FranklV22YZEarlyLowerRawBoxes
import Suite.FranklV22YZEarlyDirectedFull

namespace FranklV22YZEarlyLowerOneAxisCenter
open FranklV22YZIntervals FranklV22YZEarlyActualJetSourceBridge FranklV22YZEarlyActualCenter
open FranklV22YZEarlyActualJetMeanMonotone
open FranklV22YZEarlyActualJet (Jet rmul rmul_ok)
open FranklV22YZEarlyOrientationTile (Instr recordOutputs)
open FranklV22YZEarlyLowerSmooth (scoreProgram exact_smooth_score)
open FranklV22YZEarlyDirectedFull (mid)
open FranklV22YZEarlyLowerRawBoxes

def oneAxisCenter (code : List Instr) (Q : QInterval) (m : ℚ) : Option QInterval := do
  let cq := mid Q
  let V ← runHead code (liftSeeds (point cq) 0) (liftSeeds (point m) 0)
  let D ← runHead code (liftSeeds Q 1) (liftSeeds (point m) 0)
  return add V.val (rmul D.der (sub Q (point cq)))

theorem oneAxisCenter_sound {code : List Instr} {Q V : QInterval} {m : ℚ} {q : ℝ}
    (HQ : Holds Q q) (H : oneAxisCenter code Q m=some V) : Holds V (valueOf code q (m:ℝ)) := by
  let cq := mid Q
  have qOrder : Q.lo≤Q.hi := Rat.cast_le.mp (HQ.1.trans HQ.2)
  have hC : Holds Q (cq:ℝ) := by
    constructor
    · exact_mod_cast (show Q.lo≤mid Q by unfold mid; linarith)
    · exact_mod_cast (show mid Q≤Q.hi by unfold mid; linarith)
  unfold oneAxisCenter at H
  cases hV : runHead code (liftSeeds (point cq) 0) (liftSeeds (point m) 0) with
  | none => simp [cq,hV] at H
  | some v =>
    cases hD : runHead code (liftSeeds Q 1) (liftSeeds (point m) 0) with
    | none => simp [cq,hV,hD] at H
    | some d =>
      have HH : add v.val (rmul d.der (sub Q (point cq)))=V := by
        simpa [cq,hV,hD] using H
      have value := (run_head_sem code (fixed_seed (point_ok cq) 0)
        (fixed_seed (point_ok m) 0) hV).1
      have jet (x : ℝ) (hx : Holds Q x) :
          ∃ t,Holds d.der t ∧ HasDerivAt (fun p=>valueOf code p (m:ℝ)) t x :=
        (run_head_sem code (moving_seed hx) (fixed_seed (point_ok m) x) hD).2
      obtain ⟨t,ht,hEq⟩ := signed_line (fun x=>valueOf code x (m:ℝ)) Q d.der (cq:ℝ) q hC HQ jet
      rw [←HH,show valueOf code q (m:ℝ)=valueOf code (cq:ℝ) (m:ℝ)+t*(q-(cq:ℝ)) by linarith only [hEq]]
      exact add_ok value (rmul_ok ht (sub_ok HQ (point_ok cq)))

/-- An alternative centered enclosure; numerical success is not
asserted. A certified positive m-jet reduces the lower endpoint to
m=M.lo, while the ordinary range supplies the upper endpoint. -/
def monotoneCenter (Q M : QInterval) : Option QInterval := do
  let D ← runHead scoreProgram (liftSeeds Q 0) (liftSeeds M 1)
  if 0≤D.der.lo then
    let V ← oneAxisCenter scoreProgram Q M.lo
    let R ← rawBoxes Q M
    return ⟨V.lo,R.1.hi⟩
  else none

theorem monotoneCenter_sound {Q M V : QInterval} {q m : ℝ} (HQ : Holds Q q) (HM : Holds M m)
    (H : monotoneCenter Q M=some V) : Holds V (recordOutputs q m).1 := by
  unfold monotoneCenter at H
  cases hd : runHead scoreProgram (liftSeeds Q 0) (liftSeeds M 1) with
  | none => simp [hd] at H
  | some d =>
    by_cases nonneg : 0≤d.der.lo
    · cases hc : oneAxisCenter scoreProgram Q M.lo with
      | none => simp [hd,nonneg,hc] at H
      | some F =>
        cases hr : rawBoxes Q M with
        | none => simp [hd,nonneg,hc,hr] at H
        | some B =>
          have hv : (⟨F.lo,B.1.hi⟩:QInterval)=V := by simpa [hd,nonneg,hc,hr] using H
          have x := (oneAxisCenter_sound HQ hc).1
          have z : Holds M (M.lo:ℝ) := ⟨le_rfl,HM.1.trans HM.2⟩
          have mono := actual_fitted_orientation_mono_in_mean HQ z HM HM.1 hd nonneg
          have rl := (rawBoxes_sound HQ HM hr).1
          rw [←hv]
          refine ⟨?_,rl.2⟩
          have low : (F.lo:ℝ)≤(recordOutputs q (M.lo:ℝ)).1 := by
            simpa only [valueOf,exact_smooth_score] using x
          exact low.trans mono
    · simp [hd,nonneg] at H

end FranklV22YZEarlyLowerOneAxisCenter

#print axioms FranklV22YZEarlyLowerOneAxisCenter.monotoneCenter_sound
