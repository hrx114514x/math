import Suite.FranklV22YZExteriorS5OriginalRatePhysicalCell
import Suite.FranklV22YZExteriorS5OriginalRatePrefactor

namespace FranklV22YZExteriorS5OriginalRateHellinger
open Real Set Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualMarkedReferenceLaw
open FranklV22YZExteriorActualMarkedSingleReturn (event_prod event_disjoint_add)
open FranklV22YZExteriorReturnedPoolProjection (oneReturnEvent)
open scoped BigOperators
open Classical
variable {A P : Type*} [Fintype A] [Fintype P]

/-- The union gate mass at true own histories, including histories of
probability zero, by independent original arms. -/
theorem actual_rate_original_present_history_mass
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (pre : A→P) (om : A→Bool) (a b : P) :
    commonMass (fun z : A×A=>p z.1*p z.2) (ownUnionReceipt pre om) (a,b,true)=
      (prefixMass p pre a*prefixMass p pre b)*(1-forecast p pre om a*forecast p pre om b) := by
  classical
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let C := ownUnionReceipt pre om
  let U := fun z : A×A=>C z=(a,b,true)
  let Q := fun z : A×A=>pre z.1=a∧pre z.2=b
  let L := fun z : A×A=>(pre z.1=a∧om z.1=true)∧(pre z.2=b∧om z.2=true)
  have F : (fun z=>U z∨L z)=Q := by
    funext z
    apply propext
    cases X : om z.1 <;> cases Y : om z.2 <;> simp [C,U,Q,L,ownUnionReceipt,X,Y]
  have B (z : A×A) : U z→L z→False := by
    intro E J
    simpa [C,U,L,ownUnionReceipt,J.1.2,J.2.2] using E
  have D := event_disjoint_add w U L B
  rw [F] at D
  have Qeq : oneReturnEvent w Q=prefixMass p pre a*prefixMass p pre b :=
    event_prod p (fun z=>pre z=a) (fun z=>pre z=b)
  have Ee (c : P) :
      oneReturnEvent p (fun z=>pre z=c∧om z=true)=prefixMass p pre c*forecast p pre om c := by
    have Z : oneReturnEvent p (fun z=>pre z=c∧om z=true)=bitMass p pre om c true := by
      unfold oneReturnEvent bitMass
      apply sum_congr rfl
      intro z _
      by_cases T : pre z=c ∧ om z=true <;> simp [T]
    rw [Z]
    exact (prefix_mass_times_forecast p pre om c p0).symm
  have Leq : oneReturnEvent w L =
      (prefixMass p pre a*forecast p pre om a)*(prefixMass p pre b*forecast p pre om b) := by
    calc
      _ = oneReturnEvent p (fun z=>pre z=a∧om z=true) *
          oneReturnEvent p (fun z=>pre z=b∧om z=true) :=
        event_prod p (fun z=>pre z=a∧om z=true) (fun z=>pre z=b∧om z=true)
      _ = _ := by rw [Ee a,Ee b]
  rw [Qeq,Leq] at D
  change prefixMass p pre a*prefixMass p pre b=commonMass w C (a,b,true)+_ at D
  change commonMass w C (a,b,true)=_
  linarith only [D]

end FranklV22YZExteriorS5OriginalRateHellinger
#print axioms FranklV22YZExteriorS5OriginalRateHellinger.actual_rate_original_present_history_mass
