import Suite.FranklV22YZExteriorS4Sharp2OwnForecast
import Suite.FranklV22YZExteriorS4Sharp2Nested

namespace FranklV22YZExteriorS4IStar
open Finset Set FranklV22YZEndpointGibbs FranklV22YZEndpointSharpActual
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorReturnedPoolProjection FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorS4S5Transport FranklV22YZExteriorS4JPre
open scoped BigOperators
open Classical
variable {A : Type*} [Fintype A]

noncomputable def sourceArmOmissionForecast {M N : ℕ}
    (p : A→ℝ) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (i : Fin N) (h : ArmPrefix M N) :=
  oneReturnEvent p (fun z=>armPrefix H X i.val z=h ∧ X z i=false) /
    oneReturnEvent p (fun z=>armPrefix H X i.val z=h)

theorem source_arm_omission_forecast_unit {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ z,0≤p z)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (i : Fin N) (h : ArmPrefix M N) :
    sourceArmOmissionForecast p H X i h∈Icc (0:ℝ) 1 := by
  unfold sourceArmOmissionForecast
  let v := oneReturnEvent p (fun z=>armPrefix H X i.val z=h ∧ X z i=false)
  let m := oneReturnEvent p (fun z=>armPrefix H X i.val z=h)
  change v/m∈Icc (0:ℝ) 1
  have V0 : 0≤v := event_nonneg p p0 _
  have M0 : 0≤m := event_nonneg p p0 _
  have VM : v≤m := event_mono p p0 _ _ (fun _ H=>H.1)
  constructor
  · exact div_nonneg V0 M0
  · rcases eq_or_lt_of_le M0 with Z|Z
    · simp [←Z]
    · exact (div_le_iff₀ Z).2 (by simpa using VM)

set_option maxHeartbeats 600000 in
theorem actual_physical_sharp2_site {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d0 : CompatibleReturns H X) (i : Fin N) (j : Fin 3) :
    let w := supportedReturnWeight p d H X
    let a := returnedPrefixes H X i.val
    let b := pairAt H X i.val
    let x := sourceArmOmissionForecast p H X i
    (∑ h,commonMass w (fun z=>a z j) h*Jsharp2 (x h.1) (x h.2))≤
      ∑ g,commonMass w a g*(rawPsi (categoryLaw w a d0 (fun z=>b z j) g)+
        rawR (categoryLaw w a d0 (fun z=>b z j) g) (categoryLaw w (fun z=>a z j) d0 (fun z=>b z j) (g j))+
        2*KL (categoryLaw w a d0 (fun z=>b z j) g) (categoryLaw w (fun z=>a z j) d0 (fun z=>b z j) (g j))) := by
  dsimp only
  let w := supportedReturnWeight p d H X
  let a := returnedPrefixes H X i.val
  let b := pairAt H X i.val
  have B0 : ∀ z,0≤w z := supported_return_weight_nonneg p p0 p1 d H X
  have B1 : ∑ z,w z=1 := supported_return_weight_total p p0 p1 d H X
  have L := actual_S4_sharp2_nested_score w B0 B1
    (fun z=>a z j) a (fun g=>g j) (fun _=>rfl) d0 (fun z=>b z j)
    (fun h=>sourceArmOmissionForecast p H X i h.1)
    (fun h=>sourceArmOmissionForecast p H X i h.2)
    (fun h=>source_arm_omission_forecast_unit p p0 H X i h.1)
    (fun h=>source_arm_omission_forecast_unit p p0 H X i h.2)
    (actual_coarse_pair_product_forecast p p0 p1 d H X d0 i j)
  exact L

end FranklV22YZExteriorS4IStar
#print axioms FranklV22YZExteriorS4IStar.actual_physical_sharp2_site
