import Suite.FranklV22YZExteriorB4PhysicalTierAssignment

namespace FranklV22YZExteriorOriginalFourClasses
open Real Set Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualPhysicalOverflowBudget
open FranklV22YZExteriorPrices FranklV22YZActualSecondPlane
open FranklV22YZLateS30LiteralPrefix
open scoped BigOperators
open Classical
variable {A P C : Type*} [Fintype A] [Fintype P] [Fintype C] [DecidableEq C]

theorem actual_original_exterior_B4_printed_payment_from_phases {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A)
    (tr : Fin N→((Fin M→Bool)×(Fin N→Option Bool))→C) (phase : Fin N→PhysicalReadPhase)
    (T DE refund : ℝ) (HT : 9.55≤T) :
    let pre := fun i : Fin N=>actualArmPre H X i.val
    let Z : Fin N→Site ((Fin M→Bool)×(Fin N→Option Bool)) C := fun i=>(exactPhysicalSite p (pre i) (fun z=> !(X z i)) (tr i))
    let k := fun i : Fin N=>physicalB4Tier (phase i) (Z i)
    let ν := fun i : Fin N=>physicalν p (pre i) H X d i
    let stock := fun i : Fin N=>actualSelectedStock p (pre i) X i (exactB4MarkTier (k i))
    let price := fun i : Fin N=>actualSelectedPrice p (pre i) X i (exactB4MarkTier (k i))
    let lam := actualExteriorLambda p H X
    let ι := actualExteriorIota p H X
    let W := (∑ i,(sourceSelectedSite T (Z i) (k i)+0.97*stock i)) +
       (T+(nu:ℝ)-2.47)*lam-0.97*(∑ i,price i*ν i)+DE+refund
    (∀ i,0.61120≤avg (Z i)) →
    (∀ i,deletionPhaseCondition (phase i) (Z i)) →
      0.0000040593*(((univ : Finset (Fin N)).filter (fun i=>k i=.ordinaryLow)).card:ℝ)+
      0.00001237*(((univ : Finset (Fin N)).filter (fun i=>k i=.featureLow)).card:ℝ)+
      0.20388892*(∑ i∈(univ : Finset (Fin N)).filter (fun i=>k i=.first),gat (Z i))+
      0.00397453*(∑ i∈(univ : Finset (Fin N)).filter (fun i=>k i=.ordinaryHigh),gat (Z i))+
      0.00480046*(∑ i∈(univ : Finset (Fin N)).filter (fun i=>k i=.featureHigh),gat (Z i))+
        (0.84950838+T-9.55)*lam+0.97*6.121807717454*ι+
        0.97*(∑ i,(6.121807717454-price i)*ν i)+DE+refund≤W := by
  dsimp only
  intro HM HC
  exact actual_original_exterior_B4_printed_count_payment p p0 p1 H X d tr _ T DE refund HT HM
    (fun i=>physical_B4_original_tier_from_phase (phase i) _ (HC i))

end FranklV22YZExteriorOriginalFourClasses
#print axioms FranklV22YZExteriorOriginalFourClasses.actual_original_exterior_B4_printed_payment_from_phases
