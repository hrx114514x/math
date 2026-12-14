import Suite.FranklHeldOrientationEtaThinningSource
import Suite.FranklHeldOrientationPhysicalCountMarginal

namespace FranklHeldOrientationEtaThinning
open Set Real Finset
open FranklV22YZEarlyCountCurvature FranklHeldOrientationBinomialTiltEight
open FranklV22YZExteriorHistoricalSeed FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualPhysicalMarkedReceipt FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorLiteralConditionalCategory FranklHeldOrientationPhysicalCountChannel
open Classical
noncomputable section

theorem actual_positive_g_fibre_source_eta {A R : Type*} [Fintype A] [Fintype R] {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (J : j≠0) (i : Fin M)
    (obs : A×A→R) (df : (A×A)×(Fin j→A×A)) (b : R)
    (G : ∀ a,obs a=b → countBit (H a.1 i) (H a.2 i)≠0)
    (rI : FranklV22YZExteriorHeldReference.originalHighSitePresence p H i∈Ioo (0:ℝ) 1) :
    let w := retainedSourceAndReturns p d H X j
    let o := obs ∘ Prod.fst
    let c := (fun a : A×A=>countBit (H a.1 i) (H a.2 i)) ∘ Prod.fst
    let u := retainedHighPoolBit (j:=j) H i
    let t := positiveCountOne (FranklV22YZExteriorHeldReference.originalHighSitePresence p H i)
    0<commonMass w o b →
    KL (categoryLaw w o df u b false) (sourceThinning j*t) ≤
      eta (sourceThinning j) t * KL (categoryLaw w o df c b 1) t :=
  actual_positive_g_fibre_absence_eta p p0 p1 d H X J i obs df b G
    (FranklV22YZExteriorHeldReference.originalHighSitePresence p H i) rI


end
end FranklHeldOrientationEtaThinning
#print axioms FranklHeldOrientationEtaThinning.actual_positive_g_fibre_source_eta
