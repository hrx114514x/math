import Suite.FranklV22YZExteriorS4SourceInfo

namespace FranklV22YZExteriorS4IStar
open Finset FranklV22YZReceiptFuture FranklV22YZExteriorS4JPre
open FranklV22YZEndpointSharpActual FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorLiteralConditionalCategory
open scoped BigOperators
open Classical
variable {A : Type*} [Fintype A]

set_option maxHeartbeats 1300000 in
noncomputable def actual_physical_source_info_eq {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d0 : CompatibleReturns H X) (i : Fin N) :=
  let w := supportedReturnWeight p d H X
  let a := returnedPrefixes H X i.val
  let b := pairAt H X i.val
  let r := receivedPrefix H X i.val
  let t := unionAt H X i.val
  have W0 : ∀ z,0≤w z := supported_return_weight_nonneg p p0 p1 d H X
  have W1 : ∑ z,w z=1 := supported_return_weight_total p p0 p1 d H X
  have D (j : Fin 3) (z : CompatibleReturns H X) : r z=prefixDecode (a z j) :=
    congrFun (actual_receivedPrefix_decode H X i.val j) z
  have T (j : Fin 3) (z : CompatibleReturns H X) : U (b z j)=t z := by
    simp only [b,t,pairAt,unionAt,dif_pos i.isLt]
    exact congrFun (congrArg Prod.snd (z.property j)) i
  s4SourceInfo_eq w W0 W1 a b r t d0 (fun _=>prefixDecode) D T

end FranklV22YZExteriorS4IStar
#print axioms FranklV22YZExteriorS4IStar.actual_physical_source_info_eq
