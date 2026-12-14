import Suite.FranklV22YZExteriorS4SourceInfo

namespace FranklV22YZExteriorS4IStar
open Finset FranklV22YZReceiptFuture FranklV22YZExteriorS4JPre
open FranklV22YZEndpointSharpActual FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorLiteralConditionalCategory
open scoped BigOperators
open Classical
variable {Ω J A R : Type*} [Fintype Ω] [Fintype J] [Fintype A] [Fintype R]
  [DecidableEq J] [DecidableEq A] [DecidableEq R] [Nonempty J]

noncomputable def s4InfoTC (w : Ω→ℝ) (a : Ω→J→A) (b : Ω→J→AB) (t : Ω→Bool) : ℝ :=
  conditionalTC w b (pair a t)

theorem s4SourceInfo_eq_with_TC (w : Ω→ℝ) (w0 : ∀ z,0≤w z) (w1 : ∑ z,w z=1)
    (a : Ω→J→A) (b : Ω→J→AB) (r : Ω→R) (t : Ω→Bool)
    (d : Ω) (decode : J→A→R) (D : ∀ j z,r z=decode j (a z j))
    (T : ∀ j z,U (b z j)=t z) :
    s4SourceInfo w a b r t=s4InfoR w a b d+2*s4InfoTC w a b t :=
  actual_S4_Jpre_information_allocation w w0 w1 a b r t d decode D T

end FranklV22YZExteriorS4IStar

namespace FranklV22YZExteriorS4IStar
open Finset FranklV22YZReceiptFuture FranklV22YZExteriorS4JPre
open FranklV22YZEndpointSharpActual FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorLiteralConditionalCategory
open scoped BigOperators
open Classical
variable {A : Type*} [Fintype A]

set_option maxHeartbeats 1300000 in
noncomputable def actual_physical_source_info_eq_with_TC {M N : ℕ}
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
  s4SourceInfo_eq_with_TC w W0 W1 a b r t d0 (fun _=>prefixDecode) D T

end FranklV22YZExteriorS4IStar
#print axioms FranklV22YZExteriorS4IStar.actual_physical_source_info_eq_with_TC
