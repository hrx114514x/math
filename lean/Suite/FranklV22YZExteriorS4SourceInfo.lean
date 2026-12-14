import Suite.FranklV22YZExteriorS4StockRawR

namespace FranklV22YZExteriorS4IStar
open Finset FranklV22YZReceiptFuture FranklV22YZExteriorS4JPre
open FranklV22YZEndpointSharpActual FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorLiteralConditionalCategory
open scoped BigOperators
open Classical
variable {Ω J A R : Type*} [Fintype Ω] [Fintype J] [Fintype A] [Fintype R]
  [DecidableEq J] [DecidableEq A] [DecidableEq R] [Nonempty J]

noncomputable def s4SourceInfo (w : Ω→ℝ) (a : Ω→J→A) (b : Ω→J→AB)
    (r : Ω→R) (t : Ω→Bool) : ℝ :=
  let u := fun (j : J) (l : Bool) z=>if l then S (b z j) else F (b z j)
  let I0 := fun j l=>FranklV22YZReceiptFuture.cond w (u j l) (fun z=>a z j)-FranklV22YZReceiptFuture.cond w (u j l) a
  let IT := fun j l=>FranklV22YZReceiptFuture.cond w (u j l) (pair (fun z=>a z j) t)-FranklV22YZReceiptFuture.cond w (u j l) (pair a t)
  let Jpre := conditionalTC w (fun z j=>(a z j,b z j)) (pair r t)-conditionalTC w a (pair r t)
  2*Jpre-(∑ j,∑ l,IT j l)+(∑ j,∑ l,I0 j l)

noncomputable def s4InfoR (w : Ω→ℝ) (a : Ω→J→A) (b : Ω→J→AB) (d : Ω) : ℝ :=
  ∑ j,∑ g,commonMass w a g*rawR (categoryLaw w a d (fun z=>b z j) g)
    (categoryLaw w (fun z=>a z j) d (fun z=>b z j) (g j))

theorem s4SourceInfo_eq (w : Ω→ℝ) (w0 : ∀ z,0≤w z) (w1 : ∑ z,w z=1)
    (a : Ω→J→A) (b : Ω→J→AB) (r : Ω→R) (t : Ω→Bool)
    (d : Ω) (decode : J→A→R) (D : ∀ j z,r z=decode j (a z j))
    (T : ∀ j z,U (b z j)=t z) :
    s4SourceInfo w a b r t=s4InfoR w a b d+2*conditionalTC w b (pair a t) :=
  actual_S4_Jpre_information_allocation w w0 w1 a b r t d decode D T

end FranklV22YZExteriorS4IStar
#print axioms FranklV22YZExteriorS4IStar.s4SourceInfo_eq
