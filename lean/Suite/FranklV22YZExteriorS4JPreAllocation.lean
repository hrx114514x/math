import Suite.FranklV22YZExteriorS4RawREntropy

namespace FranklV22YZExteriorS4JPre
open Finset FranklV22YZReceiptFuture FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZEndpointSharpActual (AB U F S rawR)
open FranklV22YZExteriorS4ConditionalInfo
open scoped BigOperators
open Classical
local notation "hc" => FranklV22YZReceiptFuture.cond
variable {Ω J A R : Type*} [Fintype Ω] [Fintype J] [Fintype A] [Fintype R]
  [DecidableEq J] [DecidableEq A] [DecidableEq R] [Nonempty J]

/-- Literal S4 information part, prior to dividing by j.  The J_pre
definition is the difference of the two conditional TCs, and both arm
information terms are conditional entropy gaps on the actual predecessors. -/
theorem actual_S4_Jpre_information_allocation (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (a : Ω→J→A) (b : Ω→J→AB) (r : Ω→R) (t : Ω→Bool)
    (d : Ω) (decode : J→A→R) (D : ∀ j z,r z=decode j (a z j))
    (JointUnion : ∀ j z,U (b z j)=t z) :
    let u := fun (j : J) (l : Bool) (z : Ω)=> if l then S (b z j) else F (b z j)
    let I0 := fun j l=>hc p (u j l) (fun z=>a z j)-hc p (u j l) a
    let IT := fun j l=>hc p (u j l) (pair (fun z=>a z j) t)-hc p (u j l) (pair a t)
    let Jpre := conditionalTC p (fun z j=>(a z j,b z j)) (pair r t)-conditionalTC p a (pair r t)
    let Ri := fun j=> ∑ g,commonMass p a g*rawR (categoryLaw p a d (fun z=>b z j) g)
      (categoryLaw p (fun z=>a z j) d (fun z=>b z j) (g j))
    2*Jpre-(∑ j,∑ l,IT j l)+(∑ j,∑ l,I0 j l)=
      (∑ j,Ri j)+2*conditionalTC p b (pair a t) := by
  dsimp only
  rw [actual_Jpre_entropy_identity p p0 a b r t decode D]
  have Ej (j : J) := actual_nested_rawR_entropy p p0 p1 (fun z=>a z j) a (fun q=>q j)
    (fun _=>rfl) d (fun z=>b z j)
  have Uj (j : J) : (U ∘ fun z=>b z j)=t := funext (JointUnion j)
  simp_rw [Uj,Function.comp_def] at Ej
  simp_rw [Ej]
  simp only [Fintype.sum_bool, Bool.false_eq_true, if_false, if_true]
  have D2 : (∑ j,2*(hc p (fun z=>b z j) (pair (fun z=>a z j) t)-
      hc p (fun z=>b z j) (pair a t))) =
      2*((∑ j,hc p (fun z=>b z j) (pair (fun z=>a z j) t))-
        ∑ j,hc p (fun z=>b z j) (pair a t)) := by rw [←mul_sum,sum_sub_distrib]
  simp_rw [sum_add_distrib,sum_sub_distrib]
  rw [D2]
  ring

end FranklV22YZExteriorS4JPre
#print axioms FranklV22YZExteriorS4JPre.actual_S4_Jpre_information_allocation
