import Suite.FranklV22YZExteriorS4JPrePhysical
import Suite.FranklV22YZExteriorS4JPreAllocation

namespace FranklV22YZExteriorS4JPre
open Finset FranklV22YZReceiptFuture FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualReturnExchangeability FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZEndpointSharpActual (AB U F S rawR)
open FranklV22YZExteriorLiteralConditionalCategory
open scoped BigOperators
open Classical
local notation "hc" => FranklV22YZReceiptFuture.cond
variable {A P : Type*} [Fintype A] [Fintype P] [DecidableEq P]

theorem supported_return_weight_total {M N : ℕ} (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (d : A×A) (H : A→Fin M→Bool) (X : A→Fin N→Bool) :
    ∑ z : CompatibleReturns H X,supportedReturnWeight p d H X z=1 := by
  classical
  let q : A×A→ℝ := fun a=>p a.1*p a.2
  let r := finiteReceipt H X
  have Q0 (a : A×A) : 0≤q a := mul_nonneg (p0 a.1) (p0 a.2)
  have Q1 : ∑ a,q a=1 := FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1
  have F := common_law_exact_factor q r d Q0 Q1
  let w := originalJointTriple q r d
  change (∑ z : CompatibleReturns H X,w z.val)=1
  calc
    _ = ∑ z ∈ univ.filter (fun z=>∀ j,r (z.2 j)=z.1),w z := by
      rw [Finset.sum_subtype (p:=fun z : ((Fin M→Fin 3) × (Fin N→Bool)) × (Fin 3→A×A)=>
        ∀ j,finiteReceipt H X (z.2 j)=z.1) _ (fun _=>by simp [r])]
    _ = ∑ z,w z := by
      apply sum_subset (filter_subset _ _)
      intro z _ J
      have V : ¬∀ j,r (z.2 j)=z.1 := by simpa using J
      obtain ⟨j,W⟩ := not_forall.mp V
      unfold w originalJointTriple
      rcases eq_or_lt_of_le (F.1 z.1) with Q|Q
      · rw [←Q,zero_mul]
      · have QZ : commonLaw q r d z.1 (z.2 j)=0 := by simp [commonLaw,commonJoint,Q.ne',W]
        rw [prod_eq_zero (mem_univ j) QZ,mul_zero]
    _ = 1 := by
      unfold w originalJointTriple
      rw [Fintype.sum_prod_type]
      simp_rw [←mul_sum]
      have J (r₀) : (∑ z : Fin 3→A×A,∏ j,commonLaw q r d r₀ (z j))=1 := by
        rw [←Fintype.prod_sum (fun (_ : Fin 3) a=>commonLaw q r d r₀ a)]
        simp [F.2.2.2.1 r₀]
      simp_rw [J,mul_one]
      exact F.2.1

theorem actual_physical_S4_information_allocation {M N k : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (d : A×A) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (pre : A→P)
    (high : P→Fin M→Bool) (old : P→Fin k→Bool) (place : Fin k→Fin N) (i : Fin N)
    (HH : ∀ a,high (pre a)=H a) (HX : ∀ a j,old (pre a) j=X a (place j))
    (deflt : CompatibleReturns H X) :
    let w := supportedReturnWeight p d H X
    let a := fun (z : CompatibleReturns H X) (j : Fin 3)=>(pre (z.val.2 j).1,pre (z.val.2 j).2)
    let b := fun (z : CompatibleReturns H X) (j : Fin 3)=>(X (z.val.2 j).1 i,X (z.val.2 j).2 i)
    let r := fun (z : CompatibleReturns H X)=>(z.val.1.1,fun j=>z.val.1.2 (place j))
    let t := fun (z : CompatibleReturns H X)=>z.val.1.2 i
    let u := fun (j : Fin 3) (l : Bool) z=>if l then S (b z j) else F (b z j)
    let I0 := fun j l=>hc w (u j l) (fun z=>a z j)-hc w (u j l) a
    let IT := fun j l=>hc w (u j l) (pair (fun z=>a z j) t)-hc w (u j l) (pair a t)
    let Jpre := conditionalTC w (fun z j=>(a z j,b z j)) (pair r t)-conditionalTC w a (pair r t)
    let Ri := fun j=> ∑ g,commonMass w a g*rawR (categoryLaw w a deflt (fun z=>b z j) g)
      (categoryLaw w (fun z=>a z j) deflt (fun z=>b z j) (g j))
    2*Jpre-(∑ j,∑ l,IT j l)+(∑ j,∑ l,I0 j l)=
      (∑ j,Ri j)+2*conditionalTC w b (pair a t) := by
  dsimp only
  let f := fun _ : Fin 3=>fun h : P×P=>
    (countPrefix (high h.1) (high h.2),fun j=>old h.1 j || old h.2 j)
  apply actual_S4_Jpre_information_allocation _ (supported_return_weight_nonneg p p0 p1 d H X)
    (supported_return_weight_total p p0 p1 d H X) _ _ _ _ deflt f
  · intro j z
    change (z.val.1.1,fun l=>z.val.1.2 (place l))=f j (pre (z.val.2 j).1,pre (z.val.2 j).2)
    have Z := z.property j
    rw [←Z]
    apply Prod.ext
    · simp [f,finiteReceipt,HH]
    · funext l
      simp [f,finiteReceipt,HX]
  · intro j z
    exact congrFun (congrArg Prod.snd (z.property j)) i

end FranklV22YZExteriorS4JPre
#print axioms FranklV22YZExteriorS4JPre.actual_physical_S4_information_allocation
