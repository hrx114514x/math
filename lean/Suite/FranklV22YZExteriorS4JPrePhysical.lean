import Suite.FranklV22YZExteriorS4JPre
import Suite.FranklV22YZExteriorActualReturnExchangeability
import Suite.FranklV22YZExteriorActualPhysicalMarkedReceipt

namespace FranklV22YZExteriorS4JPre
open Finset FranklV22YZReceiptFuture FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualReturnExchangeability
open FranklV22YZExteriorActualPhysicalMarkedReceipt
open scoped BigOperators
open Classical
local notation "hc" => FranklV22YZReceiptFuture.cond

variable {A P : Type*} [Fintype A] [Fintype P] [DecidableEq P]

abbrev CompatibleReturns {M N : ℕ} (H : A→Fin M→Bool) (X : A→Fin N→Bool) :=
  {z : ((Fin M→Fin 3) × (Fin N→Bool)) × (Fin 3→A×A) //
    ∀ j,finiteReceipt H X (z.2 j)=z.1}

noncomputable def supportedReturnWeight {M N : ℕ} (p : A→ℝ) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (z : CompatibleReturns H X) : ℝ :=
  originalJointTriple (fun a : A×A=>p a.1*p a.2) (finiteReceipt H X) d z.val

theorem supported_return_weight_nonneg {M N : ℕ} (p : A→ℝ) (p0 : ∀ a,0≤p a)
    (p1 : ∑ a,p a=1) (d : A×A) (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (z : CompatibleReturns H X) : 0≤supportedReturnWeight p d H X z := by
  let q : A×A→ℝ := fun a=>p a.1*p a.2
  have Q0 (a : A×A) : 0≤q a := mul_nonneg (p0 a.1) (p0 a.2)
  have Q1 : ∑ a,q a=1 := FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1
  have F := common_law_exact_factor q (finiteReceipt H X) d Q0 Q1
  exact mul_nonneg (F.1 z.val.1) (prod_nonneg (fun j _=>F.2.2.1 z.val.1 (z.val.2 j)))

/-- Literal early exterior predecessor R_i=(K,Z_{E<i}) is determined by
each own predecessor on the exact compatible-return support, so the
conditional TC identity applies without independence assumptions at C_i. -/
theorem actual_physical_Jpre_identity {M N k : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (d : A×A) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (pre : A→P)
    (high : P→Fin M→Bool) (old : P→Fin k→Bool) (place : Fin k→Fin N) (i : Fin N)
    (HH : ∀ a,high (pre a)=H a) (HX : ∀ a j,old (pre a) j=X a (place j)) :
    let w := supportedReturnWeight p d H X
    let a := fun (z : CompatibleReturns H X) (j : Fin 3)=>(pre (z.val.2 j).1,pre (z.val.2 j).2)
    let b := fun (z : CompatibleReturns H X) (j : Fin 3)=>(X (z.val.2 j).1 i,X (z.val.2 j).2 i)
    let r := fun (z : CompatibleReturns H X)=>(z.val.1.1,fun j=>z.val.1.2 (place j))
    let t := fun (z : CompatibleReturns H X)=>z.val.1.2 i
    conditionalTC w (fun z j=>(a z j,b z j)) (pair r t)-
      conditionalTC w a (pair r t) =
      (∑ j,(hc w (fun z=>b z j) (pair (fun z=>a z j) t)-
        hc w (fun z=>b z j) (pair a t)))+conditionalTC w b (pair a t) := by
  dsimp only
  let f := fun _ : Fin 3=>fun h : P×P=>
    (countPrefix (high h.1) (high h.2),fun j=>old h.1 j || old h.2 j)
  apply actual_Jpre_entropy_identity _ (supported_return_weight_nonneg p p0 p1 d H X) _ _ _ _ f
  intro j z
  change (z.val.1.1,fun l=>z.val.1.2 (place l))=f j (pre (z.val.2 j).1,pre (z.val.2 j).2)
  have Z := z.property j
  rw [←Z]
  apply Prod.ext
  · simp [f,finiteReceipt,HH]
  · funext l
    simp [f,finiteReceipt,HX]

end FranklV22YZExteriorS4JPre
#print axioms FranklV22YZExteriorS4JPre.actual_physical_Jpre_identity
