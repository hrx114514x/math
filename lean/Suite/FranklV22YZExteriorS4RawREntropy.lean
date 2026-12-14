import Suite.FranklV22YZExteriorS4ConditionalInfo
import Suite.FranklV22YZExteriorS4JPre
import Suite.FranklV22YZActualSharpConditional
import Mathlib.Tactic.Convert

namespace FranklV22YZExteriorS4ConditionalInfo
open Finset FranklV22YZEndpointGibbs FranklV22YZEndpointSharpActual
open FranklV22YZReceiptFuture FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorReturnedPoolProjection (oneReturnEvent)
open FranklV22YZLateS30RawPayments (countReceiptInfo finiteKL)
open FranklV22YZExteriorS4JPre (conditional_entropy_pair_chain)
open scoped BigOperators
open Classical
local notation "hc" => FranklV22YZReceiptFuture.cond
variable {Ω C G : Type*} [Fintype Ω] [Fintype C] [Fintype G] [DecidableEq C] [DecidableEq G]

theorem push_category_law {K D : Type*} [Fintype K] [Fintype D] [DecidableEq D]
    (p : Ω→ℝ) (c : Ω→C) (d : Ω) (next : Ω→K) (r : C) (f : K→D) :
    push f (categoryLaw p c d next r)=categoryLaw p c d (f ∘ next) r := by
  funext j
  have H := push_category_event (commonLaw p c d r) next (fun k=>f k=j)
  unfold categoryLaw push
  rw [sum_filter]
  unfold oneReturnEvent at H ⊢
  convert H

theorem conditional_entropy_derived_bit (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (c : Ω→C) (b : Ω→AB) :
    hc p b c=hc p (U ∘ b) c+hc p b (pair c (U ∘ b)) := by
  have E : hc p (pair (U ∘ b) b) c=hc p b c := by
    unfold FranklV22YZReceiptFuture.cond
    have H : hObs p (pair c (pair (U ∘ b) b))=hObs p (pair c b) :=
      det_relabel_equal p p0 _ _
        ⟨fun z=>(z.1,z.2.2),rfl⟩
        ⟨fun z=>(z.1,(U z.2,z.2)),rfl⟩
    rw [H]
  rw [←E,conditional_entropy_pair_chain p p0 (U ∘ b) b c]

/-- Exact S4 per-return average R in entropy units. Both beliefs are real
finite nested categorical forecasts of the very same binary pair. -/
theorem actual_nested_rawR_entropy (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (coarse : Ω→C) (fine : Ω→G) (down : G→C) (D : ∀ z,coarse z=down (fine z))
    (d : Ω) (b : Ω→AB) :
    let t := U ∘ b
    let I := fun (x : Ω→Bool)=>hc p x coarse-hc p x fine
    let IT := fun (x : Ω→Bool)=>hc p x (pair coarse t)-hc p x (pair fine t)
    (∑ g,commonMass p fine g*rawR (categoryLaw p fine d b g) (categoryLaw p coarse d b (down g))) =
      2*(hc p b (pair coarse t)-hc p b (pair fine t))-IT (F ∘ b)-IT (S ∘ b)+I (F ∘ b)+I (S ∘ b) := by
  dsimp only
  let PC := fun g=>categoryLaw p fine d b g
  let QC := fun g=>categoryLaw p coarse d b (down g)
  let wt := commonMass p fine
  have E1 := actual_nested_conditional_KL_entropy_gap p p0 p1 coarse fine down D d b
  have E2 := actual_nested_conditional_KL_entropy_gap p p0 p1 coarse fine down D d (J₁ ∘ b)
  have E3 := actual_nested_conditional_KL_entropy_gap p p0 p1 coarse fine down D d (J₂ ∘ b)
  have E4 := actual_nested_conditional_KL_entropy_gap p p0 p1 coarse fine down D d (F ∘ b)
  have E5 := actual_nested_conditional_KL_entropy_gap p p0 p1 coarse fine down D d (S ∘ b)
  have A (g : G) : wt g*rawR (PC g) (QC g) =
      2*(wt g*finiteKL (PC g) (QC g))-
      wt g*finiteKL (categoryLaw p fine d (J₁ ∘ b) g) (categoryLaw p coarse d (J₁ ∘ b) (down g))-
      wt g*finiteKL (categoryLaw p fine d (J₂ ∘ b) g) (categoryLaw p coarse d (J₂ ∘ b) (down g))+
      wt g*finiteKL (categoryLaw p fine d (F ∘ b) g) (categoryLaw p coarse d (F ∘ b) (down g))+
      wt g*finiteKL (categoryLaw p fine d (S ∘ b) g) (categoryLaw p coarse d (S ∘ b) (down g)) := by
    unfold PC QC rawR
    simp_rw [push_category_law]
    unfold finiteKL KL
    ring
  change (∑ g,wt g*rawR (PC g) (QC g))=_
  simp_rw [A,sum_add_distrib,sum_sub_distrib,←mul_sum]
  change 2*countReceiptInfo wt _ _-countReceiptInfo wt _ _-countReceiptInfo wt _ _+
    countReceiptInfo wt _ _+countReceiptInfo wt _ _=_
  rw [E1,E2,E3,E4,E5]
  have X1 : J₁ ∘ b=pair (U ∘ b) (F ∘ b) := rfl
  have X2 : J₂ ∘ b=pair (U ∘ b) (S ∘ b) := rfl
  rw [X1,X2]
  simp only [conditional_entropy_pair_chain p p0]
  rw [conditional_entropy_derived_bit p p0 coarse b, conditional_entropy_derived_bit p p0 fine b]
  ring

end FranklV22YZExteriorS4ConditionalInfo
#print axioms FranklV22YZExteriorS4ConditionalInfo.actual_nested_rawR_entropy
