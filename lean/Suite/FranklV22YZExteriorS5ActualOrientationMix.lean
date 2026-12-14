import Suite.FranklV22YZExteriorS5ActualOrientationCauchy

namespace FranklV22YZExteriorS5ActualOrientationMix
open Finset Real FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorS5ActualOrientationMoments
open FranklV22YZExteriorS5ActualOrientationCauchy
open scoped BigOperators
open Classical
variable {A R J : Type*} [Fintype A] [Fintype R] [Fintype J]

private theorem sqrt_finset_product {I : Type*} (s : Finset I) (v : I→ℝ)
    (V : ∀ i,0≤v i) : √(∏ i∈s,v i)=∏ i∈s,√(v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s N IH =>
    rw [prod_insert N,prod_insert N,Real.sqrt_mul (V i),IH]

noncomputable def sideMass (q : A×A→ℝ) (hist : A×A→J) (d : A×A)
    (om : A→Bool) (h : J) (s : Fin 2) :=
  oneReturnEvent (commonLaw q hist d h) (if s=0 then soleLeft om else soleRight om)

noncomputable def gateHistoryWeight {k : ℕ} (p : A×A→ℝ) (receipt : A×A→R)
    (hist : A×A→J) (d : A×A) (gate : R→Bool) (r : R) (h : Fin k→J) :=
  (if gate r then commonMass p receipt r else 0)*
    (∏ a,commonMass (commonLaw p receipt d r) hist (h a))

noncomputable def orientationMass {k : ℕ} (p : A×A→ℝ) (receipt : A×A→R)
    (hist : A×A→J) (d : A×A) (gate : R→Bool) (om : A→Bool)
    (h : Fin k→J) (σ : Fin k→Fin 2) :=
  ∑ r,gateHistoryWeight p receipt hist d gate r h *
    ∏ a,sideMass (commonLaw p receipt d r) hist d om (h a) (σ a)

/-- First Cauchy on the original gated receipt mixture. The histories have
the product of their individual conditional masses, and the two products
are evaluated from the true conditional sole-omission probabilities. -/
theorem actual_orientation_history_cauchy {k : ℕ}
    (p : A×A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (gate : R→Bool) (om : A→Bool)
    (σ τ : Fin k→Fin 2) :
    (∑ r,(if gate r then commonMass p receipt r else 0)*
      ∏ a,∑ h,commonMass (commonLaw p receipt d r) hist h*√(
         sideMass (commonLaw p receipt d r) hist d om h (σ a) *
         sideMass (commonLaw p receipt d r) hist d om h (τ a))) ≤
      ∑ h,√(orientationMass p receipt hist d gate om h σ *
             orientationMass p receipt hist d gate om h τ) := by
  classical
  let q := commonLaw p receipt d
  let w := fun r=>if gate r then commonMass p receipt r else 0
  let m := fun r=>commonMass (q r) hist
  let x := fun r h a=>sideMass (q r) hist d om h (σ a)
  let y := fun r h a=>sideMass (q r) hist d om h (τ a)
  have P := common_law_exact_factor p receipt d p0 p1
  have M (r : R) := common_law_exact_factor (q r) hist d (P.2.2.1 r) (P.2.2.2.1 r)
  have W0 (r : R) : 0≤w r := by unfold w; split <;> first | exact P.1 r | exact le_rfl
  have X0 (r : R) (h : J) (a : Fin k) : 0≤x r h a := event_nonneg _ ((M r).2.2.1 h) _
  have Y0 (r : R) (h : J) (a : Fin k) : 0≤y r h a := event_nonneg _ ((M r).2.2.1 h) _
  change (∑ r,w r*∏ a,∑ h,m r h*√(x r h a*y r h a))≤_
  have eq (r : R) : (w r*∏ a,∑ h,m r h*√(x r h a*y r h a))=
      ∑ h : Fin k→J,(w r*∏ a,m r (h a))*
        √((∏ a,x r (h a) a)*(∏ a,y r (h a) a)) := by
    rw [Fintype.prod_sum,mul_sum]
    apply sum_congr rfl
    intro h _
    rw [←Finset.prod_mul_distrib,sqrt_finset_product _ _ (fun a=>mul_nonneg (X0 r (h a) a) (Y0 r (h a) a))]
    rw [Finset.prod_mul_distrib]
    ring
  simp only [eq]
  rw [sum_comm]
  apply sum_le_sum
  intro h _
  exact original_orientation_gram_conditional _ _ _
    (fun r=>mul_nonneg (W0 r) (prod_nonneg fun a _=>(M r).1 (h a)))
    (fun r=>prod_nonneg fun a _=>X0 r (h a) a)
    (fun r=>prod_nonneg fun a _=>Y0 r (h a) a)

end FranklV22YZExteriorS5ActualOrientationMix
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_orientation_history_cauchy
