import Suite.FranklV22YZExteriorHistoricalPhysicalSeedChain
import Suite.FranklV22ThreeCopyTensorKL

namespace FranklV22YZExteriorHeldReference
open Finset Real FranklV22YZLateS30LiteralPrefix FranklV22YZEndpointGibbs
open FranklV22YZExteriorLiteralConditionalCategory FranklV22YZExteriorS4ConditionalInfo
open FranklV22YZExteriorS4JPre FranklV22YZReceiptFuture
open FranklV22YZExteriorActualMarkedReceiptTower (event_nonneg)
open scoped BigOperators
open Classical
variable {Ω J B V : Type*} [Fintype Ω] [Fintype J] [Fintype B] [Fintype V]
  [DecidableEq J] [DecidableEq B] [DecidableEq V]

/-- Conditional product-reference decomposition, allowing all structural
zeros off the exact held fibres. This is the input KL charge in bd10. -/
theorem held_input_product_KL_exact (w : Ω→ℝ) (w0 : ∀ z,0≤w z) (w1 : ∑ z,w z=1)
    (o : Ω→V) (d : Ω) (b : Ω→J→B) (q : V→B→ℝ)
    (Support : ∀ v z,0<commonMass w o v→0<categoryLaw w o d b v z→∀ j,0<q v (z j)) :
    (∑ v,commonMass w o v*KL (categoryLaw w o d b v) (fun z=>∏ j,q v (z j)))=
      conditionalTC w b o+
        ∑ j,∑ v,commonMass w o v*KL (categoryLaw w o d (fun z=>b z j) v) (q v) := by
  let P := categoryLaw w o d b
  let m := fun j=>categoryLaw w o d (fun z=>b z j)
  let μ := commonMass w o
  have F := common_law_exact_factor w o d w0 w1
  have E (v : V) (j : J) : FranklV22ThreeCopyTensorKL.marginal (P v) j=m j v :=
    push_category_law w o d b v (fun z=>z j)
  have C (v : V) : μ v*KL (P v) (fun z=>∏ j,q v (z j))=
      μ v*((∑ j,H (m j v))-H (P v))+(∑ j,μ v*KL (m j v) (q v)) := by
    rcases eq_or_lt_of_le (F.1 v) with Z|Z
    · simp [μ,←Z]
    · have A := FranklV22ThreeCopyTensorKL.product_cross (P v) (fun _=>q v)
        (fun z=>event_nonneg _ (F.2.2.1 v) _) (fun z Zp=>Support v z Z Zp)
      simp_rw [E v] at A
      unfold KL H FranklV22YZEndpointGibbs.E
      simp_rw [mul_sub,sum_sub_distrib,sum_neg_distrib]
      have D : (∑ z,P v z*log (∏ j,q v (z j))) = ∑ j,∑ a,m j v a*log (q v a) := by
        simpa only [sum_neg_distrib,neg_inj] using A
      rw [D]
      simp only [mul_add,mul_sub,sum_sub_distrib,←mul_sum, sum_neg_distrib]
      ring
  change (∑ v,μ v*KL (P v) (fun z=>∏ j,q v (z j)))=_
  simp_rw [C,sum_add_distrib,mul_sub,mul_sum,sum_sub_distrib]
  unfold conditionalTC
  simp_rw [conditional_entropy_as_weighted_posterior w w0 w1 o d]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun v j=>μ v*H (m j v)),
    sum_comm (s:=univ) (t:=univ) (f:=fun v j=>μ v*KL (m j v) (q v))]

end FranklV22YZExteriorHeldReference
#print axioms FranklV22YZExteriorHeldReference.held_input_product_KL_exact
