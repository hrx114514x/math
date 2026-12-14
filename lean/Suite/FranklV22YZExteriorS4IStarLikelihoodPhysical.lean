import Suite.FranklV22YZExteriorS4IStarLikelihoodNested
import Suite.FranklV22YZExteriorS4IStarPhysical

namespace FranklV22YZExteriorS4IStar
open Finset FranklV22YZReceiptFuture FranklV22YZExteriorS4JPre
open FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZEndpointSharpActual FranklV22YZEndpointGibbs
open scoped BigOperators
open Classical
local notation "hc" => FranklV22YZReceiptFuture.cond
variable {A : Type*} [Fintype A]

set_option maxHeartbeats 1800000 in
theorem actual_physical_three_return_S4_likelihood_budget {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (default : CompatibleReturns H X)
    (c : ℝ) (C0 : 0<c) :
    let w := supportedReturnWeight p d H X
    let a := returnedPrefixes H X
    let b := pairAt H X
    let r := receivedPrefix H X
    let t := unionAt H X
    let lam := (hObs w (r N)-hObs w (r 0))-∑ i∈range N,hc w (t i) (fun z=>a i z 0)
    let Γ := conditionalTC w (a 0) (r 0)
    let Jpre := ∑ i∈range N,(conditionalTC w (a (i+1)) (r (i+1))-conditionalTC w (a i) (r (i+1)))
    (∑ i∈range N,∑ j : Fin 3,∑ q,commonMass w (fun z=>a i z j) q*
        likelihoodSharp (categoryLaw w (fun z=>a i z j) default (fun z=>b i z j) q) c)/3
      ≤ (∑ i∈range N,∑ j : Fin 3,∑ g,commonMass w (a i) g*
        rawPsi (categoryLaw w (a i) default (fun z=>b i z j) g))/3
        +2*(1+c)*(2*lam-Γ-(1-1/3)*Jpre) := by
  dsimp only
  let w := supportedReturnWeight p d H X
  let a := returnedPrefixes H X
  let b := pairAt H X
  let K := 2*(1+c)
  have K0 : 0 ≤ K := by dsimp [K]; positivity
  have W0 := supported_return_weight_nonneg p p0 p1 d H X
  have W1 := supported_return_weight_total p p0 p1 d H X
  have L (i : ℕ) (j : Fin 3) :
      (∑ q,commonMass w (fun z=>a i z j) q*
        likelihoodSharp (categoryLaw w (fun z=>a i z j) default (fun z=>b i z j) q) c)
      ≤ (∑ g,commonMass w (a i) g*rawPsi (categoryLaw w (a i) default (fun z=>b i z j) g))
        +coefficientD w (a i) (b i) default j (fun _=>K) := by
    have F := actual_S4_likelihood_nested_score w W0 W1 (fun z=>a i z j) (a i) (fun g=>g j)
      (fun _=>rfl) default (fun z=>b i z j) c C0
    unfold coefficientD
    simpa only [K, KL, FranklV22YZLateS30RawPayments.finiteKL, mul_add,sum_add_distrib] using F
  have S := sum_le_sum (s:=range N) (fun i _=>sum_le_sum (s:=(univ : Finset (Fin 3))) (fun j _=>L i j))
  simp_rw [sum_add_distrib] at S
  have T := div_le_div_of_nonneg_right S (by norm_num : (0:ℝ)≤3)
  rw [add_div] at T
  refine T.trans (add_le_add_left ?_ _)
  exact actual_physical_three_return_Istar_budget p p0 p1 d H X default (fun _ _=>K) K K0
    (fun _ _ _=>le_rfl)
end FranklV22YZExteriorS4IStar
#print axioms FranklV22YZExteriorS4IStar.actual_physical_three_return_S4_likelihood_budget
