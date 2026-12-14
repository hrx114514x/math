import Suite.FranklV22YZExteriorHistoricalSeed
import Suite.FranklV22YZExteriorHistoricalScalar
import Suite.FranklV22YZExteriorReturnedHistoryFactor

namespace FranklV22YZExteriorHistoricalSeed
open Finset FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZEndpointSharpActual
open scoped BigOperators
open Classical
variable {A P : Type*} [Fintype A]

theorem actual_original_pair_hist_seed_mix (p : A→ℝ) (pre : A→P) (bit : A→Bool)
    (l r : P) (j : ℕ)
    (L : 0<oneReturnEvent p (fun a=>pre a=l)) (R : 0<oneReturnEvent p (fun a=>pre a=r)) :
    let x := oneReturnEvent p (fun a=>pre a=l ∧ bit a=true)/oneReturnEvent p (fun a=>pre a=l)
    let y := oneReturnEvent p (fun a=>pre a=r ∧ bit a=true)/oneReturnEvent p (fun a=>pre a=r)
    let q : A×A→ℝ := fun a=>p a.1*p a.2
    (∑ a : A×A,if pre a.1=l ∧ pre a.2=r
      then q a*sourceSeedPresence j (countBit (bit a.1) (bit a.2)) else 0) /
      oneReturnEvent q (fun a=>pre a.1=l ∧ pre a.2=r) =
      historicalPresence j x y := by
  dsimp only
  let q : A×A→ℝ := fun a=>p a.1*p a.2
  let E := fun a : A×A=>pre a.1=l ∧ pre a.2=r
  let B := fun a : A×A=>(bit a.1,bit a.2)
  let f := fun b : AB=>sourceSeedPresence j (countBit b.1 b.2)
  let T := fun u=>oneReturnEvent p (fun a=>pre a=u)
  let V := fun u b=>oneReturnEvent p (fun a=>pre a=u ∧ bit a=b)
  let x := V l true/T l
  let y := V r true/T r
  have Part (u : P) : V u false+V u true=T u := by
    unfold V T oneReturnEvent
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro a _
    by_cases E : pre a=u <;> cases B : bit a <;> simp [E,B]
  have Om (u : P) (P0 : 0<T u) (b : Bool) :
      V u b/T u = FranklV22YZEndpointBB.om (1-V u true/T u) b := by
    cases b
    · simp only [FranklV22YZEndpointBB.om,if_false]
      apply (div_eq_iff P0.ne').2
      field_simp
      linarith only [Part u]
    · simp [FranklV22YZEndpointBB.om]
  have Evt (b : AB) :
      oneReturnEvent q (fun a=>E a∧B a=b)/oneReturnEvent q E=Q (1-x) (1-y) b := by
    have Z (a : A×A) : (E a∧B a=b) ↔ pre a.1=l ∧ pre a.2=r ∧ bit a.1=b.1 ∧ bit a.2=b.2 := by
      unfold E B
      rw [Prod.ext_iff]
      tauto
    simp_rw [Z]
    have Factor := actual_input_pair_forecast_factor p pre bit l r b.1 b.2
    dsimp only at Factor
    change _ = Q (1-x) (1-y) b
    rw [Factor]
    change V l b.1/T l*(V r b.2/T r)=_
    rw [Om l L b.1, Om r R b.2]
    rfl
  have Distribute :
      (∑ a,if E a then q a*f (B a) else 0) =
      ∑ b,oneReturnEvent q (fun a=>E a∧B a=b)*f b := by
    unfold oneReturnEvent
    simp_rw [sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_eq_single (B a)]
    · by_cases Z : E a <;> simp [Z]
    · intro b _ NE
      simp [Ne.symm NE]
    · simp
  change (∑ a,if E a then q a*f (B a) else 0)/oneReturnEvent q E=historicalPresence j x y
  rw [Distribute,sum_div]
  simp_rw [mul_div_right_comm,Evt]
  exact historical_seed_conditional_presence_mix j x y

end FranklV22YZExteriorHistoricalSeed
#print axioms FranklV22YZExteriorHistoricalSeed.actual_original_pair_hist_seed_mix
