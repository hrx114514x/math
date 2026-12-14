import Suite.FranklV22YZExteriorActualB6PaidTelescope
import Suite.FranklV22YZExteriorS4ConditionalInfo

namespace FranklV22YZExteriorActualPhysicalOverflowBudget
open Finset FranklV22YZLateS30LiteralPrefix FranklV22YZReceiptFuture
open FranklV22YZExteriorS4ConditionalInfo
open FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorActualMarkedMoments
open FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZLateS30RawPayments (countReceiptInfo_nonnegative)
open scoped BigOperators
open Classical
variable {A : Type*} [Fintype A]

private theorem original_finite_conditioning_information_nonnegative {Ω B C D : Type*}
    [Fintype Ω] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (z : Ω→B) (K : Ω→C) (A : Ω→D) (d : Ω) :
    0≤mi p z A K := by
  let f := pair K A
  let Project : C×D→C := Prod.fst
  have Match (a : Ω) : K a=Project (f a) := rfl
  have F := common_law_exact_factor p f d p0 p1
  have G := common_law_exact_factor p K d p0 p1
  have S := countReceiptInfo_nonnegative (commonMass p f) (categoryLaw p f d z)
    (fun s=>categoryLaw p K d z (Project s)) F.1
    (fun c q=>event_nonneg _ (F.2.2.1 c) _) (fun c q=>event_nonneg _ (G.2.2.1 (Project c)) _)
    (fun c=>categoryLaw_normalized p p0 p1 f d z c)
    (fun c=>categoryLaw_normalized p p0 p1 K d z (Project c))
    (by
      intro c b C0 X
      obtain ⟨t,T,V⟩ := (categoryLaw_positive_iff p p0 p1 f d z c b).mp X
      obtain ⟨U,W⟩ := (positive_common_support p p0 p1 f d C0 t).mp V
      have Q : K t=Project c := (Match t).trans (congrArg Project U)
      have K0 : 0<commonMass p K (Project c) := by
        rw [←Q]
        exact common_receipt_mass_positive_of_witness p p0 K t W
      exact (categoryLaw_positive_iff p p0 p1 K d z (Project c) b).mpr
        ⟨t,T,(positive_common_support p p0 p1 K d K0 t).mpr ⟨Q,W⟩⟩)
  have H := actual_nested_conditional_KL_entropy_gap p p0 p1 K f Project Match d z
  rw [H] at S
  exact S

set_option maxHeartbeats 750000 in
theorem actualExteriorIota_nonnegative {M N : ℕ} (p : A→ℝ)
    (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) : 0≤actualExteriorIota p H X := by
  unfold actualExteriorIota
  dsimp only
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let hi := fun a : A×A=>(H a.1,H a.2)
  let bits := fun j (a : A×A)=>(X a.1 j,X a.2 j)
  let K := fun a : A×A=>countPrefix (H a.1) (H a.2)
  let Z := fun a : A×A=>fun j=>face (bits j a)
  have F := original_finite_conditioning_information_nonnegative w
    (fun z=>mul_nonneg (p0 z.1) (p0 z.2)) (om_pair_law_normalized p p1) Z K (literalPre N 0 hi bits) d
  exact F

/-- Positivity of the original exterior receipt surplus, from its exact
physical ν telescope and nonnegative original high-panel information. -/
theorem actualExteriorLambda_nonnegative {M N : ℕ} (p : A→ℝ)
    (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) : 0≤actualExteriorLambda p H X := by
  have E := actual_exterior_receipt_fin_telescope p p0 p1 H X d
  have H0 := actualExteriorIota_nonnegative p p0 p1 H X d
  have NU : 0≤∑ i : Fin N,physicalν p (actualArmPre H X i.val) H X d i :=
    Finset.sum_nonneg (fun i _=>physicalν_nonnegative p p0 p1 (actualArmPre H X i.val) H X d i)
  linarith only [E,H0,NU]

end FranklV22YZExteriorActualPhysicalOverflowBudget
#print axioms FranklV22YZExteriorActualPhysicalOverflowBudget.actualExteriorLambda_nonnegative
