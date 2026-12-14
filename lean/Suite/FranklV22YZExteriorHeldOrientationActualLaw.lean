import Suite.FranklV22YZExteriorHeldOrientationActualMarginal
import Suite.FranklV22YZExteriorS4S5Transport

namespace FranklV22YZExteriorHeldReference
open Finset Real FranklV22YZLateS30LiteralPrefix FranklV22YZEndpointGibbs
open FranklV22YZExteriorReturnedPoolProjection FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorLiteralConditionalCategory FranklV22YZExteriorHistoricalSeed
open FranklV22YZExteriorActualPhysicalMarkedReceipt FranklV22YZExteriorS4S5Transport
open scoped BigOperators
open Classical
variable {A : Type*} [Fintype A]

def actualSourceHighCount {M : ℕ} (H : A→Fin M→Bool) (a : A×A) : Fin M→Fin 3 :=
  fun i=>countBit (H a.1 i) (H a.2 i)

def actualHighPairs {M j : ℕ} (H : A→Fin M→Bool) (z : (A×A)×(Fin j→A×A)) :
    Fin j→Fin M→Bool×Bool := fun b i=>(H (z.2 b).1 i,H (z.2 b).2 i)

def projectActualHeldHigh {M j : ℕ} (H : A→Fin M→Bool) (v : Fin M→Fin 3)
    (z : (A×A)×(Fin j→A×A)) : Fin j→HeldHighPair v :=
  if C : ∀ b,pairCountWord (actualHighPairs H z b)=v
  then fun b=>⟨actualHighPairs H z b,C b⟩
  else fun _=>⟨heldDecode v (fun _=>false),heldDecode_count v (fun _=>false)⟩

theorem actual_positive_retained_redraws_held {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (z : (A×A)×(Fin j→A×A))
    (W : 0<retainedSourceAndReturns p d H X j z) :
    ∀ b,pairCountWord (actualHighPairs H z b)=actualSourceHighCount H z.1 := by
  let pP : A×A→ℝ := fun a=>p a.1*p a.2
  let rc := finiteReceipt H X
  let q := commonLaw pP rc d (rc z.1)
  have P0 : ∀ a,0≤pP a := fun a=>mul_nonneg (p0 a.1) (p0 a.2)
  have P1 : ∑ a,pP a=1 := FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1
  have F := common_law_exact_factor pP rc d P0 P1
  change 0<pP z.1*(∏ b,q (z.2 b)) at W
  have Pz : 0<pP z.1 := by
    rcases eq_or_lt_of_le (P0 z.1) with Z|Z
    · simp [←Z] at W
    · exact Z
  have R := common_receipt_mass_positive_of_witness pP P0 rc z.1 Pz
  intro b
  have Pb : 0<q (z.2 b) := by
    rcases eq_or_lt_of_le (F.2.2.1 (rc z.1) (z.2 b)) with Z|Z
    · have E : (∏ c,q (z.2 c))=0 := prod_eq_zero (mem_univ b) Z.symm
      simp [E] at W
    · exact Z
  have C := (positive_common_support pP P0 P1 rc d R (z.2 b)).mp Pb
  exact congrArg Prod.fst C.1

noncomputable def actualHeldHighLaw {M N j : ℕ}
    (p : A→ℝ) (d : A×A) (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (v : Fin M→Fin 3) (df : (A×A)×(Fin j→A×A)) :
    (Fin j→HeldHighPair v)→ℝ :=
  categoryLaw (retainedSourceAndReturns p d H X j) (actualSourceHighCount H ∘ Prod.fst) df
    (projectActualHeldHigh H v) v

theorem actual_held_high_pool_push {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (v : Fin M→Fin 3) (df : (A×A)×(Fin j→A×A))
    (V : 0<commonMass (retainedSourceAndReturns p d H X j) (actualSourceHighCount H ∘ Prod.fst) v)
    (s : Fin j→Bool) :
    push (fun z i=>heldPoolPresent z s i) (actualHeldHighLaw p d H X v df)=
      categoryLaw (retainedSourceAndReturns p d H X j) (actualSourceHighCount H ∘ Prod.fst) df
        (originalOrientedHighPool H s) v := by
  unfold actualHeldHighLaw
  rw [FranklV22YZExteriorS4ConditionalInfo.push_category_law]
  let w := retainedSourceAndReturns p d H X j
  let o := actualSourceHighCount H ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let q := commonLaw w o df v
  have P := retained_original_and_returns_normalized p p0 p1 d H X j
  have F0 := (common_law_exact_factor w o df P.1 P.2).2.2.1 v
  funext u
  unfold categoryLaw oneReturnEvent
  apply sum_congr rfl
  intro z _
  rcases eq_or_lt_of_le (F0 z) with Z|Z
  · have Z0 : commonLaw w o df v z=0 := Z.symm
    change _=_
    simp [show commonLaw (retainedSourceAndReturns p d H X j) (actualSourceHighCount H ∘ Prod.fst) df v z=0 from Z0]
  · obtain ⟨O,W⟩ := (positive_common_support w P.1 P.2 o df V z).mp Z
    have A : ∀ b,pairCountWord (actualHighPairs H z b)=v := fun b=>
      (actual_positive_retained_redraws_held p p0 p1 d H X z W b).trans O
    have G : (fun i=>heldPoolPresent (projectActualHeldHigh H v z) s i)=originalOrientedHighPool H s z := by
      funext i
      unfold projectActualHeldHigh
      rw [dif_pos A]
      rfl
    have G' : ((fun x i=>heldPoolPresent x s i) ∘ projectActualHeldHigh H v) z=
        originalOrientedHighPool H s z := G
    by_cases Z : originalOrientedHighPool H s z=u
    · have E := G'.trans Z
      simp only [E,Z,if_true]
    · have E : ((fun x i=>heldPoolPresent x s i) ∘ projectActualHeldHigh H v) z≠u :=
        fun A=>Z (G'.symm.trans A)
      simp only [E,Z,if_false]

end FranklV22YZExteriorHeldReference
#print axioms FranklV22YZExteriorHeldReference.actual_held_high_pool_push
