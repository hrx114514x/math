import Suite.FranklV22YZExteriorActualMarkCubicGrouping

namespace FranklV22YZExteriorActualMarkedSingleReturn
open Finset FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZLateS30LiteralPrefix
open scoped BigOperators
variable {A : Type*} [Fintype A]

theorem event_prod (p : A→ℝ) (P Q : A→Prop) :
    oneReturnEvent (fun z : A×A=>p z.1*p z.2) (fun z=>P z.1 ∧ Q z.2) =
      oneReturnEvent p P * oneReturnEvent p Q := by
  classical
  unfold oneReturnEvent
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases L : P a <;> by_cases R : Q b <;> simp [L,R]

theorem event_disjoint_add (p : A→ℝ) (P Q : A→Prop)
    (D : ∀ a, P a → Q a → False) :
    oneReturnEvent p (fun z=>P z ∨ Q z) = oneReturnEvent p P + oneReturnEvent p Q := by
  classical
  unfold oneReturnEvent
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases L : P a
  · have R : ¬Q a := fun h=>D a L h
    simp [L,R]
  · by_cases R : Q a <;> simp [L,R]

def low (eps : ℝ) (x : ℝ) : Prop := 0≤x ∧ x≤eps
def high (eps U : ℝ) (x : ℝ) : Prop := eps<x ∧ x≤U
def marked (eps U : ℝ) (x : A→ℝ) (z : A×A) : Prop :=
  (high eps U (x z.1) ∧ low eps (x z.2)) ∨
    (low eps (x z.1) ∧ high eps U (x z.2))

def highSole (eps U : ℝ) (x : A→ℝ) (om : A→Bool) (z : A×A) : Prop :=
  ((high eps U (x z.1) ∧ om z.1=true) ∧ (low eps (x z.2) ∧ om z.2=false)) ∨
    ((low eps (x z.1) ∧ om z.1=false) ∧ (high eps U (x z.2) ∧ om z.2=true))

def markedSplit (eps U : ℝ) (x : A→ℝ) (om : A→Bool) (z : A×A) : Prop :=
  marked eps U x z ∧ om z.1≠om z.2

def markedOmission (eps U : ℝ) (x : A→ℝ) (om : A→Bool) (z : A×A) : Prop :=
  ((high eps U (x z.1) ∧ om z.1=true) ∧ (low eps (x z.2) ∧ om z.2=true)) ∨
    ((low eps (x z.1) ∧ om z.1=true) ∧ (high eps U (x z.2) ∧ om z.2=true))

omit [Fintype A] in
theorem highSole_subset_split (eps U : ℝ) (x : A→ℝ) (om : A→Bool) (z : A×A) :
    highSole eps U x om z → markedSplit eps U x om z := by
  intro h
  rcases h with ⟨⟨L,B⟩,⟨R,D⟩⟩|⟨⟨L,B⟩,⟨R,D⟩⟩
  · exact ⟨Or.inl ⟨L,R⟩,by simp [B,D]⟩
  · exact ⟨Or.inr ⟨L,R⟩,by simp [B,D]⟩

/-- Exact two-orientation masses before observing the common receipt. -/
theorem original_single_marked_masses (p : A→ℝ) (eps U : ℝ) (x : A→ℝ) (om : A→Bool) :
    let q := oneReturnEvent p (fun a=>high eps U (x a) ∧ om a=true)
    let ell := oneReturnEvent p (fun a=>low eps (x a) ∧ om a=false)
    let leak := oneReturnEvent p (fun a=>low eps (x a) ∧ om a=true)
    let law := fun z : A×A=>p z.1*p z.2
    oneReturnEvent law (highSole eps U x om)=2*q*ell ∧
    oneReturnEvent law (markedOmission eps U x om)=2*q*leak := by
  dsimp only
  let P : A→Prop := fun a=>high eps U (x a) ∧ om a=true
  let Q : A→Prop := fun a=>low eps (x a) ∧ om a=false
  let V : A→Prop := fun a=>low eps (x a) ∧ om a=true
  change oneReturnEvent _ (fun (z : A×A)=>(P z.1∧Q z.2)∨(Q z.1∧P z.2)) =
      2*oneReturnEvent p P*oneReturnEvent p Q ∧
    oneReturnEvent _ (fun (z : A×A)=>(P z.1∧V z.2)∨(V z.1∧P z.2)) =
      2*oneReturnEvent p P*oneReturnEvent p V
  constructor
  · rw [event_disjoint_add _ _ _,event_prod p P Q,event_prod p Q P]
    · ring
    · intro a L R
      exact (not_lt_of_ge R.1.1.2) L.1.1.1
  · rw [event_disjoint_add _ _ _,event_prod p P V,event_prod p V P]
    · ring
    · intro a L R
      exact (not_lt_of_ge R.1.1.2) L.1.1.1

/-- Rates are the physical predecessor forecasts, not arbitrary numbers
attached to words. This turns the marked arm mass into the sum over the actual
predecessor-rate distribution, including zero predecessor fibres. -/
theorem physical_forecast_band {P : Type*} [Fintype P] (p : A→ℝ)
    (p0 : ∀ a,0≤p a) (pre : A→P) (om : A→Bool)
    (band : ℝ→Prop) (b : Bool) :
    oneReturnEvent p (fun a=>band (forecast p pre om (pre a)) ∧ om a=b) =
      (by classical
          exact ∑ h,if band (forecast p pre om h) then
            prefixMass p pre h *
              (if b then forecast p pre om h else 1-forecast p pre om h) else 0) := by
  classical
  have M (h : P) : bitMass p pre om h b =
      prefixMass p pre h * (if b then forecast p pre om h else 1-forecast p pre om h) := by
    cases b
    · simp only [Bool.false_eq_true,if_false]
      have E := prefixMass_split p pre om h
      have F := prefix_mass_times_forecast p pre om h p0
      nlinarith only [E,F]
    · simpa using (prefix_mass_times_forecast p pre om h p0).symm
  simp_rw [←M]
  unfold oneReturnEvent bitMass
  have E (h : P) : (if band (forecast p pre om h) then
      ∑ a,if pre a=h ∧ om a=b then p a else 0 else 0)=
      ∑ a,if band (forecast p pre om h) then (if pre a=h ∧ om a=b then p a else 0) else 0 := by
    by_cases Q : band (forecast p pre om h) <;> simp [Q]
  simp_rw [E]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases H : band (forecast p pre om (pre a)) ∧ om a=b
  · rw [if_pos H]
    rw [sum_eq_single (pre a)]
    · simp [H.1,H.2]
    · intro j _ h
      simp [h.symm]
    · simp
  · rw [if_neg H]
    symm
    apply sum_eq_zero
    intro j _
    by_cases J : pre a=j
    · subst j
      by_cases K : band (forecast p pre om (pre a))
      · have L : om a≠b := fun B=>H ⟨K,B⟩
        simp [K,L]
      · simp [K]
    · simp [J]

end FranklV22YZExteriorActualMarkedSingleReturn
#print axioms FranklV22YZExteriorActualMarkedSingleReturn.original_single_marked_masses
#print axioms FranklV22YZExteriorActualMarkedSingleReturn.physical_forecast_band
