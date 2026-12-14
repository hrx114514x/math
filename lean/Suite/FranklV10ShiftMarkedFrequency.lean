import Suite.FranklV10ShiftMarkedRows
import Suite.FranklV10MaskedProduct

namespace FranklV10ShiftMarkedFrequency
open Finset FranklV10ShiftMarkers FranklV10ShiftMarkerProduct FranklV10ShiftMarkedRows FranklV10MaskedProduct
noncomputable section
variable {I R U M : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

theorem marker_left_rate (b : I→ℝ) (δ : ℝ) (i : I) :
    eventMass univ (markerLaw b δ) (fun m => (m i).1=true)=b i := by
  unfold eventMass
  have hh (m : I→Bool×Bool) :
      (if (m i).1=true then markerLaw b δ m else 0)=
        (if m i=(true,true) then markerLaw b δ m else 0)+(if m i=(true,false) then markerLaw b δ m else 0) := by
    rcases h : m i with ⟨z,w⟩
    cases z <;> cases w <;> simp [h]
  simp_rw [hh,sum_add_distrib,←sum_filter,independent_marker_site_mass,markerWeight]
  ring

theorem marker_right_rate (b : I→ℝ) (δ : ℝ) (i : I) :
    eventMass univ (markerLaw b δ) (fun m => (m i).2=true)=b i := by
  unfold eventMass
  have hh (m : I→Bool×Bool) :
      (if (m i).2=true then markerLaw b δ m else 0)=
        (if m i=(true,true) then markerLaw b δ m else 0)+(if m i=(false,true) then markerLaw b δ m else 0) := by
    rcases h : m i with ⟨z,w⟩
    cases z <;> cases w <;> simp [h]
  simp_rw [hh,sum_add_distrib,←sum_filter,independent_marker_site_mass,markerWeight]
  ring

theorem independent_or_mass (S : Finset U) (T : Finset M) (p : U→ℝ) (q : M→ℝ)
    (P : U→Bool) (Q : M→Bool) (hp : ∑ u∈S,p u=1) (hq : ∑ m∈T,q m=1) :
    eventMass (T×ˢS) (fun w => q w.1*p w.2) (fun w => (P w.2 || Q w.1)=true) =
      eventMass S p (fun u => P u=true)+(1-eventMass S p (fun u => P u=true))*
        eventMass T q (fun m => Q m=true) := by
  unfold eventMass
  rw [Finset.sum_product]
  let b := ∑ u∈S,if P u=true then p u else 0
  have he (m : M) :
      (∑ u∈S,if (P u || Q m)=true then q m*p u else 0)=
        b*q m+(1-b)*(if Q m=true then q m else 0) := by
    cases h : Q m
    · simp only [h,Bool.or_false,Bool.false_eq_true,if_false,mul_zero,add_zero]
      unfold b
      rw [mul_comm,mul_sum]
      apply sum_congr rfl
      intro u _
      cases hu : P u <;> simp [hu]
    · simp only [h,Bool.or_true,if_true,←mul_sum,hp,mul_one]
      ring
  simp_rw [he,sum_add_distrib,←mul_sum,hq,mul_one]
  rfl

/-- Actual two duplicate marked columns are both exactly at c, not
merely bounded by c, under independent finite input and marker laws. -/
theorem marked_rows_frequency_exact (S : Finset (R→I→Bool)) (p : (R→I→Bool)→ℝ)
    (c δ : ℝ) (ρ : I→ℝ) (hp : ∑ w∈S,p w=1)
    (hc : c<1) (hρ : ∀ i,0≤ρ i ∧ ρ i≤c)
    (hfreq : ∀ r i,eventMass S p (fun w => w r i=true)=ρ i)
    (r : R) (i : I) :
    let law := markerLaw (fun i => bump c (ρ i)) δ
    let S' := (univ : Finset (I→Bool×Bool))×ˢS
    let p' := fun w => law w.1*p w.2
    eventMass S' p' (fun w => (markRows w.1 w.2 r i).1=true)=c ∧
      eventMass S' p' (fun w => (markRows w.1 w.2 r i).2=true)=c := by
  dsimp only
  have hq := marker_law_normalized (fun i => bump c (ρ i)) δ
  constructor
  · change eventMass _ _ (fun w : (I→Bool×Bool)×(R→I→Bool) => (w.2 r i || (w.1 i).1)=true)=_
    rw [independent_or_mass S _ p _ (fun w => w r i) (fun w => (w i).1) hp hq,hfreq,
      marker_left_rate]
    exact (bump_valid hc (hρ i).1 (hρ i).2).2.2
  · change eventMass _ _ (fun w : (I→Bool×Bool)×(R→I→Bool) => (w.2 r i || (w.1 i).2)=true)=_
    rw [independent_or_mass S _ p _ (fun w => w r i) (fun w => (w i).2) hp hq,hfreq,
      marker_right_rate]
    exact (bump_valid hc (hρ i).1 (hρ i).2).2.2

end
end FranklV10ShiftMarkedFrequency
#print axioms FranklV10ShiftMarkedFrequency.marked_rows_frequency_exact
