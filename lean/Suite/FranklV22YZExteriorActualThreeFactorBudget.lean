import Suite.FranklV22YZExteriorActualMarkedHistoryMarginal
import Suite.FranklV22YZExteriorB3Overflow

namespace FranklV22YZExteriorActualThreeFactorBudget
open Finset Set FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorActualCoarseOverflow
open FranklV22YZExteriorReturnedPoolProjection FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorActualJointLawFusion FranklV22YZExteriorActualMarkedHistoryMarginal
open FranklV22YZExteriorPrices (actual_B3_three_factor_overflow)
open scoped BigOperators
open Classical
variable {S R J : Type*} [Fintype S] [Fintype R] [Fintype J]

/-- The physical expected three-factor excess is charged to the three true
one-return joint posterior excesses, with the exact mark discount for the other
two returns. The same physical union-presence gate is used throughout. -/
theorem actual_three_excess_to_single_excesses
    (p : S→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : S→R) (hist : S→J) (d : S) (present : R→Bool)
    (mark : J→Prop) (E : Fin 3→S→Prop) (EM : ∀ i a,E i a→mark (hist a))
    (C : ℝ) (Cdom : C∈Icc (0:ℝ) 1) :
    let q := commonLaw p receipt d
    let fine := fun a=>(receipt a,hist a)
    let m := fun r=>∑ j,if mark j then commonMass (q r) hist j else 0
    let δ := fun f : R×J=>if present f.1 ∧ mark f.2 then (m f.1)^2 else 0
    (∑ r,(if present r then commonMass p receipt r else 0)*
      (∑ h,historyWeight (q r) hist h*
        max 0 ((∏ j,historyFactor (q r) hist d E h j)-C^3))) ≤
      (C+(1-C)^2/3) * (∑ i : Fin 3, ∑ f,commonMass p fine f*δ f*
        max 0 (oneReturnEvent (commonLaw p fine d f) (E i)-C)) := by
  classical
  dsimp only
  let q := commonLaw p receipt d
  let fine := fun a=>(receipt a,hist a)
  let m := fun r=>∑ j,if mark j then commonMass (q r) hist j else 0
  let δ := fun f : R×J=>if present f.1 ∧ mark f.2 then (m f.1)^2 else 0
  let ρ := fun r=>if present r then commonMass p receipt r else 0
  let t := fun r h i=>historyFactor (q r) hist d E h i
  let w := fun r h=>historyWeight (q r) hist h
  let A := C+(1-C)^2/3
  have F := common_law_exact_factor p receipt d p0 p1
  have F2 (r : R) := common_law_exact_factor (q r) hist d (F.2.2.1 r) (F.2.2.2.1 r)
  have tdom (r : R) (h : Fin 3→J) (i : Fin 3) : t r h i∈Icc (0:ℝ) 1 :=
    ⟨event_nonneg _ ((F2 r).2.2.1 (h i)) _,event_le_one _ ((F2 r).2.2.1 (h i)) ((F2 r).2.2.2.1 (h i)) _⟩
  have w0 (r : R) (h : Fin 3→J) : 0≤w r h :=
    prod_nonneg (fun i _=>(F2 r).1 (h i))
  have ρ0 (r : R) : 0≤ρ r := by cases H : present r <;> simp [ρ,H,F.1 r]
  have O (r : R) (h : Fin 3→J) :
      w r h*max 0 ((∏ i,t r h i)-C^3) ≤
        A*(∑ i,if ∀ j,mark (h j) then w r h*max 0 (t r h i-C) else 0) := by
    by_cases M : ∀ j,mark (h j)
    · have H := actual_B3_three_factor_overflow _ _ _ _ (tdom r h 0) (tdom r h 1) (tdom r h 2) Cdom
      have X : (∏ i,t r h i)=(t r h 0)*(t r h 1)*(t r h 2) := by
        simp [Fin.prod_univ_succ]
        ring
      have Y : (∑ i : Fin 3,if ∀ j,mark (h j) then w r h*max 0 (t r h i-C) else 0)=
          w r h*(max 0 (t r h 0-C)+max 0 (t r h 1-C)+max 0 (t r h 2-C)) := by
        simp [M,Fin.sum_univ_succ]
        ring
      rw [X,Y]
      calc
        _ ≤ w r h*(A*(max 0 (t r h 0-C)+max 0 (t r h 1-C)+max 0 (t r h 2-C))) :=
          mul_le_mul_of_nonneg_left H (w0 r h)
        _ = _ := by ring
    · simp only [M,if_false,sum_const_zero,mul_zero]
      push_neg at M
      obtain ⟨i,I⟩ := M
      by_cases W : commonMass (q r) hist (h i)=0
      · have Z : w r h=0 := prod_eq_zero (mem_univ i) W
        simp [Z]
      · have Z : t r h i=0 := by
          unfold t historyFactor oneReturnEvent
          apply sum_eq_zero
          intro a _
          by_cases EA : E i a
          · have N : hist a≠h i := fun H=>I (H ▸ EM i a EA)
            simp [EA,commonLaw,commonJoint,W,N]
          · simp [EA]
        have Q : (∏ i,t r h i)=0 := prod_eq_zero (mem_univ i) Z
        have Z0 : 0≤C^3 := pow_nonneg Cdom.1 _
        simp [Q,max_eq_left (neg_nonpos.mpr Z0)]
  have U := sum_le_sum (s:=univ) (fun r _=>mul_le_mul_of_nonneg_left
      (sum_le_sum (s:=univ) (fun h _=>O r h)) (ρ0 r))
  change (∑ r,ρ r*(∑ h,w r h*max 0 ((∏ i,t r h i)-C^3))) ≤ _
  refine U.trans ?_
  simp_rw [←mul_sum]
  let S := fun r (h : Fin 3→J) (i : Fin 3)=>if ∀ j,mark (h j) then w r h*max 0 (t r h i-C) else 0
  change (∑ r,ρ r*(A*(∑ h,∑ i,S r h i))) ≤
    A*(∑ i : Fin 3,∑ f,commonMass p fine f*δ f*
        max 0 (oneReturnEvent (commonLaw p fine d f) (E i)-C))
  have Z : (∑ r,ρ r*(A*(∑ h,∑ i,S r h i))) =
      A*(∑ r,ρ r*(∑ h,∑ i,S r h i)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    ring
  rw [Z]
  have Reorder :
      (∑ r,ρ r*(∑ h,∑ i,S r h i)) = ∑ i,∑ r,ρ r*(∑ h,S r h i) := by
    calc
      _ = ∑ r,∑ i,ρ r*(∑ h,S r h i) := by
        apply sum_congr rfl
        intro r _
        rw [sum_comm (s:=(univ : Finset (Fin 3→J))) (t:=(univ : Finset (Fin 3))), mul_sum]
      _ = _ := sum_comm
  rw [Reorder]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro i _
  let g : R×J→ℝ := fun f=>
    max 0 (oneReturnEvent (commonLaw (q f.1) hist d f.2) (E i)-C)
  have A := actual_history_marked_margin p p0 p1 receipt hist d present mark g i
  dsimp only at A
  change (∑ r,ρ r*(∑ h,if ∀ j,mark (h j) then w r h*max 0 (t r h i-C) else 0)) = _
  rw [show (∑ r,ρ r*(∑ h,if ∀ j,mark (h j) then w r h*max 0 (t r h i-C) else 0)) =
    ∑ f,commonMass p fine f*δ f*g f by exact A]
  apply sum_congr rfl
  intro f _
  rcases f with ⟨r,h⟩
  by_cases M : commonMass p fine (r,h)=0
  · simp [M]
  · have Z : 0<commonMass p fine (r,h) :=
      lt_of_le_of_ne ((common_law_exact_factor p fine d p0 p1).1 _) (Ne.symm M)
    have K := actual_receipt_own_history_fusion p p0 p1 receipt hist d r h Z
    simp [g,q,fine,K]

end FranklV22YZExteriorActualThreeFactorBudget
#print axioms FranklV22YZExteriorActualThreeFactorBudget.actual_three_excess_to_single_excesses
