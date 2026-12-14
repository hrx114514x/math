import Suite.FranklV22YZExteriorActualHistoryMomentsTools

namespace FranklV22YZExteriorActualHistoryMoments
open Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection
open scoped BigOperators
open Classical
variable {S P R : Type*} [Fintype S] [Fintype P] [Fintype R]

noncomputable def coarseMass (p : S→ℝ) (receipt : S→R) (hist : S→P) (d : S) (h : Fin 3→P) :=
  ∑ r,commonMass p receipt r * returnRectangle (commonLaw p receipt d r) (fun j z=>hist z=h j)
noncomputable def coarseAbsent (p : S→ℝ) (receipt : S→R) (present : R→Bool)
    (hist : S→P) (d : S) (h : Fin 3→P) :=
  ∑ r,if present r then 0 else
    commonMass p receipt r * returnRectangle (commonLaw p receipt d r) (fun j z=>hist z=h j)
noncomputable def coarseMarked (p : S→ℝ) (receipt : S→R) (present : R→Bool)
    (hist : S→P) (d : S) (E : Fin 3→S→Prop) (h : Fin 3→P) :=
  ∑ r,if present r then
    commonMass p receipt r * returnRectangle (commonLaw p receipt d r) (fun j z=>hist z=h j ∧ E j z)
    else 0

set_option maxHeartbeats 1600000 in
theorem actual_three_return_cell_moments (p : S→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (receipt : S→R) (present : R→Bool) (hist : S→P) (d : S) (mark : P→Prop)
    (E L : Fin 3→S→Prop) (Cov : ∀ j z,E j z→mark (hist z))
    (Abs : ∀ r z j,present r=false → receipt z=r → mark (hist z) → L j z) :
    let M := coarseMass p receipt hist d
    let u := fun h=>coarseAbsent p receipt present hist d h / M h
    let v := fun h=>coarseMarked p receipt present hist d E h / M h
    (∀ h,0≤u h ∧ 0≤v h ∧ u h+v h≤1) ∧
    (∀ h,¬ (∀ j,mark (h j))→v h=0) ∧
    (∑ h,if ∀ j,mark (h j) then M h*u h else 0)
      ≤ (∑ r,commonMass p receipt r*returnRectangle (commonLaw p receipt d r) L) ∧
    (∑ h,if ∀ j,mark (h j) then M h*v h else 0)
      = ∑ r,(if present r then commonMass p receipt r else 0)*
        returnRectangle (commonLaw p receipt d r) E := by
  classical
  dsimp only
  let q := fun r=>commonLaw p receipt d r
  let w := commonMass p receipt
  have F := common_law_exact_factor p receipt d p0 p1
  have qc (r : R) := F.2.2.1 r
  have wc (r : R) := F.1 r
  have BN (h : Fin 3→P) :
      let M := coarseMass p receipt hist d h
      let A := coarseAbsent p receipt present hist d h
      let B := coarseMarked p receipt present hist d E h
      0≤A/M ∧ 0≤B/M ∧ A/M+B/M≤1 ∧ M*(A/M)=A ∧ M*(B/M)=B := by
    dsimp only
    apply cell_uv_bounds
    · exact sum_nonneg (fun r _=>mul_nonneg (wc r) (rectangle_nonnegative _ (qc r) _))
    · apply sum_nonneg
      intro r _
      split
      · exact le_rfl
      · exact mul_nonneg (wc r) (rectangle_nonnegative _ (qc r) _)
    · apply sum_nonneg
      intro r _
      split
      · exact mul_nonneg (wc r) (rectangle_nonnegative _ (qc r) _)
      · exact le_rfl
    · unfold coarseMass coarseAbsent coarseMarked
      rw [←sum_add_distrib]
      apply sum_le_sum
      intro r _
      cases T : present r
      · simp [T]
      · simp only [T,if_true,zero_add]
        exact mul_le_mul_of_nonneg_left (rectangle_event_mono _ (qc r) _ _ (fun _ _ V=>V.1)) (wc r)
  have A (h : Fin 3→P) := (BN h).2.2.2.1
  have B (h : Fin 3→P) := (BN h).2.2.2.2
  have C (h : Fin 3→P) (hm : ¬∀ j,mark (h j)) :
      coarseMarked p receipt present hist d E h=0 := by
    unfold coarseMarked
    apply sum_eq_zero
    intro r _
    suffices T : returnRectangle (q r) (fun j z=>hist z=h j ∧ E j z)=0 by
      change (if present r then w r * returnRectangle (q r) (fun j z=>hist z=h j ∧ E j z) else 0)=0
      simp [T]
    unfold returnRectangle
    apply sum_eq_zero
    intro z _
    apply if_neg
    intro J
    exact hm (fun j=>(J j).1 ▸ Cov j (z j) (J j).2)
  refine ⟨fun h=>⟨(BN h).1,(BN h).2.1,(BN h).2.2.1⟩,fun h hm=>by rw [C h hm,zero_div],?_,?_⟩
  · simp_rw [A]
    unfold coarseAbsent
    have I (h : Fin 3→P) :
        (if ∀ j,mark (h j) then
          ∑ r,if present r then 0 else w r*returnRectangle (q r) (fun j z=>hist z=h j) else 0) =
        ∑ r,if present r then 0 else
          w r*(if ∀ j,mark (h j) then returnRectangle (q r) (fun j z=>hist z=h j) else 0) := by
      by_cases V : ∀ j,mark (h j) <;> simp [V]
    change (∑ h : Fin 3→P,if ∀ j,mark (h j) then ∑ r,if present r then 0 else
      w r*returnRectangle (q r) (fun j z=>hist z=h j) else 0) ≤ _
    simp_rw [I]
    rw [sum_comm]
    apply sum_le_sum
    intro r _
    cases T : present r
    · simp only [T,Bool.false_eq_true,if_false,←mul_sum]
      rw [rectangle_selected_history_partition]
      rcases eq_or_lt_of_le (wc r) with Z|Z
      · simp [w,←Z]
      · apply mul_le_mul_of_nonneg_left _ Z.le
        unfold returnRectangle
        apply sum_le_sum
        intro z _
        by_cases V : ∀ j,mark (hist (z j))
        · rw [if_pos V]
          by_cases W : ∀ j,receipt (z j)=r
          · rw [if_pos (fun j=>Abs r (z j) j T (W j) (V j))]
          · obtain ⟨j,J⟩ := not_forall.mp W
            have Z0 : q r (z j)=0 := by unfold q commonLaw; simp [Z.ne',commonJoint,J]
            rw [prod_eq_zero (mem_univ j) Z0]
            split <;> simp
        · rw [if_neg V]
          split
          · exact prod_nonneg (fun j _=>qc r (z j))
          · exact le_rfl
    · simp only [T,if_true,sum_const_zero]
      exact mul_nonneg (wc r) (rectangle_nonnegative _ (qc r) _)
  · simp_rw [B]
    unfold coarseMarked
    have I (h : Fin 3→P) :
        (if ∀ j,mark (h j) then ∑ r,if present r then
          w r*returnRectangle (q r) (fun j z=>hist z=h j ∧ E j z) else 0 else 0) =
        ∑ r,(if present r then w r else 0)*
          (if ∀ j,mark (h j) then returnRectangle (q r) (fun j z=>hist z=h j ∧ E j z) else 0) := by
      by_cases V : ∀ j,mark (h j)
      · simp only [if_pos V]
        apply sum_congr rfl
        intro r _
        cases T : present r <;> simp [T]
      · simp [V]
    change (∑ h : Fin 3→P,if ∀ j,mark (h j) then ∑ r,if present r then
      w r*returnRectangle (q r) (fun j z=>hist z=h j ∧ E j z) else 0 else 0) = _
    simp_rw [I]
    rw [sum_comm]
    simp_rw [←mul_sum]
    apply sum_congr rfl
    intro r _
    apply congrArg (fun a=>(if present r then w r else 0)*a)
    have D := rectangle_history_partition (q r) hist E (fun h=>∀ j,mark (h j))
        (fun z J j=>Cov j (z j) (J j))
    rw [←D]
    apply sum_congr rfl
    intro h _
    by_cases T : ∀ j,mark (h j) <;> simp [T]

end FranklV22YZExteriorActualHistoryMoments
#print axioms FranklV22YZExteriorActualHistoryMoments.actual_three_return_cell_moments

