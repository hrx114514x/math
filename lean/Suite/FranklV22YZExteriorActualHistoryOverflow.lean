import Suite.FranklV22YZExteriorActualCoarseOverflow

namespace FranklV22YZExteriorActualHistoryOverflow
open Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection FranklV22YZExteriorActualCoarseOverflow
open scoped BigOperators
variable {S R P : Type*} [Fintype S] [Fintype R] [Fintype P]

noncomputable def jointHistory (p : S→ℝ) (receipt : S→R) (hist : S→P) (d : S)
    (r : R) (h : Fin 3→P) :=
  commonMass p receipt r * historyWeight (commonLaw p receipt d r) hist h

theorem historyWeight_actual_rectangle (q : S→ℝ) (hist : S→P) (h : Fin 3→P) :
    historyWeight q hist h = returnRectangle q (fun j z=>hist z=h j) := by
  classical
  unfold historyWeight
  rw [return_rectangle_factor]
  apply prod_congr rfl
  intro j _
  unfold commonMass commonJoint oneReturnEvent
  rfl

/-- Conditional each returned arm pair on its own history while holding the
shared receipt fixed. Even zero-mass fibres satisfy the joint-mass identity. -/
theorem history_product_actual_joint (q : S→ℝ) (q0 : ∀ z,0≤q z) (q1 : ∑ z,q z=1)
    (hist : S→P) (d : S) (E : Fin 3→S→Prop) (h : Fin 3→P) :
    historyWeight q hist h * (∏ j,historyFactor q hist d E h j) =
      returnRectangle q (fun j z=>hist z=h j ∧ E j z) := by
  classical
  unfold historyWeight historyFactor
  rw [←Finset.prod_mul_distrib,return_rectangle_factor]
  apply prod_congr rfl
  intro j _
  have F := (common_law_exact_factor q hist d q0 q1).2.2.2.2.1
  unfold oneReturnEvent
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases H : E j z
  · simp [H,F,commonJoint]
  · simp [H]

/-- In an individual observed history cell, a zero cell mass contributes zero;
in positive cells the formula is Bayes conditioning by its actual mass. -/
theorem weighted_cell_overflow (w a : R→ℝ) (present : R→Bool) (cap : ℝ)
    (W : ∀ r,0≤w r) :
    let M := ∑ r,w r
    let u := (∑ r,if present r then 0 else w r)/M
    let v := (∑ r,if present r then w r*a r else 0)/M
    M*max 0 (v-cap*(1-u)) ≤
      ∑ r,if present r then w r*max 0 (a r-cap) else 0 := by
  dsimp only
  let M := ∑ r,w r
  let absent := ∑ r,if present r then 0 else w r
  let marked := ∑ r,if present r then w r*a r else 0
  let wg := fun r=>if present r then w r else 0
  have M0 : 0≤M := sum_nonneg (fun r _=>W r)
  have w0 (r : R) : 0≤wg r := by unfold wg; split <;> simp [W r]
  have H : M-absent=∑ r,wg r := by
    unfold M absent
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro r _
    cases E : present r <;> simp [E,wg]
  have A : (∑ r,wg r*(a r-cap))=marked-cap*(M-absent) := by
    rw [H]
    have J : (∑ r,wg r*a r)=marked := by
      apply sum_congr rfl
      intro r _
      cases E : present r <;> simp [E,wg]
    simp_rw [mul_sub,sum_sub_distrib,J,←sum_mul]
    ring
  have B : (∑ r,wg r*max 0 (a r-cap)) =
      ∑ r,if present r then w r*max 0 (a r-cap) else 0 := by
    apply sum_congr rfl
    intro r _
    cases E : present r <;> simp [E,wg]
  change M*max 0 (marked/M-cap*(1-absent/M)) ≤ _
  rcases eq_or_lt_of_le M0 with Z|Z
  · rw [←Z,zero_mul,←B]
    exact sum_nonneg (fun r _=>mul_nonneg (w0 r) (le_max_left _ _))
  · have E : M*(marked/M-cap*(1-absent/M))=marked-cap*(M-absent) := by
      field_simp [Z.ne']
      <;> ring
    rw [mul_max_of_nonneg _ _ Z.le,mul_zero,E,←A,←B]
    exact weighted_positive_part wg _ w0

theorem actual_conditioned_marked_overflow (p : S→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (receipt : S→R) (present : R→Bool) (hist : S→P) (d : S)
    (E : Fin 3→S→Prop) (cap : ℝ) :
    let q := fun r=>commonLaw p receipt d r
    let w := jointHistory p receipt hist d
    let M := fun h=>∑ r,w r h
    let u := fun h=>(∑ r,if present r then 0 else w r h)/M h
    let v := fun h=>(∑ r,if present r then w r h*(∏ j,historyFactor (q r) hist d E h j) else 0)/M h
    (∑ h,M h*max 0 (v h-cap*(1-u h))) ≤
      ∑ r,(if present r then commonMass p receipt r else 0)*
        (∑ h,historyWeight (q r) hist h*max 0 ((∏ j,historyFactor (q r) hist d E h j)-cap)) := by
  dsimp only
  let q := fun r=>commonLaw p receipt d r
  let w := jointHistory p receipt hist d
  have F := common_law_exact_factor p receipt d p0 p1
  have W0 (r : R) (h : Fin 3→P) : 0≤w r h :=
    mul_nonneg (F.1 r) (prod_nonneg (fun j _=>
      (common_law_exact_factor (q r) hist d (F.2.2.1 r) (F.2.2.2.1 r)).1 (h j)))
  have W := sum_le_sum (s:=univ) (fun h _=>
    weighted_cell_overflow (fun r=>w r h) (fun r=>∏ j,historyFactor (q r) hist d E h j)
      present cap (fun r=>W0 r h))
  dsimp only at W
  apply W.trans
  rw [sum_comm]
  apply sum_le_sum
  intro r _
  rw [mul_sum]
  apply sum_le_sum
  intro h _
  change (if present r then (commonMass p receipt r * historyWeight (q r) hist h) *
    max 0 ((∏ j,historyFactor (q r) hist d E h j)-cap) else 0) ≤
    (if present r then commonMass p receipt r else 0) *
      (historyWeight (q r) hist h*max 0 ((∏ j,historyFactor (q r) hist d E h j)-cap))
  cases E : present r <;> simp [E,mul_assoc]

end FranklV22YZExteriorActualHistoryOverflow
#print axioms FranklV22YZExteriorActualHistoryOverflow.history_product_actual_joint
#print axioms FranklV22YZExteriorActualHistoryOverflow.actual_conditioned_marked_overflow

