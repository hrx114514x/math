import Suite.FranklV22YZExteriorActualMarkCubicGrouping

namespace FranklV22YZExteriorActualMarkedReceiptTower
open Finset FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorActualOneActive
open scoped BigOperators
variable {S R : Type*} [Fintype S] [Fintype R]
open Classical

theorem event_nonneg (p : S→ℝ) (p0 : ∀ a,0≤p a) (P : S→Prop) :
    0≤oneReturnEvent p P := by
  classical
  unfold oneReturnEvent
  exact sum_nonneg fun a _=>by by_cases H : P a <;> simp [H,p0 a]

theorem event_mono (p : S→ℝ) (p0 : ∀ a,0≤p a) (P Q : S→Prop)
    (inc : ∀ a,P a→Q a) : oneReturnEvent p P≤oneReturnEvent p Q := by
  classical
  unfold oneReturnEvent
  apply sum_le_sum
  intro a _
  by_cases H : P a
  · simp [H,inc a H]
  · by_cases J : Q a <;> simp [H,J,p0 a]

theorem event_le_one (p : S→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (P : S→Prop) :
    oneReturnEvent p P≤1 := by
  have M := event_mono p p0 P (fun _=>True) (fun _ _=>trivial)
  simpa [oneReturnEvent,p1] using M

theorem event_tower (p : S→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (rec : S→R) (d : S) (P : S→Prop) :
    (∑ r,commonMass p rec r*oneReturnEvent (commonLaw p rec d r) P)=oneReturnEvent p P := by
  classical
  obtain ⟨_,_,_,_,F,G⟩ := common_law_exact_factor p rec d p0 p1
  unfold oneReturnEvent
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases H : P a
  · simpa only [if_pos H,F,FranklV22YZLateS30RawAccount.flatMass] using G a
  · simp [H]

theorem event_receipt_gate (p : S→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (rec : S→R) (d : S) (T : R→Bool) (r : R) (P : S→Prop) :
    commonMass p rec r*oneReturnEvent (commonLaw p rec d r)
      (fun z=>T (rec z)=true ∧ P z)=
    (if T r then commonMass p rec r else 0)*oneReturnEvent (commonLaw p rec d r) P := by
  classical
  obtain ⟨_,_,_,_,F,_⟩ := common_law_exact_factor p rec d p0 p1
  cases R : T r
  · simp only [Bool.false_eq_true,if_false,zero_mul]
    unfold oneReturnEvent
    rw [mul_sum]
    apply sum_eq_zero
    intro z _
    by_cases H : T (rec z)=true ∧ P z
    · have Q : rec z≠r := by intro Q; simpa [Q,R] using H.1
      simp [H,F,commonJoint,Q]
    · simp [H]
  · simp only [if_true]
    unfold oneReturnEvent
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro z _
    by_cases J : rec z=r
    · simp [J,R]
    · have FJ : commonMass p rec r * commonLaw p rec d r z=0 := by
        simp [F,commonJoint,J]
      by_cases H : P z <;> by_cases K : T (rec z)=true <;> simp [H,K,FJ]

theorem gated_event_tower (p : S→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (rec : S→R) (d : S) (T : R→Bool) (P : S→Prop) :
    (∑ r, (if T r then commonMass p rec r else 0)*oneReturnEvent (commonLaw p rec d r) P)=
      oneReturnEvent p (fun z=>T (rec z)=true ∧ P z) := by
  rw [←event_tower p p0 p1 rec d (fun z=>T (rec z)=true ∧ P z)]
  apply sum_congr rfl
  intro r _
  exact (event_receipt_gate p p0 p1 rec d T r P).symm

theorem gated_receipt_mass (p : S→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (rec : S→R) (d : S) (T : R→Bool) :
    (∑ r,if T r then commonMass p rec r else 0)=
        oneReturnEvent p (fun z=>T (rec z)=true) := by
  obtain ⟨_,_,_,Q1,_,_⟩ := common_law_exact_factor p rec d p0 p1
  have E := gated_event_tower p p0 p1 rec d T (fun _=>True)
  have A (r : R) : oneReturnEvent (commonLaw p rec d r) (fun _=>True)=1 := by
    simpa [oneReturnEvent] using Q1 r
  simp_rw [A,mul_one] at E
  have B : (fun z=>T (rec z)=true ∧ True)=(fun z=>T (rec z)=true) := by
    funext z
    simp
  rw [B] at E
  exact E

theorem three_return_first_other_two (law : S→ℝ) (P Q : S→Prop) :
    returnRectangle law (fun (j : Fin 3) z=>if j=0 then P z else Q z) =
      oneReturnEvent law P*(oneReturnEvent law Q)^2 := by
  classical
  rw [return_rectangle_factor]
  simp [Fin.prod_univ_succ]

/-- Exact physical grouping structure of the three-return marked presence
increment, in an arbitrary actual common receipt carrying the union bit. -/
theorem gated_three_return_cubic (p : S→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (rec : S→R) (d : S) (T : R→Bool) (P Q : S→Prop)
    (inc : ∀ a,P a→Q a) :
    let mass := oneReturnEvent p (fun z=>T (rec z)=true)
    let first := oneReturnEvent p (fun z=>T (rec z)=true ∧ P z)
    first^3/mass^2≤
      ∑ r,(if T r then commonMass p rec r else 0)*
        returnRectangle (commonLaw p rec d r) (fun (j : Fin 3) z=>if j=0 then P z else Q z) := by
  classical
  dsimp only
  rw [←gated_event_tower p p0 p1 rec d T P,←gated_receipt_mass p p0 p1 rec d T]
  let w := fun r=>if T r then commonMass p rec r else 0
  let l := commonLaw p rec d
  let t := fun r=>oneReturnEvent (l r) P
  let s := fun r=>oneReturnEvent (l r) Q
  change (∑ r,w r*t r)^3/(∑ r,w r)^2≤_
  simp_rw [three_return_first_other_two]
  change _≤ ∑ r,w r*(t r*(s r)^2)
  obtain ⟨W0,_,L0,_,_,_⟩ := common_law_exact_factor p rec d p0 p1
  have w0 (r : R) : 0≤w r := by cases H : T r <;> simp [w,H,W0 r]
  have t0 (r : R) : 0≤t r := event_nonneg _ (L0 r) _
  have s0 (r : R) : 0≤s r := event_nonneg _ (L0 r) _
  have I (r : R) : t r≤s r := event_mono _ (L0 r) _ _ inc
  have J : (∑ r,w r*(t r)^3) ≤ ∑ r,w r*(t r*(s r)^2) := by
    apply sum_le_sum
    intro r _
    apply mul_le_mul_of_nonneg_left _ (w0 r)
    have H := pow_le_pow_left₀ (t0 r) (I r) 2
    calc
      (t r)^3 = t r*(t r)^2 := by ring
      _ ≤ t r*(s r)^2 := mul_le_mul_of_nonneg_left H (t0 r)
  by_cases M : 0<∑ r,w r
  · exact (cubic_grouped_selected_receipts w t w0 t0 M).trans J
  · have E : (∑ r,w r)=0 := le_antisymm (le_of_not_gt M) (sum_nonneg fun r _=>w0 r)
    rw [E]
    simp only [zero_pow (by decide : (2:ℕ)≠0),div_zero]
    exact sum_nonneg fun r _=>mul_nonneg (w0 r) (mul_nonneg (t0 r) (sq_nonneg (s r)))

/-- The three-mark union-omission part is bounded by the first marked
union omission, even after summing the actual common receipt. -/
theorem marked_three_return_leak (p : S→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (rec : S→R) (d : S) (P Q : S→Prop) :
    (∑ r,commonMass p rec r*
        returnRectangle (commonLaw p rec d r) (fun (j : Fin 3) z=>if j=0 then P z else Q z)) ≤
      oneReturnEvent p P := by
  classical
  rw [←event_tower p p0 p1 rec d P]
  obtain ⟨M0,_,Q0,Q1,_,_⟩ := common_law_exact_factor p rec d p0 p1
  apply sum_le_sum
  intro r _
  rw [three_return_first_other_two]
  apply mul_le_mul_of_nonneg_left _ (M0 r)
  have a0 := event_nonneg _ (Q0 r) P
  have b0 := event_nonneg _ (Q0 r) Q
  have b1 := event_le_one _ (Q0 r) (Q1 r) Q
  have B := pow_le_pow_left₀ b0 b1 2
  simpa using mul_le_mul_of_nonneg_left B a0

end FranklV22YZExteriorActualMarkedReceiptTower
#print axioms FranklV22YZExteriorActualMarkedReceiptTower.gated_three_return_cubic
#print axioms FranklV22YZExteriorActualMarkedReceiptTower.marked_three_return_leak
