import Suite.FranklV22YZExteriorActualHistoryOverflowPhysical

namespace FranklV22YZExteriorActualHistoryMoments
open Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection
open scoped BigOperators
open Classical
variable {S P : Type*} [Fintype S] [Fintype P]

theorem rectangle_nonnegative (q : S→ℝ) (q0 : ∀ z,0≤q z) (E : Fin 3→S→Prop) :
    0≤returnRectangle q E := by
  classical
  unfold returnRectangle
  exact sum_nonneg (fun z _=>by split <;> simp [prod_nonneg (fun j _=>q0 (z j))])

theorem rectangle_event_mono (q : S→ℝ) (q0 : ∀ z,0≤q z) (E F : Fin 3→S→Prop)
    (inc : ∀ j z,E j z→F j z) :
    returnRectangle q E≤returnRectangle q F := by
  classical
  unfold returnRectangle
  apply sum_le_sum
  intro z _
  by_cases H : ∀ j,E j (z j)
  · simp only [if_pos H,if_pos (fun j=>inc j (z j) (H j)),le_refl]
  · rw [if_neg H]
    split
    · exact prod_nonneg (fun j _=>q0 (z j))
    · exact le_rfl

theorem rectangle_history_partition (q : S→ℝ) (hist : S→P) (E : Fin 3→S→Prop)
    (M : (Fin 3→P)→Prop) (cover : ∀ z : Fin 3→S,(∀ j,E j (z j))→M (fun j=>hist (z j))) :
    (∑ h : Fin 3→P,if M h then returnRectangle q (fun j z=>hist z=h j ∧ E j z) else 0) =
      returnRectangle q E := by
  classical
  trans (∑ h : Fin 3→P,∑ z : Fin 3→S,
    if M h ∧ (∀ j,hist (z j)=h j ∧ E j (z j)) then ∏ j,q (z j) else 0)
  · apply sum_congr rfl
    intro h _
    by_cases J : M h
    · rw [if_pos J]
      unfold returnRectangle
      apply sum_congr rfl
      intro z _
      by_cases E0 : ∀ j,hist (z j)=h j ∧ E j (z j) <;> simp [J,E0]
    · simp [J]
  unfold returnRectangle
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single (fun j=>hist (z j))]
  · by_cases E0 : ∀ j,E j (z j)
    · simp [E0,cover z E0]
    · simp [E0]
  · intro b _ B
    have Z : ¬ (∀ j,hist (z j)=b j ∧ E j (z j)) := fun W=>
      B (funext (fun j=>(W j).1.symm))
    simp [Z]
  · simp

theorem rectangle_selected_history_partition (q : S→ℝ) (hist : S→P)
    (marked : P→Prop) :
    (∑ h : Fin 3→P,if ∀ j,marked (h j) then
      returnRectangle q (fun j z=>hist z=h j) else 0) =
      returnRectangle (k:=3) q (fun _ z=>marked (hist z)) := by
  classical
  rw [←rectangle_history_partition q hist (fun _ z=>marked (hist z))
    (fun h=>∀ j,marked (h j)) (fun _ E=>E)]
  apply sum_congr rfl
  intro h _
  by_cases M : ∀ j,marked (h j)
  · simp only [if_pos M]
    congr 1
    funext j z
    exact propext ⟨fun H=>⟨H,H.symm ▸ M j⟩,And.left⟩
  · simp [M]

/-- Bayes cell with absent mass and present marked subset. Positive cells
give actual conditional probabilities; the zero-mass convention contributes nothing. -/
theorem cell_uv_bounds {M u v : ℝ} (M0 : 0≤M) (U : 0≤u) (V : 0≤v) (T : u+v≤M) :
    0≤u/M ∧ 0≤v/M ∧ u/M+v/M≤1 ∧ M*(u/M)=u ∧ M*(v/M)=v := by
  by_cases Q : M=0
  · have E : u=0 := by linarith only [V,T,Q,U]
    have F : v=0 := by linarith only [U,T,Q,V]
    simp [Q,E,F]
  · have Mpos := lt_of_le_of_ne M0 (Ne.symm Q)
    have J := (div_le_iff₀ Mpos).2 (show u+v≤1*M by simpa using T)
    rw [add_div] at J
    exact ⟨div_nonneg U M0,div_nonneg V M0,J,
      by rw [mul_comm,div_mul_cancel₀ _ Q],by rw [mul_comm,div_mul_cancel₀ _ Q]⟩

end FranklV22YZExteriorActualHistoryMoments
#print axioms FranklV22YZExteriorActualHistoryMoments.rectangle_history_partition
#print axioms FranklV22YZExteriorActualHistoryMoments.cell_uv_bounds

