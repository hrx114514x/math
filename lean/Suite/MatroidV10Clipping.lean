import Suite.MatroidProjectionCapacity

namespace MatroidBounds
variable {E D : Type} [DecidableEq E]

/-- Scale just the overloaded slot down to capacity one, losing exactly its
    positive overload. The pointwise decrease preserves every old constraint. -/
theorem clip_single_slot (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (F : Finset E) :
    ∃ y : E → ℝ, (∀ e, 0 ≤ y e) ∧ (∀ e, y e ≤ x e) ∧ rankLoad y F ≤ 1 ∧
      rankLoad x F - rankLoad y F = max 0 (rankLoad x F - 1) ∧
      (∀ e, e ∉ F → y e = x e) := by
  classical
  by_cases h : rankLoad x F ≤ 1
  · exact ⟨x,hx,fun _ => le_rfl,h,by rw [sub_self,max_eq_left (by linarith)],fun _ _ => rfl⟩
  let a := rankLoad x F
  have ha : 1 < a := lt_of_not_ge h
  have hapos : 0 < a := by linarith
  have hI : 1 / a ≤ 1 := (div_le_iff₀ hapos).2 (by linarith)
  let y (e : E) := if e ∈ F then x e * (1 / a) else x e
  have hsum : rankLoad y F = 1 := by
    change (∑ e ∈ F, if e ∈ F then x e * (1/a) else x e) = _
    calc
      _ = ∑ e ∈ F, x e * (1/a) := Finset.sum_congr rfl (fun e he => if_pos he)
      _ = a * (1/a) := (Finset.sum_mul ..).symm
      _ = 1 := by rw [one_div, mul_inv_cancel₀ (ne_of_gt hapos)]
  refine ⟨y,?_,?_,hsum.le,?_,?_⟩
  · intro e
    by_cases he : e ∈ F
    · simpa [y,he] using mul_nonneg (hx e) (one_div_nonneg.mpr hapos.le)
    · simpa [y,he] using hx e
  · intro e
    by_cases he : e ∈ F
    · simpa [y,he] using mul_le_mul_of_nonneg_left hI (hx e)
    · simp [y,he]
  · rw [hsum,max_eq_right (by change 0 ≤ a-1; linarith)]
  · intro e he
    simp [y,he]

/-- Simultaneously enforce every (possibly overlapping) slot constraint,
    discarding no more total mass than the sum of the original positive
    overloads. No consistency between reductions in distinct colors is
    assumed: they are reductions of one common coordinate vector. -/
theorem clip_all_slots (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (U : Finset E) (T : Finset D) (slot : D → Finset E)
    (hsub : ∀ d ∈ T, slot d ⊆ U) :
    ∃ y : E → ℝ, (∀ e, 0 ≤ y e) ∧ (∀ e, y e ≤ x e) ∧
      (∀ d ∈ T, rankLoad y (slot d) ≤ 1) ∧
      rankLoad x U - rankLoad y U ≤ ∑ d ∈ T, max 0 (rankLoad x (slot d)-1) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨x,hx,fun _ => le_rfl,by simp,by simp⟩
  | @insert d T hd ih =>
    obtain ⟨y,hy,hyx,hyStable,hyLoss⟩ := ih (fun j hj => hsub j (Finset.mem_insert_of_mem hj))
    obtain ⟨z,hz,hzy,hzCap,hzLoss,houtside⟩ := clip_single_slot y hy (slot d)
    have hDU := hsub d (Finset.mem_insert_self _ _)
    have hunchanged : rankLoad z (U \ slot d) = rankLoad y (U \ slot d) :=
      Finset.sum_congr rfl (fun e he => houtside e (Finset.mem_sdiff.mp he).2)
    have hsum (w : E → ℝ) :
        rankLoad w (U \ slot d) + rankLoad w (slot d) = rankLoad w U := Finset.sum_sdiff hDU
    have hzLoss' : rankLoad y U - rankLoad z U = max 0 (rankLoad y (slot d) - 1) := by
      linarith only [hsum y,hsum z,hzLoss,hunchanged]
    have hnew : max 0 (rankLoad y (slot d) - 1) ≤ max 0 (rankLoad x (slot d) - 1) :=
      max_le_max (le_refl 0) (sub_le_sub_right (Finset.sum_le_sum (fun e _ => hyx e)) 1)
    refine ⟨z,hz,fun e => (hzy e).trans (hyx e),?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hzCap
      · exact (Finset.sum_le_sum (fun e _ => hzy e)).trans (hyStable j h)
    · rw [Finset.sum_insert hd]
      linarith only [hyLoss,hzLoss',hnew]

#print axioms clip_single_slot
#print axioms clip_all_slots
end MatroidBounds
