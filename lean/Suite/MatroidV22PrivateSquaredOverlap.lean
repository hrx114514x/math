import Suite.MatroidV22PrivateOverlapMoment

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq E] [DecidableEq V]

/-- Literal §2 square-overlap calculation, including diagonal labels
and excluding only the fixed slot from each intersection. -/
theorem private_overlap_square_by_common_slot
    (T : Finset E) (ed : E → Finset V) (x : E → ℝ) (v : V) :
    let U := T.filter (fun a => v∈ed a)
    (∑ u : V,(if u=v then 0 else rankLoad x (U.filter (fun a => u∈ed a)))^2) =
      ∑ a∈U,∑ b∈U,x a*x b*(((ed a∩ed b).card:ℝ)-1) := by
  classical
  let U := T.filter (fun a => v∈ed a)
  let q (u : V) (a : E) := if u≠v ∧ u∈ed a then x a else 0
  have hQ (u : V) : (if u=v then 0 else rankLoad x (U.filter (fun a => u∈ed a)))=∑ a∈U,q u a := by
    by_cases h : u=v <;> simp [q,h,rankLoad,Finset.sum_filter]
  have hPair (a : E) (ha : a∈U) (b : E) (hb : b∈U) :
      (∑ u : V,q u a*q u b) = x a*x b*(((ed a∩ed b).card:ℝ)-1) := by
    have hu : v∈ed a∩ed b := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2⟩
    have hTerm (u : V) : q u a*q u b=if u∈(ed a∩ed b).erase v then x a*x b else 0 := by
      by_cases h : u=v <;> by_cases ha' : u∈ed a <;> by_cases hb' : u∈ed b <;> simp [q,h,ha',hb']
    simp_rw [hTerm]
    rw [← Finset.sum_filter,show ((Finset.univ : Finset V).filter (fun u => u∈(ed a∩ed b).erase v))=
        (ed a∩ed b).erase v by ext u; simp,Finset.sum_const,nsmul_eq_mul,
      Finset.card_erase_of_mem hu,Nat.cast_sub (Finset.card_pos.mpr ⟨v,hu⟩)]
    norm_num
    ring
  change (∑ u : V,(if u=v then 0 else rankLoad x (U.filter (fun a => u∈ed a)))^2)=_
  calc
    _ = ∑ u : V,∑ a∈U,∑ b∈U,q u a*q u b := by
      apply Finset.sum_congr rfl
      intro u _
      rw [hQ,pow_two,Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    _ = ∑ a∈U,∑ b∈U,∑ u : V,q u a*q u b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      exact Finset.sum_congr rfl (fun b hb => hPair a ha b hb)

/-- Apply the label overlap budget to any heavy subfamily. Dropping
outside labels cannot increase its coincidence square. -/
theorem private_overlap_square_from_label_budget
    (A T : Finset E) (hT : T⊆A) (ed : E → Finset V) (x : E → ℝ) (v : V)
    (hx : ∀ a∈A,0≤x a) (K : ℝ) (hK : 0≤K)
    (hUnit : rankLoad x (A.filter (fun a => v∈ed a))≤1)
    (hBudget : ∀ a∈A, (∑ b∈A,x b*max (0:ℝ) (((ed a∩ed b).card:ℝ)-1))≤K) :
    let U := T.filter (fun a => v∈ed a)
    (∑ u : V,(if u=v then 0 else rankLoad x (U.filter (fun a => u∈ed a)))^2)≤K := by
  classical
  let U := T.filter (fun a => v∈ed a)
  dsimp only
  rw [private_overlap_square_by_common_slot]
  have hU : U⊆A := (Finset.filter_subset _ _).trans hT
  have hUnit' : rankLoad x U≤1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hT)
      (fun b hb _ => hx b (Finset.mem_filter.mp hb).1)).trans hUnit
  have hEach (a : E) (ha : a∈U) :
      (∑ b∈U,x a*x b*(((ed a∩ed b).card:ℝ)-1))≤x a*K := by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hx a (hU ha))
    have h := hBudget a (hU ha)
    apply le_trans _ h
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hU (fun b hb _ =>
      mul_nonneg (hx b hb) (le_max_left _ _)))
    apply Finset.sum_le_sum
    intro b hb
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hx b (hU hb))
  apply (Finset.sum_le_sum (fun a ha => hEach a ha)).trans
  rw [← Finset.sum_mul]
  simpa using mul_le_mul_of_nonneg_right hUnit' hK

#print axioms private_overlap_square_by_common_slot
#print axioms private_overlap_square_from_label_budget
end
end MatroidBounds
