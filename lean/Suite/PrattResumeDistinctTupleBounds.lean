import Suite.PrattResumeDistinctTupleEncoding

namespace Pratt
open scoped BigOperators
noncomputable section

variable {X G : Type*} [DecidableEq X] [DecidableEq G]

theorem pratt_distinct_word_moment_upper (g : X→G) (w : X→ℝ)
    (S : Finset X) (k : ℕ) (hw : ∀ x∈S,0≤w x) :
    ∑ l∈prattDistinctWords g k S,(l.map w).prod≤(∑ x∈S,w x)^k := by
  rw [pratt_distinct_word_moment_exact]
  induction k generalizing S with
  | zero => simp [distinctGroupMoment]
  | succ k ih =>
    rw [distinctGroupMoment,pow_succ',Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x hx
    let A := S.filter (fun y=>g y≠g x)
    have hA : ∀ y∈A,0≤w y := fun y hy=>hw y (Finset.mem_filter.mp hy).1
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun y=>g y≠g x) S)
      (fun y hy _=> hw y hy)
    exact mul_le_mul_of_nonneg_left ((ih A hA).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg hA) hsub k)) (hw x hx)

private theorem pratt_list_prod_nonneg (l : List ℝ) (h : ∀ x∈l,0≤x) : 0≤l.prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    exact mul_nonneg (h x (by simp)) (ih (fun x hx=>h x (List.mem_cons_of_mem _ hx)))

private theorem list_prod_dominates (w V : X→ℝ) (l : List X)
    (h : ∀ x∈l,0≤w x ∧ w x≤V x) : (l.map w).prod≤(l.map V).prod := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := h x (by simp)
    have hL (y : X) (hy : y∈l) := h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons,List.prod_cons]
    exact mul_le_mul hx.2 (ih hL) (pratt_list_prod_nonneg _ (by
      intro y hy
      obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hy
      exact (hL z hz).1)) (hx.1.trans hx.2)

/-- Root's lower moment can use exact geometric path ratios, then the
    affine incidence sieve may charge the larger harmonic product for
    that same description. This avoids replacing exact weight by a
    harmonic proxy inside the excluded first-group condition. -/
theorem pratt_realized_distinct_tuple_incidence_lower (g : X→G)
    (S : Finset X) (D : Finset (List X)) (w V : X→ℝ)
    (OK : List X→Prop) [DecidablePred OK] (k : ℕ) (δ c : ℝ)
    (hδ : 0≤δ) (hc : 0≤c)
    (hw : ∀ x∈S,0≤w x ∧ w x≤V x)
    (hGroup : ∀ a,∑ y∈S.filter (fun y=>g y=a),w y ≤ c)
    (hMass : δ+(k:ℝ)*c≤∑ x∈S,w x)
    (hSub : prattDistinctWords g k S ⊆ D)
    (hRealized : ∀ l∈prattDistinctWords g k S,OK l)
    (hVD : ∀ l∈D,∀ x∈l,0≤V x) :
    δ^k≤∑ l∈D,if OK l then (l.map V).prod else 0 := by
  have H := distinctGroupMoment_lower w g S k δ c hδ hc (fun x hx=>(hw x hx).1) hGroup hMass
  rw [←pratt_distinct_word_moment_exact] at H
  refine H.trans ?_
  calc
    _ ≤ ∑ l∈prattDistinctWords g k S,if OK l then (l.map V).prod else 0 := by
      apply Finset.sum_le_sum
      intro l hl
      rw [if_pos (hRealized l hl)]
      exact list_prod_dominates w V l (fun x hx=>hw x (((pratt_mem_distinct_words g S k l).mp hl).2.1 x hx))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun l hl _=>by
      split
      · apply pratt_list_prod_nonneg
        intro z hz
        obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
        exact hVD l hl x hx
      · exact le_rfl)

#print axioms pratt_distinct_word_moment_upper
#print axioms pratt_realized_distinct_tuple_incidence_lower
end
end Pratt
