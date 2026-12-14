import Suite.PrattV14LabelCost

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000
/-- Full downward label words starting at p. The root is implicit; the
    empty word represents its occurrence. Distinct occurrences are not
    identified merely because their endpoints label the same prime. -/
def prattDownWords (p : ℕ) : Finset (List ℕ) :=
  if p≤2 then {[]} else insert [] ((children p).attach.biUnion (fun q=>
    (prattDownWords q.val).image (List.cons q.val)))
termination_by p
decreasing_by exact child_lt q.property

theorem prattDownWords_step (p : ℕ) (hp : 2<p) :
    prattDownWords p = insert [] ((children p).attach.biUnion fun q=>
      (prattDownWords q.val).image (List.cons q.val)) := by
  rw [prattDownWords,if_neg (not_le.mpr hp)]

private theorem pratt_cons_images_disj (p : ℕ) (a b : {n // n∈children p}) (h : a≠b) :
    Disjoint ((prattDownWords a.val).image (List.cons a.val))
      ((prattDownWords b.val).image (List.cons b.val)) := by
  apply Finset.disjoint_left.mpr
  intro w hw hw'
  obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hw
  obtain ⟨v,_,H⟩:=Finset.mem_image.mp hw'
  exact h (Subtype.ext (List.cons.inj H).1.symm)

private theorem pratt_root_not_in_down_children (p : ℕ) :
    ([]:List ℕ)∉(children p).attach.biUnion
      (fun q=>(prattDownWords q.val).image (List.cons q.val)) := by
  intro H
  obtain ⟨q,_,H⟩:=Finset.mem_biUnion.mp H
  obtain ⟨w,_,E⟩:=Finset.mem_image.mp H
  cases E

/-- The actual collection of all descending words counts vertices, not
    the set of distinct terminal primes. -/
theorem pratt_down_words_card (p : ℕ) : (prattDownWords p).card=vertices p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases H : p≤2
    · rw [prattDownWords,vertices,if_pos H,if_pos H,Finset.card_singleton]
    · rw [prattDownWords_step p (lt_of_not_ge H),vertices_step (lt_of_not_ge H),
        Finset.card_insert_of_not_mem (pratt_root_not_in_down_children p)]
      rw [Finset.card_biUnion (fun a _ b _ h=>pratt_cons_images_disj p a b h)]
      rw [Nat.add_comm]
      congr 1
      rw [show (∑ q∈children p,vertices q) = ∑ q∈(children p).attach,vertices q.val from
        (Finset.sum_attach _ _).symm]
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.card_image_of_injective _ List.cons_injective,
        ih q.val (child_lt q.property)]

/-- The actual word endpoints recover the weighted vertex statistic for
    every function, before any limiting label distribution is assumed. -/
theorem pratt_down_words_label_sum (g : ℕ→ℝ) (p : ℕ) :
    ∑ w∈prattDownWords p, g (w.getLastD p)=labelCost g p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases H : p≤2
    · rw [prattDownWords,labelCost,if_pos H,if_pos H]
      simp
    · rw [prattDownWords_step p (lt_of_not_ge H),labelCost_step g (lt_of_not_ge H),
        Finset.sum_insert (pratt_root_not_in_down_children p),Finset.sum_biUnion]
      · simp only [List.getLastD_nil,add_right_inj]
        rw [show (∑ q∈children p,labelCost g q) = ∑ q∈(children p).attach,labelCost g q.val from
          (Finset.sum_attach _ _).symm]
        apply Finset.sum_congr rfl
        intro q hq
        rw [←ih q.val (child_lt q.property),
          Finset.sum_image (fun u _ v _ e=>(List.cons.inj e).2)]
        apply Finset.sum_congr rfl
        intro w hw
        cases w <;> rfl
      · intro a _ b _ h
        exact pratt_cons_images_disj p a b h

theorem pratt_down_word_sum_log_bound (g : ℕ→ℝ) (p : ℕ) (hp : p.Prime)
    (hg : ∀ q,q.Prime→|g q|≤1) :
    |∑ w∈prattDownWords p,g (w.getLastD p)|≤(2/Real.log 2)*Real.log p := by
  rw [pratt_down_words_label_sum]
  exact labelCost_abs_log_bound g p hp hg

#print axioms pratt_down_words_card
#print axioms pratt_down_words_label_sum
end
end Pratt
