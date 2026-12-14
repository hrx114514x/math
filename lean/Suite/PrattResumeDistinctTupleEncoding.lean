import Suite.PrattV14DistinctFrontiers

namespace Pratt
open scoped BigOperators
noncomputable section

variable {X G : Type*} [DecidableEq X] [DecidableEq G]

def prattDistinctWords (g : X→G) : ℕ→Finset X→Finset (List X)
  | 0,_ => {[]}
  | k+1,S => S.biUnion (fun x =>
      (prattDistinctWords g k (S.filter (fun y=>g y≠g x))).image (List.cons x))

theorem pratt_mem_distinct_words (g : X→G) (S : Finset X) (k : ℕ) (l : List X) :
    l∈prattDistinctWords g k S ↔
      l.length=k ∧ (∀ x∈l,x∈S) ∧ l.Pairwise (fun x y=>g x≠g y) := by
  induction k generalizing S l with
  | zero => cases l <;> simp [prattDistinctWords]
  | succ k ih =>
    cases l with
    | nil =>
      simp only [prattDistinctWords,Finset.mem_biUnion,Finset.mem_image,List.cons_ne_nil,
        and_false,exists_false,List.length_nil,Nat.zero_ne_add_one,false_and]
    | cons x l =>
      simp only [prattDistinctWords,Finset.mem_biUnion,Finset.mem_image,List.cons.injEq]
      constructor
      · rintro ⟨y,hy,u,hu,rfl,rfl⟩
        obtain ⟨hl,hL,hP⟩:= (ih _ _).mp hu
        refine ⟨by simpa using hl,?_ ,List.pairwise_cons.mpr ⟨?_,hP⟩⟩
        · intro z hz
          obtain rfl|hz := List.mem_cons.mp hz
          · exact hy
          · exact (Finset.mem_filter.mp (hL z hz)).1
        · intro z hz
          exact (Finset.mem_filter.mp (hL z hz)).2.symm
      · rintro ⟨hl,hL,hP⟩
        have HP := List.pairwise_cons.mp hP
        refine ⟨x,hL _ (by simp),l,(ih _ _).mpr ⟨by simpa using hl,?_,HP.2⟩,rfl,rfl⟩
        intro z hz
        exact Finset.mem_filter.mpr ⟨hL _ (List.mem_cons_of_mem _ hz),(HP.1 z hz).symm⟩

/-- The earlier recursive distinct-group lower moment is exactly the
    product-weight sum over a concrete finite set of ordered words. -/
theorem pratt_distinct_word_moment_exact (g : X→G) (w : X→ℝ) (k : ℕ) (S : Finset X) :
    (∑ l∈prattDistinctWords g k S,(l.map w).prod)=distinctGroupMoment w g k S := by
  induction k generalizing S with
  | zero => simp [prattDistinctWords,distinctGroupMoment]
  | succ k ih =>
    rw [prattDistinctWords,distinctGroupMoment,Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_image (fun a _ b _ H=>List.cons.inj H |>.2),←ih,Finset.mul_sum]
      rfl
    · intro x hx y hy hxy
      apply Finset.disjoint_left.mpr
      intro l hl hr
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hl
      obtain ⟨v,hv,H⟩:=Finset.mem_image.mp hr
      exact hxy (List.cons.inj H).1.symm

#print axioms pratt_mem_distinct_words
#print axioms pratt_distinct_word_moment_exact
end
end Pratt
