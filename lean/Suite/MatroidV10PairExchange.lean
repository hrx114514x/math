import Suite.MatroidProjectionCapacity

namespace MatroidBounds

variable {E C : Type} [DecidableEq E]

/-- Two parallel nonloops are rank-interchangeable over every surrounding set,
    not just over the chosen optimum. -/
theorem parallel_insert_rank_eq (r : Finset E → ℕ)
    (hm : ∀ ⦃A B⦄, A ⊆ B → r A ≤ r B)
    (hs : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B)
    (a b : E) (ha : r {a} = 1) (hb : r {b} = 1)
    (hab : r {a,b} ≤ 1) (T : Finset E) :
    r (insert a T) = r (insert b T) := by
  have h₁ := hs (insert a T) ({a,b} : Finset E)
  have h₂ := hs (insert b T) ({a,b} : Finset E)
  have hi₁ : 1 ≤ r (insert a T ∩ {a,b}) := by
    rw [← ha]
    exact hm (by simp)
  have hi₂ : 1 ≤ r (insert b T ∩ {a,b}) := by
    rw [← hb]
    exact hm (by simp)
  have hu₁ : insert b T ⊆ insert a T ∪ {a,b} := by
    intro e h
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at h ⊢
    tauto
  have hu₂ : insert a T ⊆ insert b T ∪ {a,b} := by
    intro e h
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at h ⊢
    tauto
  have hu₁' := hm hu₁
  have hu₂' := hm hu₂
  omega

/-- If a pair has two ranks in the contraction by S, deleting a selected
    pivot before inserting the pair preserves independence. -/
theorem pair_insert_after_erase (r : Finset E → ℕ)
    (hcard : ∀ X, r X ≤ X.card)
    (hstep : ∀ X e, r (insert e X) ≤ r X + 1)
    (S : Finset E) (f e g : E)
    (hf : f ∈ S) (he : e ∉ S) (hg : g ∉ S) (heg : e ≠ g)
    (hpair : S.card + 2 ≤ r (insert e (insert g S))) :
    r (insert e (insert g (S.erase f))) = (insert e (insert g (S.erase f))).card := by
  let B := insert e (insert g (S.erase f))
  have hi : insert f B = insert e (insert g S) := by
    ext x
    simp only [B, Finset.mem_insert, Finset.mem_erase]
    by_cases hx : x = f
    · subst x; simp [hf]
    · simp only [hx, false_or, ne_eq, not_false_eq_true, true_and]
  have hcount : (insert f B).card = B.card + 1 := by
    apply Finset.card_insert_of_not_mem
    have hfe : f ≠ e := fun h => he (h ▸ hf)
    have hfg : f ≠ g := fun h => hg (h ▸ hf)
    simp [B,hfe,hfg]
  have htotal : (insert f B).card = S.card + 2 := by
    have hn : e ∉ insert g S := by simp [heg,he]
    rw [hi, Finset.card_insert_of_not_mem hn, Finset.card_insert_of_not_mem hg]
  have hh := hstep B f
  rw [hi] at hh
  have hc := hcard B
  change r B = B.card
  omega

/-- The actual pair insertion argument for distinct blocking colors, under the
    rank conditions that express a unique parallel blocker in each color. -/
theorem distinct_blockers_cannot_both_clear_other_colors
    (r : C → Finset E → ℕ) (q : E → ℝ)
    (hm : ∀ c, ∀ ⦃A B⦄, A ⊆ B → r c A ≤ r c B)
    (hs : ∀ c A B, r c (A ∪ B) + r c (A ∩ B) ≤ r c A + r c B)
    (hcard : ∀ c X, r c X ≤ X.card)
    (hstep : ∀ c X e, r c (insert e X) ≤ r c X + 1)
    (S : Finset E) (f e g : E) (i j : C) (_hij : i ≠ j)
    (hf : f ∈ S) (he : e ∉ S) (hg : g ∉ S) (heg : e ≠ g)
    (hi : r i {f} = 1 ∧ r i {e} = 1 ∧ r i {f,e} ≤ 1 ∧
      r i (insert g S) = S.card + 1)
    (hj : r j {f} = 1 ∧ r j {g} = 1 ∧ r j {f,g} ≤ 1 ∧
      r j (insert e S) = S.card + 1)
    (hprice : q f < q e + q g)
    (hopt : ∀ T : Finset E, (∀ c, r c T = T.card) → rankLoad q T ≤ rankLoad q S) :
    ∃ c, c ≠ i ∧ c ≠ j ∧ r c (insert e (insert g S)) < S.card + 2 := by
  classical
  by_contra! hn
  let A := S.erase f
  let B := insert e (insert g A)
  have hA : A ⊆ S := Finset.erase_subset _ _
  have heA : e ∉ A := fun h => he (hA h)
  have hgA : g ∉ A := fun h => hg (hA h)
  have heB : e ∉ insert g A := by simp [heg,heA]
  have hfA : f ∉ A := Finset.not_mem_erase _ _
  have hSi : insert f A = S := Finset.insert_erase hf
  have hAC : A.card + 1 = S.card := by
    rw [← Finset.card_insert_of_not_mem hfA, hSi]
  have hBC : B.card = S.card + 1 := by
    change (insert e (insert g A)).card = _
    rw [Finset.card_insert_of_not_mem heB, Finset.card_insert_of_not_mem hgA]
    omega
  have hB : ∀ c, r c B = B.card := by
    intro c
    by_cases hci : c = i
    · subst c
      rw [hBC]
      change r i (insert e (insert g A)) = _
      rw [← parallel_insert_rank_eq (r i) (hm i) (hs i) f e
        hi.1 hi.2.1 hi.2.2.1 (insert g A), Finset.insert_comm f g, hSi]
      exact hi.2.2.2
    by_cases hcj : c = j
    · subst c
      rw [hBC]
      change r j (insert e (insert g A)) = _
      rw [Finset.insert_comm e g,
        ← parallel_insert_rank_eq (r j) (hm j) (hs j) f g
          hj.1 hj.2.1 hj.2.2.1 (insert e A), Finset.insert_comm f e, hSi]
      exact hj.2.2.2
    exact pair_insert_after_erase (r c) (hcard c) (hstep c) S f e g
      hf he hg heg (hn c hci hcj)
  have hwi := hopt B hB
  have hwB : rankLoad q B = q e + (q g + rankLoad q A) := by
    unfold rankLoad
    change (∑ x ∈ insert e (insert g A), q x) = _
    rw [Finset.sum_insert heB, Finset.sum_insert hgA]
  have hwS : rankLoad q S = q f + rankLoad q A := by
    conv_lhs => rw [← hSi]
    unfold rankLoad
    rw [Finset.sum_insert hfA]
  rw [hwB, hwS] at hwi
  linarith

/-- A sole blocker cannot have strictly lower price than its parallel
    client in a maximum-weight common independent set. In reverse accounting,
    one known parallel blocker of lower price forces an additional blocker. -/
theorem cheaper_parallel_pivot_forces_another_blocker
    (r : C → Finset E → ℕ) (q : E → ℝ)
    (hm : ∀ c, ∀ ⦃A B⦄, A ⊆ B → r c A ≤ r c B)
    (hs : ∀ c A B, r c (A ∪ B) + r c (A ∩ B) ≤ r c A + r c B)
    (hcard : ∀ c X, r c X ≤ X.card)
    (hstep : ∀ c X e, r c (insert e X) ≤ r c X + 1)
    (S : Finset E) (f e : E) (i : C)
    (hf : f ∈ S) (he : e ∉ S)
    (hS : ∀ c, r c S = S.card)
    (hi : r i {f} = 1 ∧ r i {e} = 1 ∧ r i {f,e} ≤ 1)
    (hprice : q f < q e)
    (hopt : ∀ T : Finset E, (∀ c, r c T = T.card) → rankLoad q T ≤ rankLoad q S) :
    ∃ c, c ≠ i ∧ r c (insert e S) < S.card + 1 := by
  classical
  by_contra! hn
  let A := S.erase f
  let B := insert e A
  have hA : A ⊆ S := Finset.erase_subset _ _
  have heA : e ∉ A := fun h => he (hA h)
  have hfA : f ∉ A := Finset.not_mem_erase _ _
  have hSf : insert f A = S := Finset.insert_erase hf
  have hSC : S.card = A.card + 1 := by
    rw [← hSf, Finset.card_insert_of_not_mem hfA]
  have hBC : B.card = S.card := (Finset.card_insert_of_not_mem heA).trans hSC.symm
  have hB : ∀ c, r c B = B.card := by
    intro c
    by_cases hc : c = i
    · subst c
      change r i (insert e A) = _
      rw [← parallel_insert_rank_eq (r i) (hm i) (hs i) f e
        hi.1 hi.2.1 hi.2.2 A, hSf, hBC]
      exact hS i
    have hIns : insert f B = insert e S := by
      change insert f (insert e A) = _
      rw [Finset.insert_comm f e, hSf]
    have hr := hstep c B f
    rw [hIns] at hr
    have hh := hn c hc
    have hmax := hcard c B
    omega
  have hw := hopt B hB
  have hwB : rankLoad q B = q e + rankLoad q A := Finset.sum_insert heA
  have hwS : rankLoad q S = q f + rankLoad q A := by
    conv_lhs => rw [← hSf]
    exact Finset.sum_insert hfA
  rw [hwB,hwS] at hw
  linarith

#print axioms cheaper_parallel_pivot_forces_another_blocker
#print axioms parallel_insert_rank_eq
#print axioms pair_insert_after_erase
#print axioms distinct_blockers_cannot_both_clear_other_colors
end MatroidBounds
