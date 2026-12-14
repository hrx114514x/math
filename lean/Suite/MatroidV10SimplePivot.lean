import Suite.MatroidV10PairExchange

namespace MatroidBounds
variable {E B : Type} [DecidableEq E] [DecidableEq B] [Fintype B]

/-- For a direct sum, the total marginal rank is zero exactly when the
    addition has zero marginal rank in its own summand. -/
theorem direct_sum_insert_rank_eq_iff
    (part : E → B) (r : B → Finset E → ℕ) (e : E) (S : Finset E) :
    (∑ b : B, r b ((insert e S).filter (fun x => part x = b))) =
      (∑ b : B, r b (S.filter (fun x => part x = b))) ↔
    r (part e) (insert e (S.filter (fun x => part x = part e))) =
      r (part e) (S.filter (fun x => part x = part e)) := by
  classical
  have hp : ((insert e S).filter fun x => part x = part e) =
      insert e (S.filter fun x => part x = part e) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_insert]
    by_cases h : x = e
    · subst x
      simp
    · simp [h]
  have hother (b : B) (hb : b ≠ part e) :
      ((insert e S).filter fun x => part x = b) =
      (S.filter fun x => part x = b) := by
    ext x
    by_cases hx : x = e
    · subst x
      simp [Ne.symm hb]
    · simp [hx]
  have hb : part e ∈ (Finset.univ : Finset B) := Finset.mem_univ _
  rw [← Finset.sum_erase_add _ _ hb, ← Finset.sum_erase_add _ (fun b => r b (S.filter (fun x => part x = b))) hb]
  have hh : (∑ b ∈ Finset.univ.erase (part e), r b ((insert e S).filter (fun x => part x = b))) =
    ∑ b ∈ Finset.univ.erase (part e), r b (S.filter (fun x => part x = b)) :=
    Finset.sum_congr rfl (fun b h => by rw [hother b (Finset.mem_erase.mp h).1])
  rw [hh, hp, Nat.add_left_cancel_iff]

/-- Actual original single-blocker structure: outside the closure of J, an
    element blocked by a direct-sum rank function has exactly one selected
    element in its summand, that element is outside J, and the pair consists
    of parallel nonloops. Independence is supplied on each summand. -/
theorem direct_sum_blocker_outside_exceptional_closure
    (part : E → B) (r : B → Finset E → ℕ)
    (R : Finset E → ℕ) (hd : ∀ A, R A = ∑ b : B, r b (A.filter (fun x => part x = b)))
    (hcard : ∀ b A, r b A ≤ A.card)
    (e : E) (S J I : Finset E) (hJ : J = S ∩ I)
    (hSimple : ∀ f ∈ S, f ∉ I → ∀ F : Finset E, (∀ a ∈ F, part a = part f) → r (part f) F ≤ 1)
    (hIndGlobal : R S = S.card)
    (hBlocked : R (insert e S) = R S)
    (hClear : R (insert e J) ≠ R J) :
    ∃! f, f ∈ S ∧ f ∉ J ∧ part f = part e ∧
      r (part e) {f} = 1 ∧ r (part e) {e,f} = 1 := by
  classical
  rw [hd,hd,direct_sum_insert_rank_eq_iff] at hBlocked
  rw [hd,hd] at hClear
  have hLocalClear : r (part e) (insert e (J.filter (fun x => part x = part e))) ≠
      r (part e) (J.filter (fun x => part x = part e)) :=
    fun h => hClear ((direct_sum_insert_rank_eq_iff part r e J).2 h)
  have hMass : (∑ b : B, (S.filter (fun x => part x = b)).card) = S.card := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter S (Finset.univ : Finset B) part
  have hInd (b : B) : r b (S.filter (fun x => part x = b)) =
      (S.filter (fun x => part x = b)).card := by
    apply Nat.le_antisymm (hcard _ _)
    by_contra! hLess
    have hh : (∑ b : B, r b (S.filter (fun x => part x = b))) <
        ∑ b : B, (S.filter (fun x => part x = b)).card :=
      Finset.sum_lt_sum (fun c _ => hcard c _) ⟨b,Finset.mem_univ _,hLess⟩
    rw [hMass, ← hd, hIndGlobal] at hh
    exact Nat.lt_irrefl _ hh
  let b := part e
  let L (A : Finset E) := A.filter (fun x => part x = b)
  change r b (insert e (L S)) = r b (L S) at hBlocked
  change r b (insert e (L J)) ≠ r b (L J) at hLocalClear
  have hNe : L J ≠ L S := by
    intro h
    apply hLocalClear
    rwa [h]
  have hJL : L J ⊆ L S := by
    intro x hx
    obtain ⟨hx,hb⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨by rw [hJ] at hx; exact (Finset.mem_inter.mp hx).1,hb⟩
  have hN : (L S \ L J).Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    intro h
    exact hNe (Finset.Subset.antisymm hJL h)
  obtain ⟨f,hf⟩ := hN
  obtain ⟨hfs,hfb⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1
  have hfj : f ∉ J := by
    intro h
    exact (Finset.mem_sdiff.mp hf).2 (Finset.mem_filter.mpr ⟨h,hfb⟩)
  have hfI : f ∉ I := by
    intro h
    exact hfj (hJ ▸ Finset.mem_inter.mpr ⟨hfs,h⟩)
  have hr : r b (L S) ≤ 1 := by
    have hh := hSimple f hfs hfI (L S) (fun a ha => (Finset.mem_filter.mp ha).2.trans hfb.symm)
    simpa only [hfb] using hh
  have hCard : (L S).card ≤ 1 := (hInd b).symm ▸ hr
  have hff : f ∈ L S := Finset.mem_filter.mpr ⟨hfs,hfb⟩
  have hLS : L S = {f} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hff)
    simpa using hCard
  rw [hLS] at hBlocked
  have hf1 : r b {f} = 1 := by
    have hh := hInd b
    change r b (L S) = (L S).card at hh
    simpa only [hLS,Finset.card_singleton] using hh
  refine ⟨f,⟨hfs,hfj,hfb,hf1,hBlocked.trans hf1⟩,?_⟩
  intro y hy
  have hh : y ∈ L S := Finset.mem_filter.mpr ⟨hy.1,hy.2.2.1⟩
  simpa [hLS] using hh

#print axioms direct_sum_insert_rank_eq_iff
#print axioms direct_sum_blocker_outside_exceptional_closure
end MatroidBounds
