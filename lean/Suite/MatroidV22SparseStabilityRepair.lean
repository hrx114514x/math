import Suite.MatroidV10SparseStabilityClasses

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E I V : Type} [Fintype E] [Fintype I] [DecidableEq E] [DecidableEq V]

/-- Simultaneous actual rank repair in every color on the same retained
support. Parallel labels need not themselves be chosen as representatives.
The total deleted mass is at most the sum of rank deficits. -/
theorem sparse_stability_simultaneous_rank_repair
    (r : I → Finset E → ℕ) (hm : ∀ i, ∀ ⦃A B⦄, A⊆B → r i A≤r i B)
    (hs : ∀ i A B, r i (A∪B)+r i (A∩B)≤r i A+r i B)
    (hc : ∀ i A, r i A≤A.card) (hStep : ∀ i A e,r i (insert e A)≤r i A+1)
    (S : Finset E) (slot : I → E → V) (rep : I → V → E)
    (hInj : ∀ i, Set.InjOn (rep i) (↑(S.image (slot i)) : Set V))
    (hPar : ∀ i e, e∈S → r i {e}=1 ∧ r i {rep i (slot i e)}=1 ∧ r i {e,rep i (slot i e)}=1)
    (x : E → ℝ) (hx : ∀ e,0≤x e)
    (hUnit : ∀ i v, v∈S.image (slot i) → rankLoad x (S.filter (fun e => slot i e=v))≤1)
    (hFeas : ∀ i, rankLoad x S≤r i S)
    (Δ : I → ℝ) (hMass : ∀ i, ((S.image (slot i)).card:ℝ)-Δ i≤rankLoad x S) :
    ∃ T⊆S, rankLoad x (S\T)≤∑ i : I, Δ i ∧
      ∀ i A, A⊆T → r i A=(A.image (slot i)).card := by
  classical
  let U (i : I) := S.image (slot i)
  let cls (i : I) (v : V) := S.filter (fun e => slot i e=v)
  have hCover (i : I) : S⊆actualRankClosure (r i) ((U i).image (rep i)) := by
    intro e he
    let b := rep i (slot i e)
    let B := (U i).image (rep i)
    have hb : b∈B := Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ he)
    have hUnion : ({e,b} : Finset E) ∪ B = insert e B := by
      ext a
      constructor <;> intro ha
      · have ha' := Finset.mem_union.mp ha
        rcases ha' with h|h
        · simp only [Finset.mem_insert,Finset.mem_singleton] at h
          rcases h with rfl|rfl <;> simp [hb]
        · exact Finset.mem_insert_of_mem h
      · rcases Finset.mem_insert.mp ha with rfl|ha
        · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_right _ ha
    have hInter : ({b} : Finset E)⊆({e,b}:Finset E)∩B := by
      intro a ha
      obtain rfl := Finset.mem_singleton.mp ha
      simp [hb]
    have h₁ := hs i ({e,b}:Finset E) B
    have h₂ := hm i hInter
    have h₃ := hm i (Finset.subset_insert e B)
    have hp := hPar i e he
    have hp₁ : r i {b}=1 := hp.2.1
    have hp₂ : r i {e,b}=1 := hp.2.2
    rw [hUnion] at h₁
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change r i (insert e B) = r i B
    omega
  have hRank (i : I) : ((U i).card:ℝ)-Δ i≤r i ((U i).image (rep i)) := by
    have h := hm i (hCover i)
    rw [actualRankClosure_rank (r i) (hm i) (hs i)] at h
    exact (hMass i).trans ((hFeas i).trans (by exact_mod_cast h))
  have h0 (i : I) : r i ∅=0 := by simpa using hc i ∅
  have hEach (i : I) := sparse_stability_basis_class_deletions (r i) (h0 i) (hm i) (hs i)
    (hStep i) (U i) (rep i) (hInj i) (cls i) x hx (hUnit i) (Δ i) (hRank i)
  choose K hK hIndependent hCost using hEach
  let D := (Finset.univ : Finset I).biUnion (fun i => (U i\K i).biUnion (cls i))
  let T := S\D
  refine ⟨T,Finset.sdiff_subset,?_,?_⟩
  · have hTD : S\T⊆D := by
      intro e he
      apply Classical.byContradiction; intro h
      exact (Finset.mem_sdiff.mp he).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp he).1,h⟩)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hTD (fun e _ _ => hx e)).trans
      ((rank_load_biUnion_le x hx _ _).trans (Finset.sum_le_sum (fun i _ => hCost i)))
  · intro i A hA
    have hT : T.image (slot i)⊆K i := by
      intro v hv
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
      apply Classical.byContradiction; intro hn
      have hU : slot i e∈U i := Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp he).1
      apply (Finset.mem_sdiff.mp he).2
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr
        ⟨slot i e, Finset.mem_sdiff.mpr ⟨hU,hn⟩, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1,rfl⟩⟩⟩
    have hTInd := independent_rank_subsets (r i) (hc i) (hStep i) _ _
      (Finset.image_subset_image hT) (hIndependent i)
    exact sparse_remaining_classes_are_partition_rank (r i) (hm i) (hs i) (hc i) (hStep i) T
      (slot i) (rep i) (fun _ a _ b eq => hInj i (hK i (hT a)) (hK i (hT b)) eq)
      hTInd (fun e he => hPar i e (Finset.mem_sdiff.mp he).1) A hA

#print axioms sparse_stability_simultaneous_rank_repair
end
end MatroidBounds
