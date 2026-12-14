import Suite.MatroidV22SparseStabilityDiscard

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E I V L : Type} [Fintype E] [Fintype I] [Fintype L]
  [DecidableEq E] [DecidableEq V] [DecidableEq L]

/-- Pass from contracted residual weights to original masses after the
simultaneous basis repair. The returned set witnesses both the deletion
bound and the total error in line weights, with omitted lines included. -/
theorem sparse_stability_clean_original_masses
    (r : I → Finset E → ℕ) (hm : ∀ i, ∀ ⦃A B⦄, A⊆B → r i A≤r i B)
    (hs : ∀ i A B, r i (A∪B)+r i (A∩B)≤r i A+r i B)
    (hc : ∀ i A, r i A≤A.card) (hStep : ∀ i A e,r i (insert e A)≤r i A+1)
    (U S : Finset E) (hS : S⊆U) (slot : I → E → V) (rep : I → V → E)
    (hInj : ∀ i, Set.InjOn (rep i) (↑(S.image (slot i)) : Set V))
    (hPar : ∀ i e, e∈S → r i {e}=1 ∧ r i {rep i (slot i e)}=1 ∧ r i {e,rep i (slot i e)}=1)
    (x z : E → ℝ) (hz : ∀ e,0≤z e) (hzx : ∀ e,z e≤x e)
    (hUnit : ∀ i v, v∈S.image (slot i) → rankLoad z (S.filter (fun e => slot i e=v))≤1)
    (hFeas : ∀ i, rankLoad z S≤r i S)
    (Δ : I → ℝ) (hMass : ∀ i, ((S.image (slot i)).card:ℝ)-Δ i≤rankLoad z S)
    (line : E → L) (target : L → ℝ) :
    ∃ T⊆S,
      (∀ i A, A⊆T → r i A=(A.image (slot i)).card) ∧
      rankLoad x (U\T)≤rankLoad x (U\S)+(∑ i : I, Δ i)+rankLoad (fun e => x e-z e) U ∧
      (∑ l : L, |rankLoad x (T.filter (fun e => line e=l))-target l|) ≤
        (∑ l : L, |rankLoad z (S.filter (fun e => line e=l))-target l|)+
          (∑ i : I, Δ i)+rankLoad (fun e => x e-z e) U := by
  classical
  obtain ⟨T,hT,hDel,hRank⟩ := sparse_stability_simultaneous_rank_repair r hm hs hc hStep
    S slot rep hInj hPar z hz hUnit hFeas Δ hMass
  refine ⟨T,hT,hRank,?_,?_⟩
  · have hDis : Disjoint (U\S) (S\T) := by
      rw [Finset.disjoint_left]
      exact fun e he hf => (Finset.mem_sdiff.mp he).2 (Finset.mem_sdiff.mp hf).1
    have hUnion : (U\S) ∪ (S\T) = U\T := by
      ext e
      simp only [Finset.mem_union,Finset.mem_sdiff]
      have hST : e∈T → e∈S := fun h => hT h
      have hSU : e∈S → e∈U := fun h => hS h
      tauto
    have hMass' : rankLoad x (U\T)=rankLoad x (U\S)+rankLoad x (S\T) := by
      unfold rankLoad
      rw [← hUnion, Finset.sum_union hDis]
    have hDiff : rankLoad x (S\T)=rankLoad z (S\T)+rankLoad (fun e => x e-z e) (S\T) := by
      unfold rankLoad
      rw [Finset.sum_sub_distrib]
      ring
    have hBound : rankLoad (fun e => x e-z e) (S\T)≤rankLoad (fun e => x e-z e) U :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset.trans hS)
        (fun e _ _ => sub_nonneg.mpr (hzx e))
    linarith only [hMass',hDiff,hBound,hDel]
  · have hBound : rankLoad (fun e => x e-z e) T≤rankLoad (fun e => x e-z e) U :=
      Finset.sum_le_sum_of_subset_of_nonneg (hT.trans hS) (fun e _ _ => sub_nonneg.mpr (hzx e))
    have h := sparse_stability_merged_mass_transfer S T hT line target x z hz hzx
    linarith only [h,hBound,hDel]

#print axioms sparse_stability_clean_original_masses
end
end MatroidBounds
