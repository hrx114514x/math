import Suite.MatroidV10PrivateDerivativeKernel
import Suite.MatroidV10PrivateColumnOwner
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {D R V : Type} [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R] [DecidableEq V]

/-- Actual derivative-direction sparsification in the nonzero-column
case: every active group sees at most four moving variables. -/
theorem private_derivative_dependence_four_moves
    (S : D → Finset V) (hS : ∀ d,(S d).card≤2)
    (hDis : Set.PairwiseDisjoint (Set.univ : Set D) S)
    (owner : V → Option R) (b : D → V → ℝ)
    (hb : ∀ d v,v∈S d → b d v≠0)
    (hne : ∀ d, ∃ r : R,(∑ v ∈ (S d).filter (fun v => owner v=some r),b d v)≠0)
    (hDim : Fintype.card R<Fintype.card D) :
    ∃ f : D → ℝ,f≠0 ∧
      (∀ r : R,(∑ d : D,f d*(∑ v ∈ (S d).filter (fun v => owner v=some r),b d v))=0) ∧
      ∀ r : R,((((Finset.univ : Finset D).filter (fun d => f d≠0)).biUnion S).filter
        (fun v => owner v=some r)).card≤4 := by
  classical
  let a (d : D) (r : R) := ∑ v ∈ (S d).filter (fun v => owner v=some r),b d v
  have hTouched (d : D) (r : R) : a d r≠0 ↔ ∃ v∈S d,owner v=some r := by
    let active := (Finset.univ : Finset R).image some
    have hNZ : ∃ g∈active,(∑ v ∈ (S d).filter (fun v => owner v=g),b d v)≠0 := by
      obtain ⟨r,hr⟩ := hne d
      exact ⟨some r,Finset.mem_image_of_mem _ (Finset.mem_univ r),hr⟩
    exact private_two_variable_column_owner_support (S d) (hS d) owner active (b d) (hb d)
      hNZ (some r) (Finset.mem_image_of_mem _ (Finset.mem_univ r))
  obtain ⟨f,T,W,hf,hT,hK,hW,hDim',hRow⟩ :=
    private_minimal_derivative_dependence a (private_derivative_kernel_of_card_lt a hDim)
  let allMove := T.biUnion S
  let move (r : R) := allMove.filter (fun v => owner v=some r)
  have hNon (r : R) (hr : r∈W) : 2≤(move r).card := by
    obtain ⟨d,e,hd,he,hde⟩ := Finset.one_lt_card_iff.mp (hRow r hr)
    obtain ⟨v,hv,hvr⟩ := (hTouched d r).mp (Finset.mem_filter.mp hd).2
    obtain ⟨u,hu,hur⟩ := (hTouched e r).mp (Finset.mem_filter.mp he).2
    have hV : v∈move r := Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨d,(Finset.mem_filter.mp hd).1,hv⟩,hvr⟩
    have hU : u∈move r := Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨e,(Finset.mem_filter.mp he).1,hu⟩,hur⟩
    exact Finset.one_lt_card_iff.mpr ⟨v,u,hV,hU,fun h =>
      (Finset.disjoint_left.mp (hDis (Set.mem_univ d) (Set.mem_univ e) hde)) hv (h.symm ▸ hu)⟩
  have hDisMove : Set.PairwiseDisjoint (↑W : Set R) move := by
    intro r hr q hq hne
    apply Finset.disjoint_left.mpr
    intro v hv hu
    exact hne (Option.some.inj ((Finset.mem_filter.mp hv).2.symm.trans (Finset.mem_filter.mp hu).2))
  have hSum : (∑ r ∈ W,(move r).card)=(W.biUnion move).card := by
    simpa using (Finset.sum_biUnion (f := fun _ : V => (1:ℕ))
      (fun r hr q hq hne => hDisMove hr hq hne)).symm
  have hBound : (∑ r ∈ W,(move r).card)≤2*T.card := by
    rw [hSum]
    have hSub : W.biUnion move⊆allMove := by
      intro v hv
      obtain ⟨r,hr,hm⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_filter.mp hm).1
    exact (Finset.card_le_card hSub).trans (private_moving_variable_count T S (fun d _ => hS d))
  have hLim (r : R) : (move r).card≤4 := by
    by_cases hr : r∈W
    · exact private_derivative_rows_four W T (fun r => (move r).card) hDim' hBound hNon r hr
    · have hEmpty : move r = ∅ := by
        ext v
        simp only [Finset.not_mem_empty,iff_false]
        intro hv
        obtain ⟨hu,hvr⟩ := Finset.mem_filter.mp hv
        obtain ⟨d,hd,hv⟩ := Finset.mem_biUnion.mp hu
        exact hr ((hW r).mpr ⟨d,hd,(hTouched d r).mpr ⟨v,hv,hvr⟩⟩)
      simp [hEmpty]
  have hT' : (Finset.univ : Finset D).filter (fun d => f d≠0)=T := by
    ext d; simp [hT]
  exact ⟨f,hf,hK,fun r => by rw [hT']; exact hLim r⟩

#print axioms private_derivative_dependence_four_moves
end
end MatroidBounds
