import Suite.MatroidV10ParallelDistinct
import Suite.MatroidV22SparseFrugalObstruction
import Suite.MatroidV22SparseHomologicalHall

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E I G : Type} [Fintype E] [Fintype I] [Fintype G]
  [DecidableEq E] [DecidableEq G]

/-- Exact Sparse Lemma 1 for a partition: actual topological domination
from the deletion/link obstruction recursion and actual homological
Hall. No topological or oracle premise is supplied. -/
theorem sparse_weighted_representatives_partition
    (color : E→G)
    (neighbors : E → Finset E) (hSym : ∀ a b,a∈neighbors b ↔ b∈neighbors a)
    (dom : I → Finset E) (r : I → Finset E → ℕ)
    (hm : ∀ i,∀ ⦃A B⦄,A⊆B → r i A≤r i B)
    (hs : ∀ i A B,r i (A∪B)+r i (A∩B)≤r i A+r i B)
    (hc : ∀ i A,r i A≤A.card)
    (x : E → ℝ) (hx : ∀ e,0≤x e ∧ x e≤1)
    (hFeas : ∀ i F,F⊆dom i → rankLoad x F≤r i F)
    (D c : ℝ) (hD0 : 0≤D) (hc0 : 0≤c)
    (hD : ∀ e,rankLoad x (neighbors e)≤D)
    (hC : ∀ e,((Finset.univ.filter (fun i => e∈dom i)).card:ℝ)≤c)
    (hMass : ∀ j,2*(1+D+c)≤rankLoad x (Finset.univ.filter (fun e => color e=j))) :
    ∃ S : Finset E,
      (∀ a∈S,∀ b∈S,a≠b → a∉neighbors b) ∧
      (∀ i,r i (S∩dom i)=(S∩dom i).card) ∧
      ∀ j,(S.filter (fun e => color e=j)).card=1 := by
  classical
  let hyper := sparseRepresentativeHyperedge neighbors dom r
  let valid (S : Finset E) := ∀ F⊆S,¬hyper F
  have hEmpty : valid ∅ := by
    intro F hF hH
    have he : F=∅ := Finset.subset_empty.mp hF
    subst F
    rcases hH with ⟨a,b,_,_,hh⟩|⟨i,_,hh⟩
    · have h : a∈({a,b}:Finset E) := by simp
      rw [← hh] at h
      exact Finset.not_mem_empty _ h
    · have he := hh.1
      rw [Finset.card_empty] at he
      omega
  have hFill (A : Finset G) (hA : A.Nonempty) (z : SparseFaceChain E)
      (hz : z∈sparseFaceSupport color valid A (A.card-1)) (hb : sparseFaceBoundary z=0) :
      ∃ w∈sparseFaceSupport color valid A A.card,sparseFaceBoundary w=z := by
    apply Classical.byContradiction
    intro hNo
    let U := (Finset.univ : Finset E).filter (fun e => color e∈A)
    let edges := (Finset.univ : Finset (Finset E)).filter (fun F => F⊆U ∧ hyper F)
    have hV (S : Finset E) :
        sparseResidualFaces ∅ U edges S ↔ valid S ∧ S.image color⊆A := by
      constructor
      · intro h
        refine ⟨?_,?_⟩
        · intro F hF hH
          have hE : F∈edges := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hF.trans h.1,hH⟩
          exact h.2 F hE (by simpa using hF)
        · intro j hj
          obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
          exact (Finset.mem_filter.mp (h.1 hv)).2
      · intro ⟨hValid,hColor⟩
        refine ⟨fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hColor (Finset.mem_image_of_mem _ he)⟩,
          fun F hF hSub => hValid F (by simpa using hSub) (Finset.mem_filter.mp hF).2.2⟩
    have hObs : sparseUnfilledCycle (sparseResidualFaces ∅ U edges) (A.card-1) z := by
      refine ⟨fun T ht => ⟨(hV T).mpr ⟨(hz T ht).1,(hz T ht).2.2⟩,(hz T ht).2.1⟩,hb,?_⟩
      intro w hw he
      apply hNo
      refine ⟨w,?_,he⟩
      intro T ht
      have ht' := hw T ht
      have hF := (hV T).mp ht'.1
      have hp := Finset.card_pos.mpr hA
      exact ⟨hF.1, by omega, hF.2⟩
    obtain ⟨es,T,hT,hT0,hFr,hEs,hCost,hDom⟩ := sparse_frugal_from_unfilled_cycle
      (U.card+edges.card) ∅ U edges (by simp) le_rfl (A.card-1) z hObs
    have hW : ∀ e∈U,e∈T ∨ (∃ f∈T,e∈neighbors f) ∨
        (∃ i,e∈dom i ∧ e∈actualRankClosure (r i) (T∩dom i)) :=
      sparse_representative_hyperedge_domination neighbors hSym dom r hm hs U T
        (fun e he hn => by
          obtain ⟨F,hF,heF,hErase⟩ := hDom e he hn
          exact ⟨F,(Finset.mem_filter.mp hF).2.2,heF,hErase⟩)
    have hCover := sparse_weighted_representative_domination U T neighbors dom r hm hs hc
      x hx hFeas D c (fun e _ => hD e) (fun e _ => hC e) hW
    have hFiber :
        rankLoad x U = ∑ j∈A,rankLoad x (Finset.univ.filter (fun e => color e=j)) := by
      have hEq (j : G) (hj : j∈A) :
          U.filter (fun e => color e=j)=Finset.univ.filter (fun e => color e=j) := by
        ext e
        simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨And.right,fun he => ⟨he.symm ▸ hj,he⟩⟩
      unfold rankLoad
      calc
        _ = ∑ j∈A,∑ e∈U.filter (fun e => color e=j), x e :=
          (Finset.sum_fiberwise_of_maps_to (fun e he => (Finset.mem_filter.mp he).2) x).symm
        _ = _ := Finset.sum_congr rfl (fun j hj => by rw [hEq j hj])
    have hLower : 2*(1+D+c)*(A.card:ℝ)≤rankLoad x U := by
      rw [hFiber]
      have hh := Finset.sum_le_sum (s := A) (fun j _ => hMass j)
      simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm] using hh
    have hL : 2*(A.card:ℝ)≤T.card := by
      apply le_of_mul_le_mul_left _ (show 0<1+D+c by linarith)
      nlinarith only [hLower,hCover]
    have hCard : 2*A.card≤T.card := by exact_mod_cast hL
    have hh := sparse_frugal_union_cardinal (∅ : Finset E) es hFr
    rw [← hT,Finset.card_empty,zero_add] at hh
    rw [Finset.sdiff_empty] at hCost
    have hp := Finset.card_pos.mpr hA
    omega
  obtain ⟨S,hS,hColors,hCard⟩ := sparse_finite_homological_hall color valid hEmpty hFill
  have hInj : Set.InjOn color (↑S : Set E) := Finset.card_image_iff.mp (by rw [hColors,Finset.card_univ,hCard])
  have hInh (i : I) (A B : Finset E) (hAB : A⊆B) (hB : r i B=B.card) :
      r i A=A.card := by
    apply independent_rank_subsets (r i) (hc i) _ B A hAB hB
    intro S e
    have hStep := hs i S {e}
    have hCard' : r i {e}≤1 := by simpa using hc i {e}
    rw [show S∪({e}:Finset E)=insert e S by ext v; simp [or_comm]] at hStep
    omega
  have hGood := (sparse_representative_hyperedge_free_iff neighbors dom r hc
    (fun i _ _ h => hInh i _ _ h) S).mp hS
  refine ⟨S,hGood.1,hGood.2,?_⟩
  intro g
  have hg : g∈S.image color := hColors.symm ▸ Finset.mem_univ g
  obtain ⟨v,hv,hg⟩ := Finset.mem_image.mp hg
  apply Finset.card_eq_one.mpr
  refine ⟨v,?_⟩
  ext a
  simp only [Finset.mem_filter,Finset.mem_singleton]
  exact ⟨fun h => hInj h.1 hv (h.2.trans hg.symm),fun he => he.symm ▸ ⟨hv,hg⟩⟩

#print axioms sparse_weighted_representatives_partition
end
end MatroidBounds
