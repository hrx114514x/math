import Suite.MatroidV10SparseTransversalBranch

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

/-- Resolve one specified summand only. Matching is required solely on its
own labels; the extension sends zero mass from outside its domain. -/
theorem sparse_transversal_fractional_representatives_on_domain
    (D : Finset E) (r : Unit → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (adj : E → V → Prop)
    (hMatch : ∀ S⊆D, r () S=S.card → ∃ a : E → Option V,
      Set.InjOn a (↑S : Set E) ∧ ∀ e∈S,∃ v,a e=some v ∧ adj e v)
    (x : E → ℝ) (hx : ∀ e,0≤x e) (hFeas : ∀ S⊆D,rankLoad x S≤r () S) :
    ∃ m : E → V → ℝ, (∀ e v,0≤m e v) ∧
      (∀ e v,0<m e v → e∈D ∧ adj e v) ∧
      (∀ e,(∑ v : V,m e v)=if e∈D then x e else 0) ∧
      (∀ v,(∑ e : E,m e v)≤1) := by
  classical
  let F := {e : E // e∈D}
  let π : F → E := Subtype.val
  have hπ : Function.Injective π := Subtype.val_injective
  let rr (_ : Unit) (S : Finset F) := r () (S.image π)
  have hh : FiniteRankAxioms rr := sparse_parallel_copy_rank_axioms r hr π
  have hSub (S : Finset F) : S.image π⊆D := by
    intro e he
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp he
    exact f.property
  have hFeas' (S : Finset F) : rankLoad (fun f => x (π f)) S≤rr () S := by
    have h := hFeas (S.image π) (hSub S)
    unfold rankLoad at h ⊢
    rw [Finset.sum_image (fun _ _ _ _ eq => hπ eq)] at h
    exact h
  have hMatch' (S : Finset F) (hS : rr () S=S.card) :
      ∃ a : F → Option V, Set.InjOn a (↑S : Set F) ∧
        ∀ f∈S,∃ v,a f=some v ∧ adj (π f) v := by
    have hCard : (S.image π).card=S.card := Finset.card_image_of_injective S hπ
    obtain ⟨a,ha,hA⟩ := hMatch (S.image π) (hSub S) (hS.trans hCard.symm)
    exact ⟨a ∘ π,
      fun _ hf _ hg eq => hπ (ha (Finset.mem_image_of_mem π hf) (Finset.mem_image_of_mem π hg) eq),
      fun f hf => hA (π f) (Finset.mem_image_of_mem π hf)⟩
  obtain ⟨m,hm,hAdj,hRow,hCol⟩ := sparse_transversal_fractional_representatives
    (rr ()) (hh.zero ()) (hh.cardLe ()) (hh.mono ()) (hh.submod ()) (fun f => adj (π f))
    hMatch' (fun f => x (π f)) (fun f => hx (π f)) hFeas'
  let m' (e : E) (v : V) := if he : e∈D then m ⟨e,he⟩ v else 0
  refine ⟨m',?_,?_,?_,?_⟩
  · intro e v
    by_cases he : e∈D <;> simp [m',he,hm]
  · intro e v he
    by_cases hh : e∈D
    · exact ⟨hh,hAdj ⟨e,hh⟩ v (by simpa [m',hh] using he)⟩
    · simp [m',hh] at he
  · intro e
    by_cases he : e∈D
    · simp only [m',he,dif_pos,if_pos]
      exact hRow ⟨e,he⟩
    · simp [m',he]
  · intro v
    have hImage : (Finset.univ : Finset F).image π=D := by
      ext e
      constructor
      · exact fun he => hSub Finset.univ he
      · exact fun he => Finset.mem_image.mpr ⟨⟨e,he⟩,Finset.mem_univ _,rfl⟩
    have hSum : (∑ e ∈ D,m' e v)=∑ f : F,m f v := by
      nth_rw 1 [← hImage]
      rw [Finset.sum_image (fun _ _ _ _ eq => hπ eq)]
      exact Finset.sum_congr rfl (fun f _ => by simp [m',π,f.property])
    have hS : (∑ e : E,m' e v)=∑ e ∈ D,m' e v := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (fun e _ he => by simp [m',he])
    rw [hS,hSum]
    exact hCol v

#print axioms sparse_transversal_fractional_representatives_on_domain
end
end MatroidBounds
