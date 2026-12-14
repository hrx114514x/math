import Suite.MatroidV10SparseRepresentativeCover
import Suite.MatroidV10SparseSmallRepresentative
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E I G : Type} [Fintype E] [Fintype I] [DecidableEq E] [DecidableEq G]

/-- Unconditional representative extraction from actual rank and graph data
in the small-family regime. In particular, the threshold in the source
Lemma 1 suffices for at most two groups. -/
theorem sparse_small_actual_representatives
    (groups : Finset G) (A : G → Finset E) (dom : I → Finset E)
    (r : I → Finset E → ℕ) (neighbor : E → Finset E)
    (hSym : ∀ e f, e∈neighbor f ↔ f∈neighbor e)
    (h0 : ∀ i,r i ∅=0)
    (hm : ∀ i, ∀ ⦃S U⦄, S⊆U → r i S≤r i U)
    (hs : ∀ i S U,r i (S∪U)+r i (S∩U)≤r i S+r i U)
    (hc : ∀ i S,r i S≤S.card)
    (x : E → ℝ) (hx : ∀ e,0≤x e ∧ x e≤1)
    (hFeas : ∀ i F,F⊆dom i → rankLoad x F≤r i F)
    (D c : ℝ) (hD0 : 0≤D) (hc0 : 0≤c)
    (hD : ∀ e,rankLoad x (neighbor e)≤D)
    (hC : ∀ e,((Finset.univ.filter (fun i => e∈dom i)).card:ℝ)≤c)
    (hDis : Set.PairwiseDisjoint (↑groups : Set G) A)
    (hMass : ∀ g∈groups,(1+D+c)*((groups.card-1:ℕ):ℝ)<rankLoad x (A g)) :
    ∃ S : Finset E, (∀ e∈S,∀ f∈S,e≠f → e∉neighbor f) ∧
      (∀ i,r i (S∩dom i)=(S∩dom i).card) ∧
      S⊆groups.biUnion A ∧ ∀ g∈groups,(S∩A g).card=1 := by
  classical
  let valid (S : Finset E) := (∀ e∈S,∀ f∈S,e≠f → e∉neighbor f) ∧
    (∀ i,r i (S∩dom i)=(S∩dom i).card)
  let close (S : Finset E) (i : I) := actualRankClosure (r i) (S∩dom i) ∩ dom i
  let bad (S : Finset E) := S ∪ S.biUnion neighbor ∪ (Finset.univ : Finset I).biUnion (close S)
  have hEmpty : valid ∅ := by simp [valid,h0]
  have hBad (S : Finset E) (_ : valid S) : rankLoad x (bad S) ≤ (1+D+c)*S.card := by
    apply sparse_weighted_representative_domination (bad S) S neighbor dom r hm hs hc x hx hFeas D c
      (fun e _ => hD e) (fun e _ => hC e)
    intro e he
    rcases Finset.mem_union.mp he with h|h
    · rcases Finset.mem_union.mp h with h|h
      · exact Or.inl h
      · obtain ⟨f,hf,he⟩ := Finset.mem_biUnion.mp h
        exact Or.inr (Or.inl ⟨f,hf,he⟩)
    · obtain ⟨i,hi,hi'⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hCl,hDom⟩ := Finset.mem_inter.mp hi'
      exact Or.inr (Or.inr ⟨i,hDom,hCl⟩)
  have hAdd (S : Finset E) (e : E) (hS : valid S) (he : e∉bad S) : valid (insert e S) := by
    have heS : e∉S := fun h => he (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have heN : ∀ f∈S,e∉neighbor f := fun f hf h =>
      he (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f,hf,h⟩)))
    refine ⟨?_,?_⟩
    · intro a ha b hb hab
      have haa := Finset.mem_insert.mp ha
      have hbb := Finset.mem_insert.mp hb
      rcases haa with hae|ha'
      · subst a
        rcases hbb with hbe|hb'
        · subst b
          exact False.elim (hab rfl)
        · exact heN b hb'
      · rcases hbb with hbe|hb'
        · subst b
          exact fun hh => heN a ha' ((hSym a e).mp hh)
        · exact hS.1 a ha' b hb' hab
    · intro i
      by_cases hi : e∈dom i
      · have hCl : e∉actualRankClosure (r i) (S∩dom i) := fun h =>
          he (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
            Finset.mem_inter.mpr ⟨h,hi⟩⟩))
        have hI : insert e S ∩ dom i = insert e (S∩dom i) := by
          ext a
          simp only [Finset.mem_inter,Finset.mem_insert]
          constructor
          · rintro ⟨rfl|ha,hd⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨ha,hd⟩
          · rintro (rfl|⟨ha,hd⟩)
            · exact ⟨Or.inl rfl,hi⟩
            · exact ⟨Or.inr ha,hd⟩
        rw [hI,Finset.card_insert_of_not_mem (fun h => heS (Finset.mem_inter.mp h).1)]
        have hne : r i (insert e (S∩dom i)) ≠ r i (S∩dom i) := fun h =>
          hCl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        have hlo := hm i (Finset.subset_insert e (S∩dom i))
        have hup := hc i (insert e (S∩dom i))
        rw [Finset.card_insert_of_not_mem (fun h => heS (Finset.mem_inter.mp h).1)] at hup
        have hEq := hS.2 i
        omega
      · have hI : insert e S∩dom i=S∩dom i := by
          ext a
          simp only [Finset.mem_inter,Finset.mem_insert]
          constructor
          · rintro ⟨rfl|ha,hd⟩
            · exact False.elim (hi hd)
            · exact ⟨ha,hd⟩
          · exact fun h => ⟨Or.inr h.1,h.2⟩
        simpa [hI] using hS.2 i
  obtain ⟨S,hS,hSub,_,hRep⟩ := sparse_small_family_representatives groups A x
    (fun e => (hx e).1) (1+D+c) (by linarith) valid bad hEmpty hBad hAdd hDis hMass
  exact ⟨S,hS.1,hS.2,hSub,hRep⟩

#print axioms sparse_small_actual_representatives
end
end MatroidBounds
