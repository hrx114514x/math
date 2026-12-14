import Suite.MatroidV22SparseRepresentativePartition

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E I G : Type} [Fintype E] [Fintype I] [DecidableEq E] [DecidableEq G]

/-- Literal weighted representative lemma of Exact Sparse, for any
finite number of disjoint groups and partially incident matroids.
The finite homological proof is entirely internal and no connectivity
or transversal oracle is a hypothesis. -/
theorem sparse_weighted_representatives_general
    (groups : Finset G) (family : G → Finset E)
    (hDis : Set.PairwiseDisjoint (↑groups : Set G) family)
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
    (hMass : ∀ j∈groups,2*(1+D+c)≤rankLoad x (family j)) :
    ∃ S : Finset E,S⊆groups.biUnion family ∧
      (∀ a∈S,∀ b∈S,a≠b → a∉neighbors b) ∧
      (∀ i,r i (S∩dom i)=(S∩dom i).card) ∧
      ∀ j∈groups,(S∩family j).card=1 := by
  classical
  let U := groups.biUnion family
  let E' := {e : E // e∈U}
  let G' := {g : G // g∈groups}
  let π (e : E') : E := e.val
  have hπ : Function.Injective π := Subtype.val_injective
  have hOwner (e : E') : ∃ g : G',π e∈family g.val := by
    obtain ⟨g,hg,he⟩ := Finset.mem_biUnion.mp e.property
    exact ⟨⟨g,hg⟩,he⟩
  let color (e : E') := (hOwner e).choose
  have hColor (e : E') (g : G') : color e=g ↔ π e∈family g.val := by
    constructor
    · intro h
      exact h ▸ (hOwner e).choose_spec
    · intro h
      apply Subtype.ext
      apply Classical.byContradiction
      intro he
      exact (Finset.disjoint_left.mp (hDis (color e).property g.property he)) (hOwner e).choose_spec h
  let neigh (e : E') := Finset.univ.filter (fun a : E' => π a∈neighbors (π e))
  let dom' (i : I) := Finset.univ.filter (fun e : E' => π e∈dom i)
  let r' (i : I) (S : Finset E') := r i (S.image π)
  let y (e : E') := x (π e)
  have hm' (i : I) {S T : Finset E'} (h : S⊆T) : r' i S≤r' i T :=
    hm i (Finset.image_subset_image h)
  have hs' (i : I) (S T : Finset E') : r' i (S∪T)+r' i (S∩T)≤r' i S+r' i T := by
    unfold r'
    rw [Finset.image_union]
    have he : (S∩T).image π⊆S.image π∩T.image π := by
      intro a ha
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_inter.mp he).1,
        Finset.mem_image_of_mem _ (Finset.mem_inter.mp he).2⟩
    exact (Nat.add_le_add_left (hm i he) _).trans (hs i _ _)
  have hc' (i : I) (S : Finset E') : r' i S≤S.card :=
    (hc i _).trans Finset.card_image_le
  have hWeight (S : Finset E') : rankLoad y S=rankLoad x (S.image π) :=
    (Finset.sum_image (fun _ _ _ _ he => hπ he)).symm
  have hFeas' (i : I) (S : Finset E') (hS : S⊆dom' i) : rankLoad y S≤r' i S := by
    rw [hWeight]
    apply hFeas i
    intro a ha
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp (hS he)).2
  have hD' (e : E') : rankLoad y (neigh e)≤D := by
    rw [hWeight]
    apply le_trans _ (hD (π e))
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => (hx a).1)
    intro a ha
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hf).2
  have hC' (e : E') : ((Finset.univ.filter (fun i => e∈dom' i)).card:ℝ)≤c := by
    have he : ((Finset.univ : Finset I).filter (fun i => e∈dom' i))=
        Finset.univ.filter (fun i => π e∈dom i) := by ext i; simp [dom']
    rw [he]
    exact hC (π e)
  have hFiber (g : G') :
      ((Finset.univ : Finset E').filter (fun e => color e=g)).image π=family g.val := by
    ext a
    constructor
    · intro ha
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
      exact (hColor e g).mp (Finset.mem_filter.mp he).2
    · intro ha
      have haU : a∈U := Finset.mem_biUnion.mpr ⟨g.val,g.property,ha⟩
      exact Finset.mem_image.mpr ⟨⟨a,haU⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(hColor _ g).mpr ha⟩,rfl⟩
  have hMass' (g : G') : 2*(1+D+c)≤rankLoad y (Finset.univ.filter (fun e => color e=g)) := by
    rw [hWeight,hFiber]
    exact hMass _ g.property
  obtain ⟨S,hS,hRank,hCounts⟩ := sparse_weighted_representatives_partition color neigh
    (fun a b => by simpa [neigh] using hSym (π a) (π b)) dom' r'
    hm' hs' hc' y (fun a => hx (π a)) hFeas' D c hD0 hc0 hD' hC' hMass'
  refine ⟨S.image π,?_ , ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ha
    exact e.property
  · intro a ha b hb hne hadj
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hb
    exact hS e he f hf (fun h => hne (congrArg π h)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hadj⟩)
  · intro i
    have hEq : (S∩dom' i).image π=(S.image π)∩dom i := by
      ext a
      constructor
      · intro ha
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_inter.mp he).1,
          (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2⟩
      · intro ha
        obtain ⟨hS,hdom⟩ := Finset.mem_inter.mp ha
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hS
        exact Finset.mem_image.mpr ⟨e,Finset.mem_inter.mpr ⟨he,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,hdom⟩⟩,rfl⟩
    rw [← hEq,Finset.card_image_of_injective _ hπ]
    exact hRank i
  · intro g hg
    let j : G' := ⟨g,hg⟩
    have hEq : (S.filter (fun e => color e=j)).image π=(S.image π)∩family g := by
      ext a
      constructor
      · intro ha
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp he).1,
          (hColor e j).mp (Finset.mem_filter.mp he).2⟩
      · intro ha
        obtain ⟨hS,hg⟩ := Finset.mem_inter.mp ha
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hS
        exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,(hColor e j).mpr hg⟩,rfl⟩
    rw [← hEq,Finset.card_image_of_injective _ hπ]
    exact hCounts j

#print axioms sparse_weighted_representatives_general
end
end MatroidBounds
