import Suite.MatroidV22SparseEqualityConverse

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {F C W : Type} [Fintype C] [DecidableEq F] [DecidableEq C] [DecidableEq W]

/-- Choose two lines in one plane through one prescribed point, and one
line in every other plane avoiding the alternate point. The resulting
set has just the indicated single-color collision. -/
theorem sparse_mixed_boosted_choice
    (s : C→F→W) (col : W→C) (hCol : ∀ c a,col (s c a)=c)
    (G : Finset F) (A : F→Finset F) (q : F→ℝ)
    (d : ℕ) (hd : 2≤d) (hC : 2≤Fintype.card C)
    (hDis : Set.PairwiseDisjoint (↑G : Set F) A)
    (hConst : ∀ g∈G,∀ a∈A g,q a=q g)
    (hPositive : ∀ f,0<q f)
    (g f : F) (hg : g∈G) (hf : f∈A g) (c₀ : C)
    (ω : Option W) (hω : ω≠some (s c₀ f)) :
    let ed (a : F) := (Finset.univ : Finset C).image (fun c => s c a)
    let P (j : F) := (A j).biUnion ed
    let L (j : F) := (A j).image ed
    Set.PairwiseDisjoint (↑G : Set F) P →
    (∀ j∈G,∀ l∈L j,∀ m∈L j,l≠m → (l∩m).card=1) →
    (∀ j∈G,∀ c,((P j).filter (fun v => col v=c)).card=d) →
    (∀ j∈G,∀ v∈P j,∀ w∈P j,col v≠col w → ∃ l,l∈L j ∧ v∈l ∧ w∈l) →
    ∃ S : Finset F,f∈S ∧ rankLoad q S=(∑ j∈G,q j)+q f ∧
      (∀ c,c≠c₀ → Set.InjOn (s c) (↑S : Set F)) ∧
      Set.InjOn (s c₀) (↑(S.erase f) : Set F) ∧
      (∀ a∈S,a≠f → ω≠some (s c₀ a)) := by
  classical
  dsimp only
  intro hDP hInter hPt hPair
  let ed (a : F) := (Finset.univ : Finset C).image (fun c => s c a)
  let P (j : F) := (A j).biUnion ed
  let L (j : F) := (A j).image ed
  have hin (c : C) (a : F) : s c a∈ed a := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hunique (a : F) (c : C) (v : W) (hv : v∈ed a) (hc : col v=c) : v=s c a := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    rw [hCol] at hc
    subst i
    rfl
  have hOther (j : F) (hj : j∈G) (c : C) (v : W) :
      ∃ w,w∈P j ∧ col w=c ∧ w≠v := by
    let T := (P j).filter (fun w => col w=c)
    have hT : 1<T.card := by
      change 1<((P j).filter _).card
      rw [hPt j hj c]
      omega
    obtain ⟨u,hu,w,hw,huw⟩ := Finset.one_lt_card.mp hT
    by_cases h : u=v
    · have hh := Finset.mem_filter.mp hw
      exact ⟨w,hh.1,hh.2,fun he => huw (h.trans he.symm)⟩
    · have hh := Finset.mem_filter.mp hu
      exact ⟨u,hh.1,hh.2,h⟩
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1<(Finset.univ : Finset C).card by
    rw [Finset.card_univ]; omega)
  have hc : ∃ i : C,i≠c₀ := by
    by_cases h : i=c₀
    · exact ⟨j,fun hh => hij (h.trans hh.symm)⟩
    · exact ⟨i,h⟩
  obtain ⟨i,hi⟩ := hc
  obtain ⟨w,hw,hwi,hwne⟩ := hOther g hg i (s i f)
  have hV : s c₀ f∈P g := Finset.mem_biUnion.mpr ⟨f,hf,hin _ _⟩
  obtain ⟨l,hl,hvf,hwl⟩ := hPair g hg _ hV _ hw (by simpa only [hCol,hwi] using hi.symm)
  obtain ⟨f',hf',hl'⟩ := Finset.mem_image.mp hl
  change ed f'=l at hl'
  have hs : s c₀ f'=s c₀ f := (hunique f' c₀ _ (by rw [hl']; exact hvf) (hCol _ _)).symm
  have hneLine : ed f≠ed f' := by
    intro hh
    have hwa : w∈ed f := (hh.trans hl').symm ▸ hwl
    exact hwne (hunique f i w hwa hwi)
  have hff : f≠f' := fun h => hneLine (congrArg ed h)
  have hSplit (c : C) (hc : c≠c₀) : s c f≠s c f' := by
    intro hh
    have hcard := hInter g hg _ (Finset.mem_image_of_mem _ hf) _ (Finset.mem_image_of_mem _ hf') hneLine
    have h1 : s c f∈ed f∩ed f' := Finset.mem_inter.mpr ⟨hin _ _,hh ▸ hin c f'⟩
    have h2 : s c₀ f∈ed f∩ed f' := Finset.mem_inter.mpr ⟨hin _ _,hs ▸ hin c₀ f'⟩
    have h := Finset.card_le_one.mp (le_of_eq hcard) _ h1 _ h2
    exact hc (by simpa only [hCol] using congrArg col h)
  have hPick (j : F) (hj : j∈G) : ∃ a∈A j,ω≠some (s c₀ a) := by
    cases h : ω with
    | none =>
      obtain ⟨w,hw,_,_⟩ := hOther j hj c₀ (s c₀ f)
      obtain ⟨a,ha,_⟩ := Finset.mem_biUnion.mp hw
      exact ⟨a,ha,by simp⟩
    | some v =>
      obtain ⟨w,hw,hc,hn⟩ := hOther j hj c₀ v
      obtain ⟨a,ha,hw'⟩ := Finset.mem_biUnion.mp hw
      have ha' := hunique a c₀ w hw' hc
      exact ⟨a,ha,fun hh => hn (ha'.trans (Option.some.inj hh).symm)⟩
  choose rep hrep havoid using hPick
  let T (j : F) : Finset F := if hj : j∈G then (if j=g then {f'} else {rep j hj}) else ∅
  have hSub (j : F) (hj : j∈G) : T j⊆A j := by
    by_cases hh : j=g
    · subst j
      simpa only [T,dif_pos hg,if_true,Finset.singleton_subset_iff] using hf'
    · simpa only [T,dif_pos hj,if_neg hh,Finset.singleton_subset_iff] using hrep j hj
  have h1 (j : F) (hj : j∈G) : (T j).card=1 := by
    by_cases hh : j=g
    · subst j
      change (T g).card=1
      rw [show T g={f'} by simp only [T,dif_pos hg,if_true],Finset.card_singleton]
    · rw [show T j={rep j hj} by simp only [T,dif_pos hj,if_neg hh],Finset.card_singleton]
  let U := G.biUnion T
  have hU : f∉U := by
    intro hfU
    obtain ⟨j,hj,hfj⟩ := Finset.mem_biUnion.mp hfU
    by_cases h : j=g
    · subst j
      exact hff (by simpa [T,hg] using hfj)
    · exact Finset.disjoint_left.mp (hDis hg hj (Ne.symm h)) hf (hSub j hj hfj)
  have hSep (i : F) (hi : i∈G) (j : F) (hj : j∈G) (h : i≠j)
      (a : F) (ha : a∈A i) (b : F) (hb : b∈A j) (c : C) : s c a≠s c b := by
    intro he
    apply Finset.disjoint_left.mp (hDP hi hj h)
      (Finset.mem_biUnion.mpr ⟨a,ha,hin c a⟩)
    exact he ▸ Finset.mem_biUnion.mpr ⟨b,hb,hin c b⟩
  have hUinj (c : C) : Set.InjOn (s c) (↑U : Set F) := by
    intro a ha b hb he
    obtain ⟨i,hi,hai⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j,hj,hbj⟩ := Finset.mem_biUnion.mp hb
    by_cases hh : i=j
    · subst j
      exact Finset.card_le_one.mp (le_of_eq (h1 i hi)) _ hai _ hbj
    · exact False.elim (hSep i hi j hj hh a (hSub i hi hai) b (hSub j hj hbj) c he)
  have hFsep (c : C) (hc : c≠c₀) (a : F) (ha : a∈U) : s c f≠s c a := by
    obtain ⟨j,hj,haj⟩ := Finset.mem_biUnion.mp ha
    by_cases h : j=g
    · subst j
      have hh : a=f' := by simpa [T,hg] using haj
      subst a
      exact hSplit c hc
    · exact hSep g hg j hj (Ne.symm h) f hf a (hSub j hj haj) c
  refine ⟨insert f U,Finset.mem_insert_self _ _,?_,?_,?_,?_⟩
  · unfold rankLoad
    rw [Finset.sum_insert hU,Finset.sum_biUnion (fun i hi j hj h =>
      (hDis hi hj h).mono (hSub i hi) (hSub j hj)),add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    calc
      _ = ∑ a∈T j,q j := Finset.sum_congr rfl (fun a ha => hConst j hj a (hSub j hj ha))
      _ = _ := by simp [h1 j hj]
  · intro c hc a ha b hb he
    rcases Finset.mem_insert.mp ha with haf|ha' <;> rcases Finset.mem_insert.mp hb with hbf|hb'
    · exact haf.trans hbf.symm
    · exact (hFsep c hc _ hb' (haf ▸ he)).elim
    · exact (hFsep c hc _ ha' (hbf ▸ he.symm)).elim
    · exact hUinj c ha' hb' he
  · rw [Finset.erase_insert hU]
    exact hUinj c₀
  · intro a ha hne
    obtain ⟨j,hj,haj⟩ := Finset.mem_biUnion.mp ((Finset.mem_insert.mp ha).resolve_left hne)
    by_cases h : j=g
    · subst j
      have hh : a=f' := by simpa [T,hg] using haj
      subst a
      simpa only [hs] using hω
    · have hh : a=rep j hj := by simpa [T,hj,h] using haj
      subst a
      exact havoid j hj

#print axioms sparse_mixed_boosted_choice
end
end MatroidBounds
