import Suite.PrattResumeTrieCardinality

namespace Pratt
noncomputable section
set_option maxHeartbeats 1600000

def PrattLabelledForest.prefixWords : PrattLabelledForest→Finset (List ℕ)
  | .empty => ∅
  | .branch m a b => insert [m] (a.prefixWords.image (List.cons m)) ∪ b.prefixWords

theorem PrattLabelledForest.prefix_head_mem (F : PrattLabelledForest) (w : List ℕ)
    (hw : w∈F.prefixWords) :
    ∃ m∈F.headLabels,∃ z,w=m::z := by
  induction F with
  | empty => simp [PrattLabelledForest.prefixWords] at hw
  | branch m a b ha hb =>
    simp only [PrattLabelledForest.prefixWords,Finset.mem_union,Finset.mem_insert,Finset.mem_image] at hw
    rcases hw with (H|⟨z,hz,rfl⟩)|H
    · exact ⟨m,by simp [PrattLabelledForest.headLabels],[],H⟩
    · exact ⟨m,by simp [PrattLabelledForest.headLabels],z,rfl⟩
    · obtain ⟨k,hk,z,hz⟩:=hb H
      exact ⟨k,List.mem_cons_of_mem _ hk,z,hz⟩

theorem PrattLabelledForest.prefix_card (F : PrattLabelledForest) (hF : F.labelDistinct) :
    F.prefixWords.card=F.shape.nodes := by
  induction F with
  | empty => rfl
  | branch m a b ha hb =>
    obtain ⟨hfirst,hA,hB⟩:=hF
    have HD : Disjoint (insert [m] (a.prefixWords.image (List.cons m))) b.prefixWords := by
      apply Finset.disjoint_left.mpr
      intro w hw hb'
      obtain ⟨k,hk,z,hz⟩:=b.prefix_head_mem w hb'
      simp only [Finset.mem_insert,Finset.mem_image] at hw
      rcases hw with H|⟨t,ht,H⟩
      · rw [H] at hz
        exact hfirst ((List.cons.inj hz).1.symm ▸ hk)
      · rw [←H] at hz
        exact hfirst ((List.cons.inj hz).1.symm ▸ hk)
    have HN : [m]∉a.prefixWords.image (List.cons m) := by
      intro H
      obtain ⟨w,hw,E⟩:=Finset.mem_image.mp H
      have E' : w=[] := (List.cons.inj E).2
      obtain ⟨p,hp,z,hz⟩:=a.prefix_head_mem w hw
      simp [E'] at hz
    simp only [PrattLabelledForest.prefixWords,PrattLabelledForest.shape,PlaneForest.nodes]
    rw [Finset.card_union_of_disjoint HD,Finset.card_insert_of_not_mem HN,
      Finset.card_image_of_injOn (fun _ _ _ _ E=>(List.cons.inj E).2),ha hA,hb hB]
    omega

private theorem rootWords_nonempty (F : PrattLabelledForest) : F.rootWords.Nonempty := by
  induction F with
  | empty => exact ⟨[],by simp [PrattLabelledForest.rootWords]⟩
  | branch m a b ha hb =>
    rw [PrattLabelledForest.rootWords,if_neg (by simp)]
    by_cases H : a=.empty
    · exact ⟨[m],by simp [PrattLabelledForest.leafWords,H]⟩
    · rw [PrattLabelledForest.rootWords,if_neg H] at ha
      obtain ⟨w,hw⟩:=ha
      exact ⟨m::w,by simp [PrattLabelledForest.leafWords,H,hw]⟩

theorem PrattLabelledForest.prefix_words_exact (F : PrattLabelledForest) (p : List ℕ) :
    p∈F.prefixWords ↔ p≠[] ∧ ∃ w∈F.leafWords,p <+: w := by
  classical
  induction F generalizing p with
  | empty => simp [PrattLabelledForest.prefixWords,PrattLabelledForest.leafWords]
  | branch m a b ha hb =>
    simp only [PrattLabelledForest.prefixWords,PrattLabelledForest.leafWords,Finset.mem_union,Finset.mem_insert,Finset.mem_image]
    have HX : (if a=.empty then ({[m]} : Finset (List ℕ)) else a.leafWords.image (List.cons m)) =
        a.rootWords.image (List.cons m) := by unfold PrattLabelledForest.rootWords; split <;> simp
    simp only [HX,Finset.mem_image]
    constructor
    · rintro ((E|⟨r,hr,rfl⟩)|H)
      · subst p
        obtain ⟨w,hw⟩:=rootWords_nonempty a
        exact ⟨by simp,m::w,Or.inl ⟨w,hw,rfl⟩,⟨w,rfl⟩⟩
      · have hn : a≠.empty := by intro H; simp [H,PrattLabelledForest.prefixWords] at hr
        obtain ⟨_,w,hw,hpre⟩:=(ha r).mp hr
        have hw' : w∈a.rootWords := by simp [PrattLabelledForest.rootWords,hn,hw]
        obtain ⟨t,ht⟩:=hpre
        exact ⟨by simp,m::w,Or.inl ⟨w,hw',rfl⟩,⟨t,by simp [ht]⟩⟩
      · obtain ⟨h1,w,hw,Hp⟩ := (hb p).mp H
        exact ⟨h1,w,Or.inr hw,Hp⟩
    · rintro ⟨hn,w,(⟨r,hr,rfl⟩|H),hpre⟩
      · cases p with
        | nil => exact (hn rfl).elim
        | cons k p =>
          obtain ⟨t,ht⟩:=hpre
          have hp : p++t=r := (List.cons.inj ht).2
          have hk : k=m := (List.cons.inj ht).1
          subst k
          by_cases hp0 : p=[]
          · exact Or.inl (Or.inl (by rw [hp0]))
          · have hne : a≠.empty := by
              intro H
              simp [H,PrattLabelledForest.rootWords] at hr
              rw [hr] at hp
              have H := List.append_eq_nil_iff.mp hp
              exact hp0 H.1
            have hR : r∈a.leafWords := by simpa [PrattLabelledForest.rootWords,hne] using hr
            exact Or.inl (Or.inr ⟨p,(ha p).mpr ⟨hp0,r,hR,⟨t,hp⟩⟩,rfl⟩)
      · exact Or.inr ((hb p).mpr ⟨hn,w,H,hpre⟩)

#print axioms PrattLabelledForest.prefix_card
#print axioms PrattLabelledForest.prefix_words_exact
end
end Pratt
