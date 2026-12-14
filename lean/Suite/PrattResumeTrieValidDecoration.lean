import Suite.PrattResumeTrieDecorations

namespace Pratt
noncomputable section
set_option maxHeartbeats 900000
variable {α : Type*} [DecidableEq α]

def prattWordAdmissible (M : Finset ℕ) (G : α→Prop) (next : ℕ→α→α) :
    α→List ℕ→Prop
  | _,[] => True
  | q,m::w => m∈M ∧ G (next m q) ∧ prattWordAdmissible M G next (next m q) w

private theorem trie_rootWords_nonempty (F : PrattLabelledForest) : F.rootWords.Nonempty := by
  induction F with
  | empty => exact ⟨[],by simp [PrattLabelledForest.rootWords]⟩
  | branch m a b ha hb =>
    rw [PrattLabelledForest.rootWords,if_neg (by simp)]
    by_cases H : a=.empty
    · exact ⟨[m],by simp [PrattLabelledForest.leafWords,H]⟩
    · rw [PrattLabelledForest.rootWords,if_neg H] at ha
      obtain ⟨w,hw⟩:=ha
      exact ⟨m::w,by simp [PrattLabelledForest.leafWords,H,hw]⟩

/-- If every true root-to-leaf multiplier word satisfies the local test,
    the canonical labelled tree is among the actual decorations counted
    by the modular shape weight theorem. -/
theorem pratt_trie_valid_decoration (M : Finset ℕ) (G : α→Prop) [DecidablePred G]
    (next : ℕ→α→α) (F : PrattLabelledForest) (q : α)
    (hF : ∀ l∈F.rootWords,prattWordAdmissible M G next q l) :
    F∈prattDecoratedShape M G next F.shape q := by
  classical
  induction F generalizing q with
  | empty => simp [PrattLabelledForest.shape,prattDecoratedShape]
  | branch m a b ha hb =>
    have hChild (l : List ℕ) (hl : l∈a.rootWords) :
        prattWordAdmissible M G next q (m::l) := by
      apply hF
      rw [PrattLabelledForest.rootWords,if_neg (by simp)]
      by_cases H : a=.empty
      · have HH : l=[] := by simpa [H,PrattLabelledForest.rootWords] using hl
        simp [PrattLabelledForest.leafWords,H,HH]
      · rw [PrattLabelledForest.rootWords,if_neg H] at hl
        simp [PrattLabelledForest.leafWords,H,hl]
    obtain ⟨l,hl⟩:=trie_rootWords_nonempty a
    obtain ⟨hm,hG,_⟩:=hChild l hl
    have Ha := ha (next m q) (fun l hl=>(hChild l hl).2.2)
    have Hb : b∈prattDecoratedShape M G next b.shape q := by
      apply hb
      intro l hl
      by_cases H : b=.empty
      · have HL : l=[] := by simpa [H,PrattLabelledForest.rootWords] using hl
        simp [HL,prattWordAdmissible]
      · rw [PrattLabelledForest.rootWords,if_neg H] at hl
        apply hF
        rw [PrattLabelledForest.rootWords,if_neg (by simp)]
        simp [PrattLabelledForest.leafWords,hl]
    simp only [PrattLabelledForest.shape,prattDecoratedShape,Finset.mem_biUnion,Finset.mem_image,
      Finset.mem_product,Finset.mem_filter]
    exact ⟨m,⟨hm,hG⟩,(a,b),Finset.mem_product.mpr ⟨Ha,Hb⟩,rfl⟩

#print axioms pratt_trie_valid_decoration
end
end Pratt
