import Suite.PrattResumeCanonicalTrie

namespace Pratt
noncomputable section
set_option maxHeartbeats 1600000

def PrattLabelledForest.headLabels : PrattLabelledForest→List ℕ
  | .empty => []
  | .branch m _ b => m::b.headLabels

def PrattLabelledForest.labelDistinct : PrattLabelledForest→Prop
  | .empty => True
  | .branch m a b => m∉b.headLabels ∧ a.labelDistinct ∧ b.labelDistinct

theorem PrattLabelledForest.leaf_head_mem (F : PrattLabelledForest) (w : List ℕ)
    (hw : w∈F.leafWords) :
    ∃ m∈F.headLabels,∃ z,w=m::z := by
  induction F with
  | empty => simp [PrattLabelledForest.leafWords] at hw
  | branch m a b ha hb =>
    simp only [PrattLabelledForest.leafWords,Finset.mem_union] at hw
    obtain H|H := hw
    · by_cases h : a=.empty
      · rw [if_pos h,Finset.mem_singleton] at H
        exact ⟨m,by simp [PrattLabelledForest.headLabels],[],H⟩
      · rw [if_neg h] at H
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp H
        exact ⟨m,by simp [PrattLabelledForest.headLabels],z,rfl⟩
    · obtain ⟨k,hk,z,hz⟩ := hb H
      exact ⟨k,List.mem_cons_of_mem _ hk,z,hz⟩

theorem PrattLabelledForest.shape_roots_zero_iff (F : PrattLabelledForest) :
    F.shape.roots=0 ↔ F=.empty := by
  cases F <;> simp [PrattLabelledForest.shape,PlaneForest.roots]

theorem PrattLabelledForest.leaf_count (F : PrattLabelledForest) (hF : F.labelDistinct) :
    F.leafWords.card=F.shape.leaves := by
  induction F with
  | empty => simp [PrattLabelledForest.leafWords, PrattLabelledForest.shape,PlaneForest.leaves]
  | branch m a b ha hb =>
    obtain ⟨hm,hA,hB⟩ := hF
    simp only [PrattLabelledForest.leafWords,PrattLabelledForest.shape,PlaneForest.leaves,
      PrattLabelledForest.shape_roots_zero_iff]
    have HD : Disjoint (if a=.empty then ({[m]} : Finset (List ℕ))
        else a.leafWords.image (List.cons m)) b.leafWords := by
      apply Finset.disjoint_left.mpr
      intro w hw hb'
      obtain ⟨k,hk,z,hz⟩ := b.leaf_head_mem w hb'
      have H : ∃ r,w=m::r := by
        by_cases E : a=.empty
        · rw [if_pos E,Finset.mem_singleton] at hw
          exact ⟨[],hw⟩
        · rw [if_neg E] at hw
          obtain ⟨r,hr,hh⟩ := Finset.mem_image.mp hw
          exact ⟨r,hh.symm⟩
      obtain ⟨r,hr⟩:=H
      rw [hr] at hz
      exact hm ((List.cons.inj hz).1.symm ▸ hk)
    rw [Finset.card_union_of_disjoint HD,hb hB]
    by_cases H : a=.empty
    · rw [if_pos H,if_pos H,Finset.card_singleton]
    · rw [if_neg H,if_neg H,Finset.card_image_of_injOn (fun _ _ _ _ E=>(List.cons.inj E).2),ha hA]

private theorem trie_fold_heads (F : ℕ→PrattLabelledForest) (N : List ℕ) :
    (prattTrieFold F N).headLabels=N := by
  induction N with
  | nil => rfl
  | cons m N ih => simp [prattTrieFold,PrattLabelledForest.headLabels,ih]

private theorem trie_fold_distinct (F : ℕ→PrattLabelledForest) (N : List ℕ)
    (hN : N.Nodup) (hF : ∀ m∈N,(F m).labelDistinct) :
    (prattTrieFold F N).labelDistinct := by
  induction N with
  | nil => trivial
  | cons m N ih =>
    obtain ⟨hm,hn⟩ := List.nodup_cons.mp hN
    exact ⟨by rw [trie_fold_heads]; exact hm,hF m (by simp),
      ih hn (fun s hs=>hF s (List.mem_cons_of_mem _ hs))⟩

theorem pratt_canonical_trie_distinct (n : ℕ) (W : Finset (List ℕ)) :
    (prattBuildTrie n W).labelDistinct := by
  induction n generalizing W with
  | zero => trivial
  | succ n ih =>
    exact trie_fold_distinct _ _ (Finset.sort_nodup _ _) (fun m _=>ih _)

theorem pratt_canonical_trie_exact_leaf_count (n : ℕ) (W : Finset (List ℕ))
    (hW : W.Nonempty) (h₀ : []∉W) (hL : ∀ w∈W,w.length≤n) (hP : prattPrefixFree W) :
    (prattBuildTrie n W).shape.leaves=W.card := by
  have E := pratt_build_trie_exact n W hW hL hP
  have hNe : prattBuildTrie n W≠.empty := by
    intro H
    rw [H] at E
    have Hm : ([] : List ℕ)∈(PrattLabelledForest.empty).rootWords := by
      simp [PrattLabelledForest.rootWords]
    exact h₀ (E ▸ Hm)
  rw [PrattLabelledForest.rootWords,if_neg hNe] at E
  exact ((prattBuildTrie n W).leaf_count (pratt_canonical_trie_distinct n W)).symm.trans (congrArg Finset.card E)

#print axioms pratt_canonical_trie_exact_leaf_count
end
end Pratt
