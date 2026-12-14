import Suite.PrattResumeTrieDecorations
import Suite.PrattResumeTrieCardinality

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1600000

def prattForestLabels : PrattLabelledForest→Finset ℕ
  | .empty => ∅
  | .branch m a b => insert m (prattForestLabels a ∪ prattForestLabels b)

private theorem forest_weight_nonneg (w : ℕ→ℝ) (F : PrattLabelledForest)
    (h : ∀ m∈prattForestLabels F,0≤w m) : 0≤prattForestWeight w F := by
  induction F with
  | empty => simp [prattForestWeight]
  | branch m a b ha hb =>
    simp only [prattForestWeight]
    refine mul_nonneg (mul_nonneg (h m (by simp [prattForestLabels])) (ha ?_)) (hb ?_)
    · exact fun m hm=>h m (by simp [prattForestLabels,hm])
    · exact fun m hm=>h m (by simp [prattForestLabels,hm])

private theorem forest_rootWords_nonempty (F : PrattLabelledForest) : F.rootWords.Nonempty := by
  induction F with
  | empty => exact ⟨[],by simp [PrattLabelledForest.rootWords]⟩
  | branch m a b ha hb =>
    rw [PrattLabelledForest.rootWords,if_neg (by simp)]
    by_cases H : a=.empty
    · exact ⟨[m],by simp [PrattLabelledForest.leafWords,H]⟩
    · rw [PrattLabelledForest.rootWords,if_neg H] at ha
      obtain ⟨w,hw⟩:=ha
      exact ⟨m::w,by simp [PrattLabelledForest.leafWords,H,hw]⟩

/-- Each unique edge is charged once in a trie. The product of all leaf
    weights can only decrease when a shared edge is traversed more than
    once, because each actual harmonic edge weight is at most one. -/
theorem pratt_trie_repeated_edges_weight (w : ℕ→ℝ) (F : PrattLabelledForest)
    (hF : F.labelDistinct) (hW : ∀ m∈prattForestLabels F,0≤w m ∧ w m≤1) :
    ∏ l∈F.rootWords,(l.map w).prod ≤ prattForestWeight w F := by
  classical
  induction F with
  | empty => simp [PrattLabelledForest.rootWords,prattForestWeight]
  | branch m a b ha hb =>
    obtain ⟨hm,hA,hB⟩ := hF
    have hA' (n : ℕ) (hn : n∈prattForestLabels a) := hW n (by simp [prattForestLabels,hn])
    have hB' (n : ℕ) (hn : n∈prattForestLabels b) := hW n (by simp [prattForestLabels,hn])
    have hm' := hW m (by simp [prattForestLabels])
    have HD : Disjoint (a.rootWords.image (List.cons m)) b.leafWords := by
      apply Finset.disjoint_left.mpr
      intro u hu H
      obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hu
      obtain ⟨k,hk,z,he⟩:=b.leaf_head_mem (m::r) H
      exact hm ((List.cons.inj he).1.symm ▸ hk)
    have HX : (if a=.empty then ({[m]} : Finset (List ℕ)) else a.leafWords.image (List.cons m)) =
        a.rootWords.image (List.cons m) := by unfold PrattLabelledForest.rootWords; split <;> simp
    have HB : (∏ l∈b.leafWords,(l.map w).prod)≤prattForestWeight w b := by
      by_cases H : b=.empty
      · simp [H,PrattLabelledForest.leafWords,prattForestWeight]
      · exact (by
          have HH := hb hB hB'
          rwa [PrattLabelledForest.rootWords,if_neg H] at HH)
    have Hchild := ha hA hA'
    have hC : 1≤a.rootWords.card := Finset.card_pos.mpr (forest_rootWords_nonempty a)
    have HP : w m^a.rootWords.card≤w m := by
      simpa only [pow_one] using pow_le_pow_of_le_one hm'.1 hm'.2 hC
    have Hleaf (F' : PrattLabelledForest) :
        ∀ l∈F'.rootWords,∀ m∈l,m∈prattForestLabels F' := by
      intro l hl
      induction F' generalizing l with
      | empty => simp [PrattLabelledForest.rootWords] at hl; subst l; simp
      | branch m a b ha hb =>
        simp only [PrattLabelledForest.rootWords,PrattLabelledForest.branch.injEq,reduceCtorEq,ite_false,
          PrattLabelledForest.leafWords,Finset.mem_union] at hl
        obtain H|H:=hl
        · by_cases E : a=.empty
          · simp only [if_pos E,Finset.mem_singleton] at H
            subst l
            simp [prattForestLabels]
          · rw [if_neg E] at H
            obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp H
            intro u hu
            obtain rfl|hu:=List.mem_cons.mp hu
            · simp [prattForestLabels]
            · have H' := ha z (by simp [PrattLabelledForest.rootWords,E,hz]) u hu
              simp [prattForestLabels,H']
        · have hn : b≠.empty := by intro E; simp [E,PrattLabelledForest.leafWords] at H
          intro u hu
          have H' := hb l (by simp [PrattLabelledForest.rootWords,hn,H]) u hu
          simp [prattForestLabels,H']
    have Hprod_nonneg (F' : PrattLabelledForest) (h : ∀ m∈prattForestLabels F',0≤w m) :
        0≤∏ l∈F'.rootWords,(l.map w).prod := by
      apply Finset.prod_nonneg
      intro l hl
      have H : ∀ m∈l,0≤w m := fun m hm=>h m (Hleaf F' l hl m hm)
      clear hl
      induction l with
      | nil => simp
      | cons m z ih =>
        exact mul_nonneg (H m (by simp)) (ih (fun n hn=>H n (List.mem_cons_of_mem _ hn)))
    have hBnon : 0≤∏ l∈b.leafWords,(l.map w).prod := by
      by_cases E : b=.empty
      · simp [E,PrattLabelledForest.leafWords]
      · have H := Hprod_nonneg b (fun u hu=>(hB' u hu).1)
        rwa [PrattLabelledForest.rootWords,if_neg E] at H
    simp only [PrattLabelledForest.rootWords,PrattLabelledForest.branch.injEq,reduceCtorEq,ite_false,
      PrattLabelledForest.leafWords,HX]
    change (∏ x∈a.rootWords.image (List.cons m) ∪ b.leafWords,(x.map w).prod) ≤ _
    rw [Finset.prod_union HD,Finset.prod_image (fun _ _ _ _ h=>(List.cons.inj h).2)]
    simp only [List.map_cons,List.prod_cons,Finset.prod_mul_distrib,Finset.prod_const,prattForestWeight]
    exact mul_le_mul (mul_le_mul HP Hchild (Hprod_nonneg a (fun u hu=>(hA' u hu).1)) hm'.1)
      HB hBnon (mul_nonneg hm'.1 (forest_weight_nonneg w a (fun u hu=>(hA' u hu).1)))

#print axioms pratt_trie_repeated_edges_weight
end
end Pratt
