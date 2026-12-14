import Suite.PrattResumeTrieRepeatedWeights
import Suite.PrattResumeOrderedLeaves

namespace Pratt
open scoped BigOperators
noncomputable section

theorem pratt_finite_list_permutation_count {X : Type*} [DecidableEq X]
    (W : Finset X) (D : Finset (List X)) (k : ℕ) (hW : W.card=k)
    (hL : ∀ l∈D,l.length=k) (hN : ∀ l∈D,l.Nodup)
    (hSub : ∀ l∈D,∀ x∈l,x∈W) : D.card≤k.factorial := by
  classical
  let e := Finset.equivFinOfCardEq hW
  let f (l : {l // l∈D}) (i : Fin k) : Fin k :=
    e ⟨l.val[i.val]'(by rw [hL _ l.prop]; exact i.isLt),
      hSub _ l.prop _ (List.getElem_mem _)⟩
  have hf (l : {l // l∈D}) : Function.Injective (f l) := by
    intro i j H
    have E := congrArg Subtype.val (e.injective H)
    exact Fin.ext ((List.Nodup.getElem_inj_iff (hN _ l.prop)).mp E)
  let F (l : {l // l∈D}) : Equiv.Perm (Fin k) :=
    Equiv.ofBijective (f l) ⟨hf l,Finite.surjective_of_injective (hf l)⟩
  have H : Function.Injective F := by
    intro a b E
    apply Subtype.ext
    apply List.ext_getElem ((hL _ a.prop).trans (hL _ b.prop).symm)
    intro i ha hb
    let I : Fin k := ⟨i,(hL _ a.prop) ▸ ha⟩
    exact congrArg Subtype.val (e.injective (congrArg (fun P : Equiv.Perm (Fin k)=>P I) E))
  have HH := Nat.card_le_card_of_injective F H
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_perm,Fintype.card_fin] using HH

/-- A trie decoration has at most k! ordered tuple descriptions.
    Summing those fibers charges its unique-edge harmonic weight once,
    times the exact k! permutation bound. -/
theorem pratt_trie_ordered_weight_fibers (D : Finset (List (List ℕ))) (T : Finset PrattLabelledForest)
    (C : List (List ℕ)→PrattLabelledForest) (w : ℕ→ℝ) (k : ℕ)
    (hC : ∀ l∈D,C l∈T)
    (hL : ∀ l∈D,l.length=k)
    (hN : ∀ l∈D,l.Nodup)
    (hW : ∀ l∈D,l.toFinset=(C l).rootWords)
    (hCard : ∀ F∈T,F.rootWords.card=k)
    (hWF : ∀ F∈T,0≤prattForestWeight w F)
    (hBound : ∀ l∈D,(l.map (fun z=>(z.map w).prod)).prod≤prattForestWeight w (C l)) :
    ∑ l∈D,(l.map (fun z=>(z.map w).prod)).prod ≤
      (k.factorial:ℝ)*(∑ F∈T,prattForestWeight w F) := by
  classical
  let v (l : List (List ℕ)) := (l.map (fun z=>(z.map w).prod)).prod
  rw [←Finset.sum_fiberwise_of_maps_to (fun l hl=>hC l hl) v,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro F hF
  let L := D.filter (fun l=>C l=F)
  have hCard' := pratt_finite_list_permutation_count F.rootWords L k (hCard _ hF)
    (fun l hl=>hL _ (Finset.mem_filter.mp hl).1)
    (fun l hl=>hN _ (Finset.mem_filter.mp hl).1)
    (fun l hl z hz=>by
      have HE := (Finset.mem_filter.mp hl).2
      rw [←HE,←hW _ (Finset.mem_filter.mp hl).1]
      exact List.mem_toFinset.mpr hz)
  change (∑ l∈L,v l)≤(k.factorial:ℝ)*prattForestWeight w F
  calc
    _ ≤ ∑ _l∈L,prattForestWeight w F := by
      apply Finset.sum_le_sum
      intro l hl
      have H := hBound _ (Finset.mem_filter.mp hl).1
      rwa [(Finset.mem_filter.mp hl).2] at H
    _ = (L.card:ℝ)*prattForestWeight w F := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard') (hWF _ hF)

#print axioms pratt_trie_ordered_weight_fibers
end
end Pratt
