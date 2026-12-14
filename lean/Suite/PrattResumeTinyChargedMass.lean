import Suite.PrattResumeTinyShapeAggregate
import Suite.PrattResumeTinyTrieFiber
import Suite.PrattResumeTinyTrieSizes

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000

private theorem pratt_decorated_labels {α : Type*} [DecidableEq α] (M : Finset ℕ)
    (G : α→Prop) [DecidablePred G] (next : ℕ→α→α) (d : PrattLabelledForest) (q : α)
    (hd : d∈prattDecoratedShape M G next d.shape q) :
    prattForestLabels d⊆M := by
  classical
  induction d generalizing q with
  | empty =>
    simp [prattForestLabels]
  | branch m a b ha hb =>
    simp only [PrattLabelledForest.shape,prattDecoratedShape,Finset.mem_biUnion,Finset.mem_image,
      Finset.mem_filter] at hd
    obtain ⟨x,hx,p,hp,E⟩:=hd
    obtain ⟨hxmt,hA,hB⟩:=PrattLabelledForest.branch.inj E
    subst x
    have H := Finset.mem_product.mp hp
    rw [hA,hB] at H
    intro k hk
    simp only [prattForestLabels,Finset.mem_insert,Finset.mem_union] at hk
    rcases hk with rfl|hk|hk
    · exact hx.1
    · exact ha _ H.1 hk
    · exact hb _ H.2 hk

/-- All ordered tuple descriptions of one size pay at most k! times
    the local shape aggregate, with repeated edges charged once. -/
theorem pratt_tiny_actual_tuple_harmonic_sum (Y : ℕ) (F τ : ℝ)
    (hF : 1≤F) (hτ : 0≤τ) (hτ₂ : τ≤2)
    (hY : 3904*Real.log 2≤Real.log (Y:ℝ)) (hYp : 0<Y)
    (I : Finset ℕ) (N n j k q : ℕ) (hI : ∀ i∈I,i ≤ N)
    (D : Finset (List (List ℕ))) (hq : q.Coprime (prattCutoffModulus Y))
    (hL : ∀ l∈D,l.length=k)
    (hN : ∀ l∈D,l.Nodup)
    (hW : ∀ l∈D,(prattBuildTrie n l.toFinset).rootWords=l.toFinset)
    (hShape : ∀ l∈D,
      (prattBuildTrie n l.toFinset).shape.nodes=j ∧ (prattBuildTrie n l.toFinset).shape.leaves=k)
    (hDec : ∀ l∈D,
      let P := prattCutoffModulus Y
      let B (i : ℕ) := if prattScale i≤F*Real.log (Y:ℝ) then prattMultiplierIndex i else ∅
      let d := prattBuildTrie n l.toFinset
      d∈prattDecoratedShape (I.biUnion B) (fun p=>p.Coprime P) (fun m a=>(m*a+1)%P)
        d.shape (q%P)) :
    ∑ l∈D,(l.map (fun z : List ℕ=>(z.map (fun m : ℕ=>τ/(m:ℝ))).prod)).prod ≤
      (k.factorial:ℝ)*((4:ℝ)^j*(prattTVConstant F)^j*((prattScale N/prattScale 0)^(1/4:ℝ))^(2*k)) := by
  classical
  let w (m : ℕ) := τ/(m:ℝ)
  let d (l : List (List ℕ)) := prattBuildTrie n l.toFinset
  let T := D.image d
  have hWF (t : PrattLabelledForest) : 0≤prattForestWeight w t := by
    induction t with
    | empty => simp [prattForestWeight]
    | branch m a b ha hb => exact mul_nonneg (mul_nonneg (div_nonneg hτ (by positivity)) ha) hb
  have Hdec (t : PrattLabelledForest) (ht : t∈T) :
      let P := prattCutoffModulus Y
      let B (i : ℕ) := if prattScale i≤F*Real.log (Y:ℝ) then prattMultiplierIndex i else ∅
      t∈prattDecoratedShape (I.biUnion B) (fun p=>p.Coprime P) (fun m a=>(m*a+1)%P)
        t.shape (q%P) := by
    obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp ht
    exact hDec l hl
  have hTW (t : PrattLabelledForest) (ht : t∈T) : t.rootWords.card=k := by
    obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp ht
    change (d l).rootWords.card=k
    rw [show (d l).rootWords=l.toFinset from hW l hl,List.toFinset_card_of_nodup (hN l hl),hL l hl]
  have hDom (l : List (List ℕ)) (hl : l∈D) :
      (l.map (fun z : List ℕ=>(z.map w).prod)).prod≤prattForestWeight w (d l) := by
    rw [←List.prod_toFinset _ (hN l hl),←hW l hl]
    apply pratt_trie_repeated_edges_weight w _ (pratt_canonical_trie_distinct _ _)
    intro m hm
    obtain ⟨i,hi,hi'⟩:=Finset.mem_biUnion.mp (pratt_decorated_labels _ _ _ _ _ (hDec l hl) hm)
    have hm₂ : 2≤m := by
      split at hi'
      · have Hm : (2:ℕ)^1≤2^(2^i:ℕ) :=
          pow_le_pow_right₀ (by decide) (Nat.one_le_iff_ne_zero.mpr (by positivity))
        rw [pow_one] at Hm
        exact Hm.trans (Finset.mem_Ico.mp hi').1
      · simp at hi'
    have HM : (2:ℝ)≤m := by exact_mod_cast hm₂
    exact ⟨div_nonneg hτ (by positivity),(div_le_one (by positivity)).mpr (hτ₂.trans HM)⟩
  have Hf := pratt_trie_ordered_weight_fibers D T d w k
    (fun l hl=>Finset.mem_image_of_mem _ hl) hL hN (fun l hl=>(hW l hl).symm) hTW
    (fun t _=>hWF t) hDom
  have HH := pratt_actual_fixed_size_forest_sum Y F τ hF hτ hτ₂ hY hYp I N j k q hI T hq
    (fun t ht=>by
      obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp ht
      exact hShape l hl) Hdec
  exact Hf.trans (mul_le_mul_of_nonneg_left HH (by positivity))

#print axioms pratt_tiny_actual_tuple_harmonic_sum
end
end Pratt
