import Suite.FKSSamplingPriceCuts
import Suite.FKSGroupGraphSum

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def pollingComponentInterference (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (s t : Finset E)
    (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ t)) : ℝ :=
  ∑ v∈actualComponentVertices ed (priceHigh h τ s) (priceHigh h τ t) C,
    v.elim (fun e => lowInterference ed h τ t e.val) (fun f => lowInterference ed h τ s f.val)

theorem actual_component_interference_sum (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (s t : Finset E) :
    (∑ C∈listedMatchingComponents ed (priceHigh h τ s) (priceHigh h τ t),
      pollingComponentInterference ed h τ s t C) =
        (∑ e∈priceHigh h τ s,lowInterference ed h τ t e)+
        (∑ f∈priceHigh h τ t,lowInterference ed h τ s f) := by
  classical
  let a := priceHigh h τ s
  let b := priceHigh h τ t
  let F (v : ↥a ⊕ ↥b) : ℝ :=
    v.elim (fun e => lowInterference ed h τ t e.val) (fun f => lowInterference ed h τ s f.val)
  have H : (∑ C∈listedMatchingComponents ed a b,∑ v∈actualComponentVertices ed a b C,F v)=∑ v,F v := by
    unfold actualComponentVertices
    apply Finset.sum_fiberwise_of_maps_to
    intro v _
    exact Finset.mem_image_of_mem (linkComponentMk ed a b) (Finset.mem_univ v)
  change (∑ C∈listedMatchingComponents ed a b,∑ v∈actualComponentVertices ed a b C,F v)=_
  rw [H,Fintype.sum_sum_type]
  change (∑ e : ↥a,lowInterference ed h τ t e.val)+(∑ f : ↥b,lowInterference ed h τ s f.val)=_
  rw [← Finset.sum_subtype a (fun _ => Iff.rfl) (lowInterference ed h τ t),
    ← Finset.sum_subtype b (fun _ => Iff.rfl) (lowInterference ed h τ s)]

theorem polling_component_interference_nonneg (ed : E→Finset V) (h : E→ℝ) (τ : ℝ)
    (s t : Finset E) (hh : ∀ e,0≤h e)
    (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ t)) :
    0≤pollingComponentInterference ed h τ s t C := by
  apply Finset.sum_nonneg
  intro v _
  cases v <;> apply Finset.sum_nonneg <;> intro e _ <;> exact hh e

def actualDirtyComponents (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (Bad : Finset E→Prop) (s t : Finset E) :
    Finset (MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ t)) := open Classical in
  (listedMatchingComponents ed (priceHigh h τ s) (priceHigh h τ t)).filter
    (fun C => Bad s ∨ Bad t ∨ σ*τ < pollingComponentInterference ed h τ s t C)

theorem dirty_components_pointwise (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (Bad : Finset E→Prop) (s t : Finset E) (n : ℕ) (hs : s.card≤n) (ht : t.card≤n)
    (hh : ∀ e,0≤h e) (hτ : 0<τ) (hσ : 0<σ) :
    ((actualDirtyComponents ed h τ σ Bad s t).card:ℝ) ≤
      ((∑ e∈priceHigh h τ s,lowInterference ed h τ t e)+
        (∑ f∈priceHigh h τ t,lowInterference ed h τ s f))/(σ*τ) +
      (open Classical in if Bad s ∨ Bad t then 2*(n:ℝ) else 0) := by
  classical
  let a := priceHigh h τ s
  let b := priceHigh h τ t
  let T := listedMatchingComponents ed a b
  let D := actualDirtyComponents ed h τ σ Bad s t
  let cost := pollingComponentInterference ed h τ s t
  have hC : ∀ C,0≤cost C := polling_component_interference_nonneg ed h τ s t hh
  have hsub : D⊆T := Finset.filter_subset _ _
  have hTot := actual_component_interference_sum ed h τ s t
  change (∑ C∈T,cost C)=_ at hTot
  rw [← hTot]
  by_cases H : Bad s∨Bad t
  · rw [if_pos H]
    have hN : D.card≤2*n := by
      calc
        _ ≤ T.card := Finset.card_le_card hsub
        _ ≤ a.card+b.card := by
          have hQ := Finset.card_image_le (s:=(Finset.univ : Finset (↥a ⊕ ↥b))) (f:=linkComponentMk ed a b)
          simpa only [T,listedMatchingComponents,Finset.card_univ,Fintype.card_sum,Fintype.card_coe] using hQ
        _ ≤ s.card+t.card := Nat.add_le_add (Finset.card_le_card (Finset.filter_subset _ _))
          (Finset.card_le_card (Finset.filter_subset _ _))
        _ ≤ _ := by omega
    have HN : (D.card:ℝ)≤2*(n:ℝ) := by exact_mod_cast hN
    exact HN.trans (le_add_of_nonneg_left (div_nonneg (Finset.sum_nonneg (fun C _ => hC C)) (mul_pos hσ hτ).le))
  · rw [if_neg H,add_zero]
    have Hs : ¬Bad s := fun hs => H (Or.inl hs)
    have Ht : ¬Bad t := fun ht => H (Or.inr ht)
    have hEach (C : MatchingLinkComponent ed a b) (hC : C∈D) : σ*τ≤cost C := by
      have P := (Finset.mem_filter.mp hC).2
      exact ((P.resolve_left Hs).resolve_left Ht).le
    apply (le_div_iff₀ (mul_pos hσ hτ)).mpr
    have HH := Finset.sum_le_sum hEach
    rw [Finset.sum_const,nsmul_eq_mul] at HH
    exact HH.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun C _ _ => hC C))

#print axioms actual_component_interference_sum
#print axioms dirty_components_pointwise
end
end FKS
