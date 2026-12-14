import Suite.MatroidV10SparseSmallActual
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E I G : Type} [Fintype E] [Fintype I] [DecidableEq E] [DecidableEq G]

/-- In the literal manuscript's insertion budget the elementary selector
is unconditional for up to nineteen groups. -/
theorem sparse_nineteen_group_representatives
    (groups : Finset G) (A : G → Finset E) (dom : I → Finset E)
    (r : I → Finset E → ℕ) (neighbor : E → Finset E)
    (hSym : ∀ e f, e∈neighbor f ↔ f∈neighbor e)
    (h0 : ∀ i,r i ∅=0)
    (hm : ∀ i, ∀ ⦃S U⦄, S⊆U → r i S≤r i U)
    (hs : ∀ i S U,r i (S∪U)+r i (S∩U)≤r i S+r i U)
    (hc : ∀ i S,r i S≤S.card)
    (x : E → ℝ) (hx : ∀ e,0≤x e ∧ x e≤1)
    (hFeas : ∀ i F,F⊆dom i → rankLoad x F≤r i F)
    (k : ℝ) (hk : 10^10 ≤ k) (hG : groups.card≤19)
    (hD : ∀ e,rankLoad x (neighbor e)≤9*(k/1000))
    (hC : ∀ e,((Finset.univ.filter (fun i => e∈dom i)).card:ℝ)≤k/1000)
    (hDis : Set.PairwiseDisjoint (↑groups : Set G) A)
    (hMass : ∀ g∈groups, k-10*(k/1000)-4*k/5 ≤ rankLoad x (A g)) :
    ∃ S : Finset E, (∀ e∈S,∀ f∈S,e≠f → e∉neighbor f) ∧
      (∀ i,r i (S∩dom i)=(S∩dom i).card) ∧
      S⊆groups.biUnion A ∧ ∀ g∈groups,(S∩A g).card=1 := by
  have hk0 : 0≤k := by linarith
  apply sparse_small_actual_representatives groups A dom r neighbor hSym h0 hm hs hc x hx hFeas
    (9*(k/1000)) (k/1000) (by positivity) (by positivity) hD hC hDis
  intro g hg
  have hn : ((groups.card-1:ℕ):ℝ)≤18 := by exact_mod_cast (show groups.card-1≤18 by omega)
  have hMul := mul_le_mul_of_nonneg_left hn (show 0≤1+9*(k/1000)+k/1000 by positivity)
  have hGap : (1+9*(k/1000)+k/1000)*18 < k-10*(k/1000)-4*k/5 := by linarith
  exact hMul.trans_lt (hGap.trans_le (hMass g hg))

#print axioms sparse_nineteen_group_representatives
end
end MatroidBounds
