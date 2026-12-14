import Suite.MatroidV10RankRealizer
import Suite.MatroidTightExceptionBudget
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V : Type} [DecidableEq E] [DecidableEq V]

/-- Stability repair in one contracted color: delete unit-capacity
classes outside an actual basis of their chosen representatives. -/
theorem sparse_stability_basis_class_deletions
    (r : Finset E → ℕ) (h0 : r ∅=0)
    (hm : ∀ ⦃A B⦄,A⊆B → r A≤r B)
    (hs : ∀ A B,r (A∪B)+r (A∩B)≤r A+r B)
    (hStep : ∀ A e,r (insert e A)≤r A+1)
    (U : Finset V) (rep : V → E) (hInj : Set.InjOn rep (↑U : Set V))
    (cls : V → Finset E) (x : E → ℝ) (hx : ∀ e,0≤x e)
    (hUnit : ∀ v∈U,rankLoad x (cls v)≤1)
    (Δ : ℝ) (hRank : (U.card:ℝ)-Δ≤r (U.image rep)) :
    ∃ K⊆U, r (K.image rep)=(K.image rep).card ∧
      rankLoad x ((U\K).biUnion cls)≤Δ := by
  classical
  obtain ⟨B,hB,hInd,hBR⟩ := rank_achieved_by_independent_subset r h0 hm hs hStep (U.image rep)
  let K := U.filter (fun v => rep v∈B)
  have hK : K⊆U := Finset.filter_subset _ _
  have hI : K.image rep=B := by
    ext e
    constructor
    · intro he
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp hv).2
    · intro he
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hB he)
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,he⟩,rfl⟩
  have hCard : K.card=B.card := by
    rw [← hI,Finset.card_image_of_injOn (fun _ hv _ hw he => hInj (hK hv) (hK hw) he)]
  have hSub : (U\K).card=U.card-K.card := Finset.card_sdiff hK
  have hΔ : ((U\K).card:ℝ)≤Δ := by
    rw [hSub,Nat.cast_sub (Finset.card_le_card hK),hCard,← hInd,hBR]
    linarith only [hRank]
  refine ⟨K,hK,by rwa [hI],?_⟩
  have h := rank_load_biUnion_le x hx (U\K) cls
  refine h.trans ((Finset.sum_le_sum (fun v hv => hUnit v (Finset.mem_sdiff.mp hv).1)).trans ?_)
  simpa using hΔ

#print axioms sparse_stability_basis_class_deletions
end
end MatroidBounds
