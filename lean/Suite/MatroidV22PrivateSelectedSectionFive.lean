import Suite.MatroidV22PrivateWeightedOriginal

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E C : Type} [Fintype E] [Fintype C] [DecidableEq E] [DecidableEq C]

/-- Literal source §5: one large genuine equal-price clique for each
member of an optimal common independent set. -/
theorem private_exact_weighted_sufficient_condition
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (S : Finset E) (q : E → ℝ) (hq : ∀ a,0<q a)
    (hOpt : ∀ T, commonRankIndependent r T → rankLoad q T≤rankLoad q S)
    (A : {e : E // e∈S} → Finset E)
    (hDis : Set.PairwiseDisjoint (Set.univ : Set {e : E // e∈S}) A)
    (x : E → ℝ) (hx : ∀ e,0<x e) (hFeas : ∀ c T,rankLoad x T≤r c T)
    (hMeet : ∀ g a,a∈A g → ∀ b,b∈A g → a≠b → ∃ c,r c {a,b}≤1)
    (d : ℕ) (hd : 100000≤d) (hC : Fintype.card C=d+1)
    (hWLow : ∀ g,(d:ℝ)-1/100≤rankLoad x (A g))
    (hPrice : ∀ g e,e∈A g → q e=q g.val) :
    (∑ a : E,x a*q a)≤(d:ℝ)*rankLoad q S := by
  classical
  let T := {e : E // e∈S}
  have hSum : (∑ a : T,q a.val)=rankLoad q S := by
    unfold rankLoad
    have hh : (Finset.univ : Finset T)=S.subtype (fun e => e∈S) := by
      ext a
      constructor
      · intro _
        exact (@Finset.mem_subtype E (fun e => e∈S) _ S a).2 a.property
      · intro _
        exact Finset.mem_univ _
    rw [hh,Finset.sum_subtype_eq_sum_filter]
    simp [Finset.filter_eq_self.mpr (fun _ h => h)]
  rw [← hSum]
  exact private_section_five_literal r hr A hDis x hx hFeas hMeet d hd hC hWLow q
    (fun g : T => q g.val) hq (fun g => hq g.val) hPrice (fun U hU => (hOpt U hU).trans_eq hSum.symm)

#print axioms private_exact_weighted_sufficient_condition
end
end MatroidBounds
