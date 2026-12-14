import Suite.MatroidV10SparseRepresentativeCover

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E I J : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq J]

/-- Exact interface to the two topological theorems cited in exact_sparse
    Lemma 1. No connectivity axiom is declared. A future formalization of
    those theorems can discharge hTopConnectivity and hTopHall without
    revisiting the real weights, graph neighborhoods, or rank counting. -/
theorem sparse_representatives_from_topological_connectivity
    (family : J → Finset E) (groups : Finset J)
    (hDis : Set.PairwiseDisjoint (↑groups : Set J) family)
    (neighbors : E → Finset E) (dom : I → Finset E) (r : I → Finset E → ℕ)
    (hm : ∀ i, ∀ ⦃S U⦄, S⊆U → r i S≤r i U)
    (hs : ∀ i S U,r i (S∪U)+r i (S∩U)≤r i S+r i U)
    (hc : ∀ i S,r i S≤S.card)
    (x : E → ℝ) (hx : ∀ e,0≤x e ∧ x e≤1)
    (hFeas : ∀ i F,F⊆dom i → rankLoad x F≤r i F)
    (D c : ℝ) (hD0 : 0≤D) (hc0 : 0≤c)
    (hD : ∀ e,rankLoad x (neighbors e)≤D)
    (hC : ∀ e,((Finset.univ.filter (fun i => e∈dom i)).card:ℝ)≤c)
    (hMass : ∀ j∈groups,2*(1+D+c)≤rankLoad x (family j))
    (frugal : Finset E → Finset E → ℕ → Prop)
    (connectivityAtLeast : Finset E → ℕ → Prop)
    (hSequence : ∀ A T n, frugal A T n →
      n+n≤T.card ∧ ∀ e∈A,e∈T ∨ (∃ f∈T,e∈neighbors f) ∨
        (∃ i,e∈dom i ∧ e∈actualRankClosure (r i) (T∩dom i)))
    (hTopConnectivity : ∀ A m,
      (∀ T n,frugal A T n → m+n≤T.card) → connectivityAtLeast A m)
    (valid : Finset E → Prop)
    (hTopHall : (∀ L⊆groups,connectivityAtLeast (L.biUnion family) L.card) →
      ∃ S : Finset E,valid S ∧ ∀ j∈groups, (S∩family j).card=1) :
    ∃ S : Finset E,valid S ∧ ∀ j∈groups,(S∩family j).card=1 := by
  classical
  apply hTopHall
  intro L hL
  apply hTopConnectivity
  intro T n hn
  obtain ⟨h2n,hDom⟩ := hSequence (L.biUnion family) T n hn
  have hCover := sparse_weighted_representative_domination (L.biUnion family) T neighbors dom r
    hm hs hc x hx hFeas D c (fun e _ => hD e) (fun e _ => hC e) hDom
  have hBody : rankLoad x (L.biUnion family)≥2*(1+D+c)*(L.card:ℝ) := by
    unfold rankLoad
    rw [Finset.sum_biUnion (fun a ha b hb hn => hDis (hL ha) (hL hb) hn)]
    have h := Finset.sum_le_sum (s := L) (fun j hj => hMass j (hL hj))
    simp only [Finset.sum_const,nsmul_eq_mul] at h
    simpa only [rankLoad,mul_comm] using h
  have hL' : 2*(L.card:ℝ)≤(T.card:ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0<1+D+c by linarith only [hD0,hc0])
    nlinarith only [hBody,hCover]
  have hLNat : 2*L.card≤T.card := by exact_mod_cast hL'
  omega

#print axioms sparse_representatives_from_topological_connectivity
end
end MatroidBounds
