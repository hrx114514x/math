import Suite.FKSGroupGainProfileBudget

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
attribute [local instance] Classical.propDecidable
variable {V E C : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq C] [Fintype C]
variable {ed : E → Finset V} {label : E → C}

theorem gain_sum_filter_pair {A M : Type} [DecidableEq A] [AddCommMonoid M]
    (u v : A) (h : u≠v) (P : A → Prop) (f : A → M) :
    (∑ e∈({u,v}:Finset A).filter P,f e)=(if P u then f u else 0)+(if P v then f v else 0) := by
  classical
  rw [Finset.sum_filter,Finset.sum_insert (by simpa using h),Finset.sum_singleton]

/-- Actual clipped residual on a two-vertex covering side obeys the
original 1/24 charge budget, not just the coarse forest rate. -/
theorem RetainedStarCatalogue.gain_live_residual_pair_fee
    (B : RetainedStarCatalogue ed label) (keep : E → Prop) (t side : Finset E) (cover : E → E)
    (J : Finset {c // c∈B.stars})
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e)) (hSide : side⊆t)
    (h2 : side.card=2) (hRank : ∀ f∈side,2 ≤ (ed f).card)
    (hCov : ∀ j∈J,B.creditData.active t j.1 → ∀ e,B.isLeaf e → label e=j.1 → keep e → 
      cover e∈side ∧ B.leaf e∈ed (cover e)) :
    (∑ j∈J,B.gainLiveResidual keep t cover j) ≤ 1/24 := by
  classical
  let cost := B.gainLiveResidual keep t cover
  let P := J.filter (fun j=>0<cost j)
  let N := fun j=>(B.gainLiveLabels keep cover (fun _=>True) j).card
  let M := fun j=>(B.gainLiveLabels keep cover (fun f=>(ed f).card<5) j).card
  let Q := fun j=>(B.gainLiveLabels keep cover (fun f=>(ed f).card=2) j).card
  let lo := gainSideByTest side (fun f=>(ed f).card<5)
  let tw := gainSideByTest side (fun f=>(ed f).card=2)
  let ot := gainSideByTest side (fun f=>(ed f).card≠2)
  obtain ⟨u,v,huv,hV⟩ := Finset.card_eq_two.mp h2
  let i := (ed u).card
  let k := (ed v).card
  have hi : 2 ≤ i := hRank u (by simp [hV])
  have hk : 2 ≤ k := hRank v (by simp [hV])
  have Hlo : (∑ f∈lo,(ed f).card)=lowPairUnits i k := by
    dsimp only [lo,gainSideByTest]
    rw [hV,gain_sum_filter_pair _ _ huv]
    simp only [lowPairUnits,i,k,Nat.lt_succ_iff]
  have Hot : (∑ f∈ot,(ed f).card)=pairOtherUnits i k := by
    dsimp only [ot,gainSideByTest]
    rw [hV,gain_sum_filter_pair _ _ huv]
    by_cases HU : (ed u).card=2 <;> by_cases HV : (ed v).card=2 <;> simp [pairOtherUnits,i,k,HU,HV]
  have Htw : tw.card=pairTwoCount i k := by
    have HE : (∑ _∈tw,(1:ℕ))=tw.card := by simp
    rw [← HE]
    dsimp only [tw,gainSideByTest]
    rw [hV,gain_sum_filter_pair _ _ huv]
    by_cases HU : (ed u).card=2 <;> by_cases HV : (ed v).card=2 <;> simp [pairTwoCount,i,k,HU,HV]
  obtain ⟨HC,HL,HQ,HT⟩ := B.gain_actual_live_profile_budget keep t side cover J hli hSide hCov
  have Hpf (d : DecidablePred (fun j : {c // c∈B.stars}=>0<cost j)) :
      @Finset.filter _ (fun j=>0<cost j) d J=P := by
    ext j
    simp only [P,Finset.mem_filter]
  rw [Hpf _] at HC HL HQ HT
  have hprof (j : {c // c∈B.stars}) (hj : j∈P) :=
    B.gainLiveResidual_profile keep t cover j (Finset.mem_filter.mp hj).2
  have HS : (∑ j∈P,cost j)=∑ j∈J,cost j := by
    unfold P
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun j _=>by
      by_cases H : 0<cost j
      · simp [H]
      · simp [H,le_antisymm (le_of_not_gt H) (B.gainLiveResidual_nonneg keep t cover j)])
  change (∑ j∈J,cost j) ≤ 1/24
  rw [← HS]
  change (∑ j∈P,(M j-1)) ≤ ∑ f∈lo,(ed f).card at HC
  rw [Hlo] at HC
  apply coverlist_pair_profile P N M Q cost i k hi hk
    (fun j hj=>⟨(hprof j hj).1,(hprof j hj).2.1⟩) (fun j hj=>(Finset.mem_filter.mp hj).2) HC
    ?_ ?_ (fun j hj H=>(hprof j hj).2.2.1 H) (fun j hj H=>(hprof j hj).2.2.2 H)
  · intro j hj
    have HL' := HL j hj
    have HQ' := HQ j hj
    change M j ≤ ∑ f∈lo,(ed f).card at HL'
    change Q j ≤ 2*tw.card ∧ Q j ≤ tw.card+1 ∧ N j ≤ Q j+∑ f∈ot,(ed f).card at HQ'
    rw [Hlo] at HL'
    rw [Htw,Hot] at HQ'
    exact ⟨HL',HQ'⟩
  · intro hk' j hj
    apply HT _ j hj
    intro f hf
    rw [hV] at hf
    rcases (by simpa using hf : f=u∨f=v) with rfl|rfl
    · exact hk'.1
    · exact hk'.2

#print axioms RetainedStarCatalogue.gain_live_residual_pair_fee
end
end FKS
