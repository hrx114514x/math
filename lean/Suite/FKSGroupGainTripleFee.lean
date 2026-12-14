import Suite.FKSGroupGainProfileBudget
import Suite.FKSGroupGainThreeTwoZero
import Suite.FKSGroupGain223Refined
import Suite.FKSRetainBudgetSortedSides

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
attribute [local instance] Classical.propDecidable
variable {V E C : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq C] [Fintype C]
variable {ed : E → Finset V} {label : E → C}

theorem gain_sum_filter_triple (u v w : E) (P : E → Prop) (f : E → ℕ)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w) :
    (∑ e∈gainSideByTest {u,v,w} P,f e)=
      (if P u then f u else 0)+(if P v then f v else 0)+(if P w then f w else 0) := by
  unfold gainSideByTest
  rw [Finset.sum_filter,nat_sum_three _ _ _ _ huv huw hvw]

/-- Pure restricted catalogue residuals on a side of size three,
including the actual six-live-leaf flag on the only negative list. -/
theorem RetainedStarCatalogue.gain_live_residual_triple_fee
    (B : RetainedStarCatalogue ed label) (keep : E → Prop) (t side : Finset E) (cover : E → E)
    (J : Finset {c // c∈B.stars})
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e)) (hSide : side⊆t)
    (h3 : side.card=3) (hRank : ∀ f∈side,2  ≤  (ed f).card)
    (hCov : ∀ j∈J,B.creditData.active t j.1  →  ∀ e,B.isLeaf e  →  label e=j.1  →  keep e  → 
      cover e∈side ∧ B.leaf e∈ed (cover e)) :
    let cost := B.gainLiveResidual keep t cover
    let R := ∑ j∈J,cost j
    let D := (∑ f∈side,rankPenalty (ed f).card)-R
    let six := ∃ j∈J,0<cost j ∧ (B.gainLiveLabels keep cover (fun _=>True) j).card=6
    R  ≤  1/5 ∧ -(289:ℝ)/127008  ≤  D ∧
      (D<1/400  →  (∀ f∈side,(ed f).card=2) ∨
        ((∃ g∈side,(ed g).card=3 ∧ ∀ f∈side,f≠g  →  (ed f).card=2) ∧ six)) := by
  classical
  dsimp only
  let cost := B.gainLiveResidual keep t cover
  let P := J.filter (fun j=>0<cost j)
  let N := fun j=>(B.gainLiveLabels keep cover (fun _=>True) j).card
  let M := fun j=>(B.gainLiveLabels keep cover (fun f=>(ed f).card<5) j).card
  let Q := fun j=>(B.gainLiveLabels keep cover (fun f=>(ed f).card=2) j).card
  let lo := gainSideByTest side (fun f=>(ed f).card<5)
  let tw := gainSideByTest side (fun f=>(ed f).card=2)
  let ot := gainSideByTest side (fun f=>(ed f).card≠2)
  obtain ⟨u,v,w,huv,huw,hvw,hV,hiK,hKJ⟩ := three_ranks_sorted side (fun e=>(ed e).card) h3
  let i := (ed u).card
  let k := (ed v).card
  let l := (ed w).card
  have hi : 2  ≤  i := hRank u (by simp [hV])
  have Hlo : (∑ f∈lo,(ed f).card)=lowTripleUnits i k l := by
    dsimp only [lo]
    rw [hV,gain_sum_filter_triple _ _ _ _ _ huv huw hvw]
    simp only [lowTripleUnits,lowPairUnits,i,k,l,Nat.lt_succ_iff]
  have Hot : (∑ f∈ot,(ed f).card)=tripleOtherUnits i k l := by
    dsimp only [ot]
    rw [hV,gain_sum_filter_triple _ _ _ _ _ huv huw hvw]
    by_cases HU : (ed u).card=2 <;> by_cases HV : (ed v).card=2 <;> by_cases HW : (ed w).card=2 <;> simp [tripleOtherUnits,pairOtherUnits,i,k,l,HU,HV,HW]
  have Htw : tw.card=pairTwoCount i k+(if l=2 then 1 else 0) := by
    have HE : (∑ _∈tw,(1:ℕ))=tw.card := by simp
    rw [← HE]
    dsimp only [tw]
    rw [hV,gain_sum_filter_triple _ _ _ _ _ huv huw hvw]
    by_cases HU : (ed u).card=2 <;> by_cases HV : (ed v).card=2 <;> by_cases HW : (ed w).card=2 <;> simp [pairTwoCount,i,k,l,HU,HV,HW]
  obtain ⟨HC,HL,HQ,HT⟩ := B.gain_actual_live_profile_budget keep t side cover J hli hSide hCov
  have Hpf (d : DecidablePred (fun j : {c // c∈B.stars}=>0<cost j)) :
      @Finset.filter _ (fun j=>0<cost j) d J=P := by
    ext j
    simp only [P,Finset.mem_filter]
  rw [Hpf _] at HC HL HQ HT
  have hPdata (j : {c // c∈B.stars}) (hj : j∈P) :=
    B.gainLiveResidual_profile keep t cover j (Finset.mem_filter.mp hj).2
  have HS : (∑ j∈P,cost j)=∑ j∈J,cost j := by
    unfold P
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun j _=>by
      by_cases H : 0<cost j
      · simp [H]
      · simp [H,le_antisymm (le_of_not_gt H) (B.gainLiveResidual_nonneg keep t cover j)])
  have HPen : (∑ f∈side,rankPenalty (ed f).card)=rankPenalty i+rankPenalty k+rankPenalty l := by
    rw [hV,real_sum_three _ _ _ _ huv huw hvw]
  have HFee := B.gainLiveResidual_forest_fee keep t side cover J hli hCov
  change (∑ j∈J,cost j)  ≤  _ at HFee
  rw [← HS,hV,real_sum_three _ _ _ _ huv huw hvw] at HFee
  have HMin (j : {c // c∈B.stars}) (hj : j∈P) : 4  ≤  N j ∧ 4  ≤  M j :=
    ⟨(hPdata j hj).1,(hPdata j hj).2.1⟩
  have HC' : (∑ j∈P,(M j-1))  ≤  lowTripleUnits i k l := by
    change (∑ j∈P,(M j-1))  ≤  ∑ f∈lo,(ed f).card at HC
    rwa [Hlo] at HC
  have Hcounts (j : {c // c∈B.stars}) (hj : j∈P) :
      M j  ≤  lowTripleUnits i k l ∧ Q j  ≤  2*(pairTwoCount i k + if l=2 then 1 else 0) ∧
      Q j  ≤  (pairTwoCount i k + if l=2 then 1 else 0)+1 ∧
      N j  ≤  Q j+tripleOtherUnits i k l := by
    have HL' := HL j hj
    have HQ' := HQ j hj
    change M j  ≤  ∑ f∈lo,(ed f).card at HL'
    change Q j  ≤  2*tw.card ∧ Q j  ≤  tw.card+1 ∧ N j  ≤  Q j+∑ f∈ot,(ed f).card at HQ'
    rw [Htw,Hot] at HQ'
    rw [Hlo] at HL'
    exact ⟨HL',HQ'⟩
  have hLow (H : l  ≤  4) (j : {c // c∈B.stars}) (hj : j∈P) : N j=M j := by
    apply HT _ j hj
    intro f hf
    rw [hV] at hf
    rcases (by simpa using hf : f=u∨f=v∨f=w) with rfl|rfl|rfl
    · exact hiK.trans (hKJ.trans H)
    · exact hKJ.trans H
    · exact H
  have hTwo (H : l=2) (f : E) (hf : f∈side) : (ed f).card=2 := by
    have Hr := hRank f hf
    rw [hV] at hf
    rcases (by simpa using hf : f=u∨f=v∨f=w) with rfl|rfl|rfl
    · change i=2; omega
    · change k=2; omega
    · exact H
  have h222 (H : l=2) : (∑ j∈P,cost j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact B.gain_live_residual_three_twos_zero keep t side cover j hli hSide h3.le (hTwo H)
      (hCov j (Finset.mem_filter.mp hj).1)
  have hFour (j : {c // c∈B.stars}) (hj : j∈P) (H : N j=4) : cost j  ≤  1/160 :=
    (hPdata j hj).2.2.1 H
  have hFive (j : {c // c∈B.stars}) (hj : j∈P) (H : 5  ≤  N j) : cost j  ≤  coverlistR (N j) (Q j) :=
    ((hPdata j hj).2.2.2 H).2
  have HTri := coverlist_triple_profile P N M Q cost i k l hi hiK hKJ
    HMin HC' HFee Hcounts hLow h222 hFour hFive
  dsimp only at HTri
  change ((∑ j∈J,cost j)  ≤  1/5) ∧ _
  rw [← HS,HPen]
  refine ⟨HTri.1,?_,?_⟩
  · by_cases HL' : 1/400  ≤  rankPenalty i+rankPenalty k+rankPenalty l-∑ j∈P,cost j
    · exact (by norm_num : -(289:ℝ)/127008  ≤  1/400).trans HL'
    rcases HTri.2.2.1 (lt_of_not_ge HL') with H|⟨H₂,H₂',H₃,_⟩
    · have Hi : i=2 := hTwo H u (by simp [hV])
      have Hk : k=2 := hTwo H v (by simp [hV])
      rw [h222 H,Hi,Hk,H]
      norm_num [rankPenalty,starSurcharge]
    · have hMX (j : {c // c∈B.stars}) (hj : j∈P) : 4  ≤  N j ∧ N j  ≤  6 := by
        have H := (Hcounts j hj).2.2.1
        have G := (Hcounts j hj).2.2.2
        norm_num [pairTwoCount,tripleOtherUnits,pairOtherUnits,H₂,H₂',H₃] at H G
        exact ⟨(HMin j hj).1,by omega⟩
      have hQ3 (j : {c // c∈B.stars}) (hj : j∈P) : Q j  ≤  3 := by
        simpa [pairTwoCount,H₂,H₂',H₃] using (Hcounts j hj).2.2.1
      have hNCap : (∑ j∈P,(N j-1))  ≤  7 := by
        have HX : (∑ j∈P,(N j-1))=(∑ j∈P,(M j-1)) :=
          Finset.sum_congr rfl (fun j hj=>by rw [hLow (H₃ ▸ (by decide : 3  ≤  4)) j hj])
        rw [HX]
        simpa [lowTripleUnits,lowPairUnits,H₂,H₂',H₃] using HC'
      have HR := (gain_coverlist_223_costs_refined P N Q cost hMX hQ3
        (by exact_mod_cast hNCap) hFour hFive).1
      rw [H₂,H₂',H₃]
      norm_num [rankPenalty,starSurcharge]
      linarith only [HR]
  · intro H
    rcases HTri.2.2.1 H with H₂|⟨Hi₂,Hk₂,Hl₃,j,hj,hJN⟩
    · exact Or.inl (hTwo H₂)
    · refine Or.inr ⟨⟨w,by simp [hV],Hl₃,?_⟩,⟨j,(Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2,hJN⟩⟩
      intro f hf hfw
      rw [hV] at hf
      rcases (by simpa using hf : f=u∨f=v∨f=w) with rfl|rfl|rfl
      · exact Hi₂
      · exact Hk₂
      · exact (hfw rfl).elim

#print axioms RetainedStarCatalogue.gain_live_residual_triple_fee
end
end FKS
