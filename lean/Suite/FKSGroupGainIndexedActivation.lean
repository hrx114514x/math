import Suite.FKSGroupGainActivationAllPay
import Suite.FKSGroupGainFiberDouble

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E J I : Type}
  [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq J] [Fintype J] [Fintype I]

/-- All activation elasticity costs are still bounded by 26 D′ if
payments depend on the full original outcome and only its high
matching is projected. -/
theorem gain_indexed_activation_all_pay
    (ed : E→Finset V) (H : Finset E) (sample : I→Finset E) (p : I→ℝ)
    (hp : ∀ i,0≤p i) (hq : Law ed (pushWeights sample p))
    (w : E→ℝ) (part clients avoid : J→Finset E) (center : J→V)
    (G : J→ℝ) (pay : J→I→ℝ)
    (hpart : Set.PairwiseDisjoint (Set.univ : Set J) part)
    (hClient : ∀ j,clients j⊆part j) (hAvoid : ∀ j,avoid j⊆part j)
    (hCH : ∀ j,clients j⊆H) (hAH : ∀ j,avoid j⊆H)
    (hCenter : ∀ j e,e∈clients j→center j∈ed e)
    (hw : ∀ e∈H,0≤w e ∧ w e≤marginal (pushWeights sample p) e)
    (hP : ∀ j,(∑ e∈clients j,w e)≤1)
    (hCenterCap : ∀ j,(∑ e∈gainCenterHigh ed H (center j),w e)≤2/3)
    (hP0 : ∀ j,1/39≤1/3-(∑ e∈avoid j,w e))
    (hG : ∀ j,G j≤(2/3)*(∑ e∈clients j,w e))
    (hPay : ∀ j i,0<p i→Disjoint (sample i) (gainCenterHigh ed H (center j)∪avoid j)→
      0≤pay j i ∧ G j≤(1/3-(∑ e∈avoid j,w e))*pay j i) :
    (∑ j,G j)≤
      (∑ i,p i*(∑ j,if Disjoint (sample i) (gainCenterHigh ed H (center j)∪avoid j) then pay j i else 0))+
        26*gainClipD ed H (marginal (pushWeights sample p)) w := by
  classical
  let q := pushWeights sample p
  let A (j : J) (s : Finset E) := Disjoint s (gainCenterHigh ed H (center j)∪avoid j)
  let P₀ (j : J) := 1/3-(∑ e∈avoid j,w e)
  let pay' (j : J) (s : Finset E) := gainFiberAverage sample p (pay j) s
  have HP (j : J) (s : Finset E) (hs : 0<q s) (ha : A j s) :
      0≤pay' j s ∧ G j≤P₀ j*pay' j s := by
    have Hpos : 0<P₀ j := lt_of_lt_of_le (by norm_num) (hP0 j)
    have H := gain_fiberAverage_lower_balance sample p (pay j)
      (fun u => if A j u then max (G j/P₀ j) 0 else
        -(∑ i,|pay j i|)) hp ?_ s hs
    · simp only [if_pos ha] at H
      change max (G j/P₀ j) 0≤pay' j s at H
      refine ⟨(le_max_right _ _).trans H,?_⟩
      have HB := (div_le_iff₀ Hpos).mp ((le_max_left _ _).trans H)
      rwa [mul_comm] at HB
    · intro i hi
      dsimp only
      by_cases hAi : A j (sample i)
      · rw [if_pos hAi]
        exact max_le ((div_le_iff₀ Hpos).mpr (by
          have H := (hPay j i hi hAi).2
          simpa only [mul_comm] using H)) (hPay j i hi hAi).1
      · rw [if_neg hAi]
        have H : |pay j i|≤∑ t,|pay j t| :=
          Finset.single_le_sum (fun t _ => abs_nonneg (pay j t)) (Finset.mem_univ i)
        exact (neg_le_neg H).trans (neg_abs_le _)
  have H := gain_actual_activation_all_pay ed H q hq w part clients avoid center G pay'
    hpart hClient hAvoid hCH hAH hCenter hw hP hCenterCap hP0 hG HP
  apply H.trans_eq
  congr 1
  change (∑ s,q s*(∑ j,if A j s then pay' j s else 0))=
    ∑ i,p i*(∑ j,if A j (sample i) then pay j i else 0)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i j => p i*(if A j (sample i) then pay j i else 0))]
  apply Finset.sum_congr rfl
  intro j _
  have HH (s : Finset E) :
      (if A j s then pay' j s else 0)=
      gainFiberAverage sample p (fun i => if A j (sample i) then pay j i else 0) s := by
    unfold pay' gainFiberAverage
    by_cases H : A j s
    · rw [if_pos H]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      by_cases HI : sample i=s
      · simp [HI,H]
      · simp [HI]
    · rw [if_neg H]
      have HZ : (∑ i,if sample i=s then p i*(if A j (sample i) then pay j i else 0) else 0)=0 := by
        apply Finset.sum_eq_zero
        intro i _
        by_cases HI : sample i=s <;> simp [HI,H]
      rw [HZ,zero_div]
  simp_rw [HH]
  exact gain_fiberAverage_expectation sample p _ hp

#print axioms gain_indexed_activation_all_pay
end
end FKS
