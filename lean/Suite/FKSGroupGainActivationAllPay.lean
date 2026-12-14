import Suite.FKSGroupGainActivationPay

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E J : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq J] [Fintype J]

/-- All clipped retained-star charges are paid at the true activation
events, with a single aggregate elasticity error 26 D′. The pointwise
conditional payment includes any adaptive deletions and credit events. -/
theorem gain_actual_activation_all_pay
    (ed : E→Finset V) (H : Finset E) (p : Finset E→ℝ) (hp : Law ed p)
    (w : E→ℝ) (part clients avoid : J→Finset E) (center : J→V)
    (G : J→ℝ) (pay : J→Finset E→ℝ)
    (hpart : Set.PairwiseDisjoint (Set.univ : Set J) part)
    (hClient : ∀ j,clients j⊆part j) (hAvoid : ∀ j,avoid j⊆part j)
    (hCH : ∀ j,clients j⊆H) (hAH : ∀ j,avoid j⊆H)
    (hCenter : ∀ j e,e∈clients j→center j∈ed e)
    (hw : ∀ e∈H,0≤w e ∧ w e≤marginal p e)
    (hP : ∀ j,(∑ e∈clients j,w e)≤1)
    (hCenterCap : ∀ j,(∑ e∈gainCenterHigh ed H (center j),w e)≤2/3)
    (hP0 : ∀ j,1/39≤1/3-(∑ e∈avoid j,w e))
    (hG : ∀ j,G j≤(2/3)*(∑ e∈clients j,w e))
    (hPay : ∀ j t,0<p t→Disjoint t (gainCenterHigh ed H (center j)∪avoid j)→
      0≤pay j t ∧ G j≤(1/3-(∑ e∈avoid j,w e))*pay j t) :
    (∑ j,G j)≤
      (∑ t,p t*(∑ j,if Disjoint t (gainCenterHigh ed H (center j)∪avoid j) then pay j t else 0))+
        26*gainClipD ed H (marginal p) w := by
  classical
  let Act (j : J) (t : Finset E) := Disjoint t (gainCenterHigh ed H (center j)∪avoid j)
  let P₀ (j : J) := 1/3-(∑ e∈avoid j,w e)
  let P (j : J) := ∑ t,if Act j t then p t else 0
  have HL (j : J) := gain_activated_deficit_paid p (Act j) (pay j) (G j) (P₀ j)
    (lt_of_lt_of_le (by norm_num) (hP0 j)) hp.1
    (fun t ht ha => (hPay j t ht ha).1) (fun t ht ha => (hPay j t ht ha).2)
  have HH := Finset.sum_le_sum (s := (Finset.univ : Finset J)) (fun j _ => HL j)
  simp only [Finset.sum_add_distrib] at HH
  have HE := gain_actual_activation_elasticity_cost ed H p hp w part clients avoid center G
    hpart hClient hAvoid hCH hAH hCenter hw hP hCenterCap hP0 hG
  change (∑ j,(max (G j) 0/P₀ j)*max (P₀ j-P j) 0)≤_ at HE
  have HS : (∑ j,∑ t,p t*(if Act j t then pay j t else 0)) =
      ∑ t,p t*(∑ j,if Act j t then pay j t else 0) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [HS] at HH
  exact HH.trans (add_le_add_left HE _)

#print axioms gain_actual_activation_all_pay
end
end FKS
