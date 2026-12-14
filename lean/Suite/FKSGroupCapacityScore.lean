import Suite.FKSGroupCapacityProjection

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def capacityPrice (h : E→ℝ) (m : Finset E) := ∑ e∈m,h e

def SupportsCapacityPrice (ed : E→Finset V) (b : V→ℕ) (h y : E→ℝ) : Prop :=
  ∀ m, CapacityMatching ed b m → capacityPrice h m≤∑ e,h e*y e

theorem capacity_price_expectation (p : Finset E→ℝ) (h : E→ℝ) :
    (∑ m,p m*capacityPrice h m)=∑ e,h e*marginal p e := by
  classical
  unfold capacityPrice marginal
  simp only [Finset.mul_sum]
  simp_rw [show ∀ m : Finset E,
    (∑ e∈m,p m*h e)=∑ e,if e∈m then p m*h e else 0 from fun _ => by
      rw [← Finset.sum_filter]; simp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro e _
  split <;> simp [mul_comm]

theorem capacity_price_excludes_marginal_raise (ed : E→Finset V) (b : V→ℕ)
    (h y : E→ℝ) (hs : SupportsCapacityPrice ed b h y)
    (e : E) (he : 0<h e) (δ : ℝ) (hδ : 0<δ)
    (p : Finset E→ℝ) (hp : CapacityLaw ed b p)
    (hm : ∀ f,marginal p f=y f+(if f=e then δ else 0)) :
    False := by
  classical
  let T := ∑ f,h f*y f
  have H : (∑ m,p m*capacityPrice h m)≤∑ m,p m*T := by
    apply Finset.sum_le_sum
    intro m _
    by_cases H₀ : p m=0
    · simp [H₀]
    · have Hpos : 0<p m := lt_of_le_of_ne (hp.1 m) (Ne.symm H₀)
      exact mul_le_mul_of_nonneg_left (hs m (hp.2.2 m Hpos)) (hp.1 m)
  rw [capacity_price_expectation,← Finset.sum_mul,hp.2.1,one_mul] at H
  have HD : (∑ f,h f*marginal p f)=T+h e*δ := by
    simp_rw [hm,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero]
    simp [T]
  rw [HD] at H
  linarith only [H,mul_pos he hδ]

#print axioms capacity_price_expectation
#print axioms capacity_price_excludes_marginal_raise
end
end FKS
