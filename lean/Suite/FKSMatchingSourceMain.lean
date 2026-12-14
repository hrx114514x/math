import Suite.FKSRetainBudgetComplete
import BHWitness.Statement
import BHWitness.Linear

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The two-rank theorem in matching.tex, obtained from the stronger
companion nonuniform theorem. This does not claim that every step of
the distinct energy/path proof is individually reimplemented. -/
theorem matching_source_two_rank (edges : E→Finset V)
    (k l : ℕ) (k1 : 1≤k) (kl : k≤l)
    (r : ∀ e,(edges e).card=k ∨ (edges e).card=l)
    (x : E→ℝ) (hx : Feasible edges x) :
    (∃ p : Finset E→ℝ,Law edges p ∧ ∀ e,marginal p e=discount (edges e).card*x e) ∧
    ∀ w : E→ℝ,∃ m : Finset E,Matching edges m ∧
      (∑ e,w e*x e)≤∑ e∈m,rankFactor (edges e).card*w e := by
  have n (e : E) : (edges e).Nonempty := by
    apply Finset.card_pos.mp
    rcases r e with K|L
    · rw [K]; omega
    · rw [L]; omega
  obtain ⟨p,P,M⟩:=general_nonuniform_FKS edges n x hx
  exact ⟨⟨p,P,M⟩,fun w=>weighted_of_law edges n x w p P M⟩

end
end FKS

namespace BHWitness
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem incident_degree_score (a : I→ℝ) :
    (∑ e,((pts e).card:ℝ)*a e)=∑ v,∑ e∈inc v,a e := by
  calc
    _=∑ e,∑ v∈pts e,a e := by
      simp only [Finset.sum_const,nsmul_eq_mul]
    _=∑ e,∑ v,if v∈pts e then a e else 0 := by
      simp only [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    _=∑ v,∑ e,if e∈inc v then a e else 0 := by
      rw [Finset.sum_comm]
      simp_rw [incidence_dual]
    _=_ := by
      simp only [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem source_rank_score_unique_optimum (a : I→ℝ) (ha : FeasibleReal a) :
    (∑ e,((pts e).card:ℝ)*a e)≤(∑ e,((pts e).card:ℝ)*XR e) ∧
    ((∑ e,((pts e).card:ℝ)*XR e)≤(∑ e,((pts e).card:ℝ)*a e)→a=XR) := by
  simp only [incident_degree_score,XR_tight]
  refine ⟨Finset.sum_le_sum (fun v _=>ha.2 v),fun W=>?_⟩
  apply only_tight_real a
  intro v
  by_contra! hne
  have strict := lt_of_le_of_ne (ha.2 v) hne
  have S := Finset.sum_lt_sum (fun j (_ : j∈Finset.univ)=>ha.2 j)
    ⟨v,Finset.mem_univ _,strict⟩
  exact (not_lt_of_ge W) S

/-- All conclusions of the local-counterexample theorem in matching.tex
on a fixed computable 4,470-label witness, with an exact attained minimum. -/
theorem matching_source_local_counterexample :
    (∀ e : I, (pts e).card=10∨(pts e).card=16) ∧
    (∀ e f : I,e≠f→(pts e∩pts f).card≤1) ∧
    Function.Injective pts ∧ (∀ e,0<XR e) ∧ FeasibleReal XR ∧ BasicReal XR ∧
    (∀ e,(1:ℝ)+22/65793≤massReal e) ∧ massReal (4,0)=(1:ℝ)+22/65793 ∧
    (∀ a : I→ℝ,FeasibleReal a→
      (∑ e,((pts e).card:ℝ)*a e)≤(∑ e,((pts e).card:ℝ)*XR e) ∧
      ((∑ e,((pts e).card:ℝ)*XR e)≤(∑ e,((pts e).card:ℝ)*a e)→a=XR)) := by
  refine ⟨fun e=>by rw [edge_card]; exact w_values e.1,
    ?_,edge_labels_injective,XR_pos,XR_feasible,XR_basic,massReal_min.1,massReal_min.2,
    source_rank_score_unique_optimum⟩
  intro e f ne
  by_contra! big
  obtain ⟨v,hv,u,hu,Ne⟩:=Finset.one_lt_card.mp big
  obtain ⟨ve,vf⟩:=Finset.mem_inter.mp hv
  obtain ⟨ue,uf⟩:=Finset.mem_inter.mp hu
  exact Ne (linear e f ne v u ve ue vf uf)

#print axioms FKS.matching_source_two_rank
#print axioms matching_source_local_counterexample
end
end BHWitness
