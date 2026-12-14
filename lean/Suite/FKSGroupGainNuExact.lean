import Suite.FKSGroupGainBlockerMoment
import Suite.FKSExpectation

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainLinkCount (ed : E→Finset V) (H s t : Finset E) : ℝ :=
  ∑ e∈t∩H,((blockers ed (s∩H) e).card:ℝ)

def gainComponentNuTotal (ed : E→Finset V) (H s t : Finset E) : ℝ :=
  2*gainLinkCount ed H s t-((s∩H).card:ℝ)-((t∩H).card:ℝ)

theorem gain_link_count_expectation (ed : E→Finset V) (H : Finset E) (p : Finset E→ℝ) :
    (∑ s,p s*(∑ t,p t*gainLinkCount ed H s t))=
      ∑ e∈H,marginal p e*gainBlockerLoad ed H (marginal p) e := by
  classical
  unfold gainLinkCount
  calc
    _ = ∑ s,p s*(∑ e∈H,marginal p e*((blockers ed (s∩H) e).card:ℝ)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [gain_sum_marginal_selected]
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [← gain_expected_blocker_card,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring

/-- Exact equality of the expected total of 2 links minus vertices
on the sampled high bipartite graph and twice the original energy. -/
theorem gain_high_component_nu_expectation (ed : E→Finset V) (H : Finset E)
    (p : Finset E→ℝ) (hp : (∑ s,p s)=1) :
    (∑ s,p s*(∑ t,p t*gainComponentNuTotal ed H s t))=
      2*gainHighEnergy ed H (marginal p) := by
  classical
  have Hcount := gain_sum_marginal_selected H p (fun _ => (1:ℝ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at Hcount
  have HC₁ : (∑ s,p s*(∑ t,p t*((s∩H).card:ℝ)))=∑ e∈H,marginal p e := by
    simp only [← Finset.sum_mul,hp,one_mul,Hcount]
  have HC₂ : (∑ s,p s*(∑ t,p t*((t∩H).card:ℝ)))=∑ e∈H,marginal p e := by
    simp only [← Finset.sum_mul,hp,one_mul,Hcount]
  unfold gainComponentNuTotal gainHighEnergy
  simp only [mul_sub,Finset.sum_sub_distrib,mul_one]
  have H : (∑ s,p s*(∑ t,p t*(2*gainLinkCount ed H s t)))=
      2*(∑ s,p s*(∑ t,p t*gainLinkCount ed H s t)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [H,gain_link_count_expectation,HC₁,HC₂]
  ring

#print axioms gain_high_component_nu_expectation
end
end FKS
