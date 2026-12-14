import Suite.FKSGroupCapacityFull
import Suite.FKSGroupCapacityOptimalLaw
import Suite.FKSEqualitySingletonPrice

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem capacity_support_price_nonnegative (ed : E→Finset V) (b : V→ℕ)
    (x w : E→ℝ) (hne : ∀ e,(ed e).Nonempty) (hx : CapacityFeasible ed b x)
    (hS : SupportsCapacityPrice ed b w (fun e => discount (ed e).card*x e)) :
    ∀ e,0<x e→0≤w e := by
  classical
  obtain ⟨p,hp,hY⟩ := general_integer_capacity_FKS ed b x hne hx
  let M := ∑ e,w e*(discount (ed e).card*x e)
  have hPM : (∑ e,w e*marginal p e)=M := by simp only [hY,M]
  intro e he
  by_contra! H
  have hpos : 0<marginal p e := by
    rw [hY]
    exact mul_pos (div_pos one_pos (rankFactor_pos (Finset.card_pos.mpr (hne e)))) he
  obtain ⟨m,hem,hm⟩ := marginal_pos_has_supported_matching p hp.1 e hpos
  have hM := capacity_law_score_equal_on_support ed b w M p hp hS hPM m hm
  have Hlegal : CapacityMatching ed b (m.erase e) := by
    intro v
    refine (Finset.card_le_card ?_).trans (hp.2.2 _ hm v)
    intro f hf
    obtain ⟨hf₁,hf₂⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hf₁,hf₂⟩
  have HH := hS (m.erase e) Hlegal
  have Hsum : capacityPrice w (m.erase e)+w e=capacityPrice w m :=
    Finset.sum_erase_add m w hem
  change capacityPrice w (m.erase e)≤M at HH
  linarith only [hM,HH,Hsum,H]

#print axioms capacity_support_price_nonnegative
end
end FKS
