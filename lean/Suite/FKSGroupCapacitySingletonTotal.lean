import Suite.FKSGroupCapacityAcrossBasic
import Suite.FKSGroupCapacityFaceSufficiency

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def capacitySingletonLoad (ed : E→Finset V) (v : V) : (E→ℝ) →L[ℝ] ℝ :=
  ∑ e∈singletonLabels ed v,ContinuousLinearMap.proj e

theorem capacitySingletonLoad_eval (ed : E→Finset V) (v : V) (x : E→ℝ) :
    capacitySingletonLoad ed v x=∑ e∈singletonLabels ed v,x e := by
  simp [capacitySingletonLoad,ContinuousLinearMap.sum_apply]

/-- At positive price, a remaining singleton-only fiber with no
value-one coordinates has a tight total capacity inequality. -/
theorem capacity_supported_singleton_total
    (ed : E→Finset V) (b : V→ℕ) (x w : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty) (hw : ∀ e,0<w e)
    (hx : CapacityFeasible ed b x)
    (hstrict : ∀ e,(ed e).card=1→x e<1)
    (hs : SupportsCapacityPrice ed b w (fun e => discount (ed e).card*x e))
    (v : V) (hv : (singletonLabels ed v).Nonempty) :
    ∑ e∈singletonLabels ed v,x e=(b v:ℝ) := by
  classical
  let M := ∑ e,w e*(discount (ed e).card*x e)
  have hA : x∈optimalCapacityFace ed b w M := by
    refine ⟨hx,?_⟩
    change adjustedCapacityPrice ed w x=M
    rw [adjustedCapacityPrice_eval]
  let T := singletonLabels ed v
  have HT (f : E) (hf : f∈T) : (ed f).card=1 := by simp [(Finset.mem_filter.mp hf).2]
  have Hcard : b v≤T.card := by
    by_contra! H
    obtain ⟨f,hf⟩ := hv
    have HF (z : E→ℝ) (hz : z∈(optimalCapacityFace ed b w M).extremePoints ℝ) : z f=1 := by
      obtain ⟨Hbasic,hSupport⟩ := capacity_optimal_basic_at_same_price ed b w M hne hs z hz
      have HZ := (Finset.card_filter_le T (fun e => z e=1)).trans_lt H
      exact (capacity_basic_singleton_count_or_all ed b z w hne hw Hbasic hSupport v).resolve_left
        (ne_of_lt HZ) f hf
    exact (hstrict f (HT f hf)).ne (capacity_optimal_coordinate_forced ed b w M f x hA HF)
  let L := capacitySingletonLoad ed v
  let Q := L ⁻¹' ({(b v:ℝ)} : Set ℝ)
  have hQ : IsClosed Q := isClosed_singleton.preimage L.continuous
  have hQc : Convex ℝ Q := (convex_singleton _).linear_preimage L.toLinearMap
  have HB (z : E→ℝ) (hz : z∈(optimalCapacityFace ed b w M).extremePoints ℝ) : z∈Q := by
    obtain ⟨Hbasic,hSupport⟩ := capacity_optimal_basic_at_same_price ed b w M hne hs z hz
    have HC : (T.filter (fun e => z e=1)).card=b v := by
      rcases capacity_basic_singleton_count_or_all ed b z w hne hw Hbasic hSupport v with H|H
      · exact H
      · have HE : T.filter (fun e => z e=1)=T := Finset.filter_true_of_mem H
        rw [HE]
        exact le_antisymm (HE ▸ (capacity_basic_singleton_count_le ed b z hne Hbasic.1 v)) Hcard
    have HS : (∑ e∈T,z e)=((T.filter (fun e => z e=1)).card:ℝ) := by
      rw [← Finset.sum_boole]
      apply Finset.sum_congr rfl
      intro e he
      have hed : ed e={v} := (Finset.mem_filter.mp he).2
      rcases capacity_basic_support_singleton_integral ed b z w hne Hbasic hSupport e v hed (hw e) with H|H
      · simp [H]
      · simp [H]
    change capacitySingletonLoad ed v z=(b v:ℝ)
    rw [capacitySingletonLoad_eval]
    exact HS.trans (by exact_mod_cast HC)
  have Hx := optimalCapacityFace_from_basic ed b w M hQ hQc HB hA
  change capacitySingletonLoad ed v x=(b v:ℝ) at Hx
  rwa [capacitySingletonLoad_eval] at Hx

#print axioms capacity_supported_singleton_total
end
end FKS
