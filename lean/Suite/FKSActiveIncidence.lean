import Suite.FKSPseudoforest
import Suite.MatroidTraceExtremality
import Mathlib.Analysis.Convex.Extreme

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 0
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def vertexRow (edges : E → Finset V) (v : V) : Finset E :=
  Finset.univ.filter (fun e => v ∈ edges e)

theorem rankLoad_vertexRow (edges : E → Finset V) (v : V) (x : E → ℝ) :
    MatroidBounds.rankLoad x (vertexRow edges v) = ∑ e, x e * incidence edges v e := by
  rw [MatroidBounds.rankLoad,vertexRow,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hv : v ∈ edges e <;> simp [incidence,hv]

theorem feasible_active_injective (edges : E → Finset V) (x : E → ℝ)
    (hx : x ∈ ({x | Feasible edges x} : Set (E → ℝ)).extremePoints ℝ)
    (hp : ∀ e, 0 < x e) :
    Function.Injective (fun f : E → ℝ => fun v :
      {v // MatroidBounds.rankLoad x (vertexRow edges v) = 1} =>
      MatroidBounds.rankLoad f (vertexRow edges v.val)) := by
  apply MatroidBounds.active_trace_injective (vertexRow edges) (fun _ => 1) x hx.1 hp
  intro y z hy hz hav
  by_cases h : y=z
  · subst z
    have he : y=x := by
      funext e
      linarith only [hav e]
    exact ⟨he,he⟩
  have hmid : x ∈ openSegment ℝ y z := by
    refine ⟨(1/2:ℝ),(1/2:ℝ),by norm_num,by norm_num,by norm_num,?_⟩
    funext e
    have hv := hav e
    change (1/2:ℝ)*y e+(1/2:ℝ)*z e=x e
    linarith only [hv]
  exact hx.2 hy hz hmid

theorem feasible_active_columns_independent (edges : E → Finset V) (x : E → ℝ)
    (hx : x ∈ ({x | Feasible edges x} : Set (E → ℝ)).extremePoints ℝ)
    (hp : ∀ e, 0 < x e) :
    LinearIndependent ℝ (fun e : E => fun v :
      {v // MatroidBounds.rankLoad x (vertexRow edges v) = 1} =>
      incidence edges v.val e) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg e
  have hrows (v : {v // MatroidBounds.rankLoad x (vertexRow edges v) = 1}) :
      MatroidBounds.rankLoad g (vertexRow edges v.val) =
        MatroidBounds.rankLoad (0 : E → ℝ) (vertexRow edges v.val) := by
    rw [rankLoad_vertexRow,rankLoad_vertexRow]
    have hv := congrFun hg v
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hv
  have h := feasible_active_injective edges x hx hp (funext hrows)
  exact congrFun h e

theorem feasible_all_columns_independent (edges : E → Finset V) (x : E → ℝ)
    (hx : x ∈ ({x | Feasible edges x} : Set (E → ℝ)).extremePoints ℝ)
    (hp : ∀ e, 0 < x e) :
    LinearIndependent ℝ (fun e : E => fun v : V => incidence edges v e) := by
  let restrict : (V → ℝ) →ₗ[ℝ] ({v // MatroidBounds.rankLoad x (vertexRow edges v) = 1} → ℝ) :=
    { toFun := fun f v => f v.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearIndependent.of_comp restrict (feasible_active_columns_independent edges x hx hp)

theorem feasible_critical_forest (edges : E → Finset V) (x : E → ℝ)
    (hx : x ∈ ({x | Feasible edges x} : Set (E → ℝ)).extremePoints ℝ)
    (hp : ∀ e, 0 < x e) (s : Finset E) : s.card ≤ (s.biUnion edges).card :=
  independent_incidence_support_card edges s (feasible_all_columns_independent edges x hx hp)

#print axioms feasible_active_columns_independent
#print axioms feasible_critical_forest
end
end FKS
