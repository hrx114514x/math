import Suite.FKSSamplingPlaneActive

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem active_load_equal_from_live_segment (ed : E→Finset V) (x p q : E→ℝ)
    (hp : Feasible ed p) (hq : Feasible ed q) (hs : x∈openSegment ℝ p q)
    (v : activePlaneRow ed x) :
    MatroidBounds.rankLoad p (vertexRow ed v.val)=1 ∧
      MatroidBounds.rankLoad q (vertexRow ed v.val)=1 := by
  obtain ⟨a,b,ha,hb,hab,hx⟩ := hs
  let T := vertexRow ed v.val
  have Hx : (∑ e∈T,x e)=1 := v.property
  have hp' : (∑ e∈T,p e)≤1 := hp.2 v.val
  have hq' : (∑ e∈T,q e)≤1 := hq.2 v.val
  have H (e : E) : a*p e+b*q e=x e := congrFun hx e
  have hSum : a*(∑ e∈T,p e)+b*(∑ e∈T,q e)=1 := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    simp_rw [H]
    exact Hx
  constructor
  · change (∑ e∈T,p e)=1
    apply le_antisymm hp'
    by_contra! h
    have HH := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha)
      (mul_le_mul_of_nonneg_left hq' hb.le)
    rw [hSum,mul_one,mul_one,hab] at HH
    exact (lt_irrefl 1) HH
  · change (∑ e∈T,q e)=1
    apply le_antisymm hq'
    by_contra! h
    have HH := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hp' ha.le)
      (mul_lt_mul_of_pos_left h hb)
    rw [hSum,mul_one,mul_one,hab] at HH
    exact (lt_irrefl 1) HH

/-- Active-row column independence suffices for actual extremality. -/
theorem active_columns_independent_implies_basic (ed : E→Finset V) (x : E→ℝ)
    (hx : Feasible ed x)
    (hI : LinearIndependent ℝ (fun e : E => fun v : activePlaneRow ed x => incidence ed v.val e)) :
    x∈(fracSet ed).extremePoints ℝ := by
  classical
  refine ⟨hx,?_⟩
  intro p hp q hq hs
  have H (r : E→ℝ) (hr : ∀ v : activePlaneRow ed x,
      MatroidBounds.rankLoad r (vertexRow ed v.val)=1) : r=x := by
    let c (e : E) := r e-x e
    have Hzero : (∑ e,c e • (fun v : activePlaneRow ed x => incidence ed v.val e))=0 := by
      funext v
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,c,sub_mul,Finset.sum_sub_distrib]
      rw [← rankLoad_vertexRow,← rankLoad_vertexRow,hr v,v.property,sub_self]
    have hh := (Fintype.linearIndependent_iff.mp hI) c Hzero
    funext e
    exact sub_eq_zero.mp (hh e)
  exact ⟨H p (fun v => (active_load_equal_from_live_segment ed x p q hp hq hs v).1),
    H q (fun v => (active_load_equal_from_live_segment ed x p q hp hq hs v).2)⟩

#print axioms active_columns_independent_implies_basic
end
end FKS
