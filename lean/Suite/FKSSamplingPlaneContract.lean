import Suite.FKSSamplingBlockerMass

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def someVertex : V ↪ Option V := ⟨some,Option.some_injective _⟩

def contractPlaneEdge (ed : E→Finset V) (S : Finset E) (e : E) : Finset (Option V) := open Classical in
  ((ed e \ planeGround ed S).map someVertex) ∪
    if planeTouches ed S e then {none} else ∅

theorem none_mem_contractPlaneEdge (ed : E→Finset V) (S : Finset E) (e : E) :
    none∈contractPlaneEdge ed S e ↔ planeTouches ed S e := by
  classical
  have H : none∉((ed e \ planeGround ed S).map someVertex) := by
    intro h
    obtain ⟨v,_,hv⟩ := Finset.mem_map.mp h
    change some v=none at hv
    cases hv
  by_cases h : planeTouches ed S e <;> simp [contractPlaneEdge,h,H]

theorem some_mem_contractPlaneEdge (ed : E→Finset V) (S : Finset E) (e : E) (v : V) :
    some v∈contractPlaneEdge ed S e ↔ v∈ed e ∧ v∉planeGround ed S := by
  classical
  have H : some v∈((ed e \ planeGround ed S).map someVertex) ↔
      v∈ed e ∧ v∉planeGround ed S := by
    constructor
    · intro h
      obtain ⟨w,hw,he⟩ := Finset.mem_map.mp h
      change some w=some v at he
      exact (Option.some.inj he) ▸ (Finset.mem_sdiff.mp hw)
    · intro h
      exact Finset.mem_map.mpr ⟨v,Finset.mem_sdiff.mpr h,rfl⟩
  by_cases h : planeTouches ed S e <;> simp [contractPlaneEdge,h,H]

theorem contractPlaneEdge_nonempty (ed : E→Finset V) (S : Finset E) (e : E)
    (he : (ed e).Nonempty) : (contractPlaneEdge ed S e).Nonempty := by
  classical
  obtain ⟨v,hv⟩ := he
  by_cases H : v∈planeGround ed S
  · exact ⟨none,(none_mem_contractPlaneEdge ed S e).mpr
      ⟨v,Finset.mem_inter.mpr ⟨H,hv⟩⟩⟩
  · exact ⟨some v,(some_mem_contractPlaneEdge ed S e v).mpr ⟨hv,H⟩⟩

theorem contractPlaneEdge_card_le (ed : E→Finset V) (S : Finset E) (e : E) :
    (contractPlaneEdge ed S e).card≤(ed e).card := by
  classical
  have H : none∉((ed e \ planeGround ed S).map someVertex) := by
    intro h
    obtain ⟨v,_,hv⟩ := Finset.mem_map.mp h
    change some v=none at hv
    cases hv
  unfold contractPlaneEdge
  by_cases h : planeTouches ed S e
  · have HE : ((ed e \ planeGround ed S).map someVertex) ∪ ({none} : Finset (Option V)) =
        insert none ((ed e \ planeGround ed S).map someVertex) := by
      ext j
      simp [or_comm]
    rw [if_pos h,HE,Finset.card_insert_of_not_mem H,Finset.card_map]
    have Hcard := Finset.card_sdiff_add_card_inter (ed e) (planeGround ed S)
    have Hpos : 0<(ed e∩planeGround ed S).card := Finset.card_pos.mpr
      (by rwa [Finset.inter_comm])
    omega
  · rw [if_neg h,Finset.union_empty,Finset.card_map]
    exact Finset.card_le_card (Finset.sdiff_subset)

theorem contractPlane_feasible (ed : E→Finset V) (x : E→ℝ) (S : Finset E)
    (k : ℕ) (hx : Feasible ed x) (P : SupportedPlane (fun e : ↥S => ed e.val) (fun _ => 1/(k:ℝ)))
    (hK : P.k=k) (hleak : (k:ℝ)*(rankFactor k-∑ e∈S,x e)≤1) :
    Feasible (fun e : {e // e∉S} => contractPlaneEdge ed S e.val) (fun e => x e.val) := by
  classical
  let X := {e : E // e∉S}
  let T := Finset.univ.filter (fun e => e∉S)
  have hTrace (q : E→ℝ) : (∑ e : X,q e.val)=∑ e∈T,q e :=
    (Finset.sum_subtype T (fun _ => by simp [T]) q).symm
  refine ⟨fun e => hx.1 e.val,fun v => ?_⟩
  cases v with
  | none =>
      change (∑ e∈Finset.univ.filter (fun e : X => none∈contractPlaneEdge ed S e.val),x e.val)≤1
      simp_rw [Finset.sum_filter,none_mem_contractPlaneEdge]
      rw [hTrace (fun e => if planeTouches ed S e then x e else 0)]
      have hBound : (∑ e∈T,if planeTouches ed S e then x e else 0) ≤
          ∑ e∈T,((planeGround ed S∩ed e).card:ℝ)*x e := by
        apply Finset.sum_le_sum
        intro e _
        by_cases H : planeTouches ed S e
        · rw [if_pos H]
          have hC : (1:ℝ)≤(planeGround ed S∩ed e).card := by
            exact_mod_cast Finset.card_pos.mpr H
          exact le_of_eq_of_le (one_mul _).symm (mul_le_mul_of_nonneg_right hC (hx.1 e))
        · rw [if_neg H]
          exact mul_nonneg (Nat.cast_nonneg _) (hx.1 e)
      exact (hBound.trans (outside_plane_incident_weight_budget ed x S k hx P hK)).trans hleak
  | some v =>
      change (∑ e∈Finset.univ.filter (fun e : X => some v∈contractPlaneEdge ed S e.val),x e.val)≤1
      simp_rw [Finset.sum_filter,some_mem_contractPlaneEdge]
      rw [hTrace (fun e => if v∈ed e ∧ v∉planeGround ed S then x e else 0)]
      have hBound : (∑ e∈T,if v∈ed e ∧ v∉planeGround ed S then x e else 0)≤
          ∑ e∈T,if v∈ed e then x e else 0 := by
        apply Finset.sum_le_sum
        intro e _
        by_cases h : v∈ed e <;> by_cases H : v∈planeGround ed S <;> simp [h,H,hx.1 e]
      have H := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        (f:=fun e => if v∈ed e then x e else 0) (fun e _ _ => by
          by_cases h : v∈ed e <;> simp [h,hx.1 e])
      have H' : (∑ e∈T,if v∈ed e then x e else 0)≤
          ∑ e∈Finset.univ.filter (fun e => v∈ed e),x e := by
        simpa only [Finset.sum_filter] using H
      exact (hBound.trans H').trans (hx.2 v)

#print axioms contractPlane_feasible
end
end FKS
