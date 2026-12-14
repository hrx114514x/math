import Suite.FKSGroupCapacityExtremeHull
import Suite.FKSGroupCapacityDegree

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def capacityForcedOutside (P : E→Prop) [DecidablePred P] (x : E→ℝ) : Finset E :=
  Finset.univ.filter (fun e => ¬P e ∧ x e=1)

def capacityExtendVec (P : E→Prop) [DecidablePred P]
    (x : E→ℝ) (y : {e // P e}→ℝ) (e : E) : ℝ :=
  if H : P e then y ⟨e,H⟩ else x e

theorem capacity_restriction_load_eq (ed : E→Finset V)
    (P : E→Prop) [DecidablePred P] (x : E→ℝ) (y : {e // P e}→ℝ)
    (hbin : ∀ e,¬P e→x e=0 ∨ x e=1) (v : V) :
    (∑ e∈incidentEdges ed v,capacityExtendVec P x y e) =
      (∑ e∈incidentEdges (fun e : {e // P e} => ed e.1) v,y e)+
        (projectedDegree ed (capacityForcedOutside P x) v:ℝ) := by
  classical
  simp only [incidentEdges,Finset.sum_filter]
  have HK : (∑ e : {e // P e}, if v∈ed e.1 then y e else 0) =
      ∑ e : {e // P e}, if v∈ed e.1 then capacityExtendVec P x y e.1 else 0 := by
    apply Finset.sum_congr rfl
    intro e _
    simp [capacityExtendVec,e.2]
  rw [HK,← Finset.sum_subtype (Finset.univ.filter P) (fun e => by simp)
    (fun e => if v∈ed e then capacityExtendVec P x y e else 0)]
  unfold projectedDegree capacityForcedOutside
  rw [← Finset.sum_boole]
  simp only [Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases H : P e
  · simp [H]
  · rcases hbin e H with hx|hx <;> by_cases hv : v∈ed e <;> simp [capacityExtendVec,H,hx,hv]

theorem capacity_restricted_extreme (ed : E→Finset V) (b : V→ℕ)
    (P : E→Prop) [DecidablePred P] (x : E→ℝ)
    (H : x∈(capacitySet ed b).extremePoints ℝ)
    (hbin : ∀ e,¬P e→x e=0 ∨ x e=1) :
    let forced := capacityForcedOutside P x
    let br (v : V) := b v-projectedDegree ed forced v
    (fun e : {e // P e} => x e.1)∈
      (capacitySet (fun e : {e // P e} => ed e.1) br).extremePoints ℝ := by
  classical
  let forced := capacityForcedOutside P x
  let br (v : V) := b v-projectedDegree ed forced v
  let ex := capacityExtendVec P x
  let ed' (e : {e // P e}) := ed e.1
  let x' (e : {e // P e}) := x e.1
  have hx : (∀ e,0≤x e ∧ x e≤1) ∧ ∀ v,(∑ e∈incidentEdges ed v,x e)≤(b v:ℝ) := H.1
  have hX : ex x'=x := by funext e; simp [ex,capacityExtendVec,x']
  have hforced (v : V) : projectedDegree ed forced v≤b v := by
    have HE := (capacity_restriction_load_eq ed P x x' hbin v)
    change (∑ e∈incidentEdges ed v,ex x' e)=_ at HE
    rw [hX] at HE
    have h0 : 0≤∑ e∈incidentEdges ed' v,x' e :=
      Finset.sum_nonneg (fun e _ => (hx.1 e.1).1)
    have HK : (projectedDegree ed forced v:ℝ)≤(b v:ℝ) := by
      change _ = (∑ e∈incidentEdges ed' v,x' e)+_ at HE
      linarith only [HE,h0,hx.2 v]
    exact_mod_cast HK
  have HEv (y : {e // P e}→ℝ) (hy : y∈capacitySet ed' br) : ex y∈capacitySet ed b := by
    have HY : (∀ e,0≤y e ∧ y e≤1) ∧ ∀ v,(∑ e∈incidentEdges ed' v,y e)≤(br v:ℝ) := hy
    refine ⟨fun e => ?_,fun v => ?_⟩
    · by_cases h : P e
      · simpa [ex,capacityExtendVec,h] using HY.1 ⟨e,h⟩
      · simpa [ex,capacityExtendVec,h] using hx.1 e
    · change (∑ e∈incidentEdges ed v,capacityExtendVec P x y e)≤_
      rw [capacity_restriction_load_eq ed P x y hbin v]
      have h := HY.2 v
      dsimp only [br] at h
      rw [Nat.cast_sub (hforced v)] at h
      exact (le_sub_iff_add_le.mp h)
  change x'∈(capacitySet ed' br).extremePoints ℝ
  refine ⟨⟨fun e => hx.1 e.1,fun v => ?_⟩,?_⟩
  · have HE := capacity_restriction_load_eq ed P x x' hbin v
    change (∑ e∈incidentEdges ed v,ex x' e)=_ at HE
    rw [hX] at HE
    change (∑ e∈incidentEdges ed' v,x' e)≤((b v-projectedDegree ed forced v:ℕ):ℝ)
    rw [Nat.cast_sub (hforced v)]
    change _ = (∑ e∈incidentEdges ed' v,x' e)+_ at HE
    linarith only [HE,hx.2 v]
  · intro y hy z hz Hseg
    obtain ⟨a,c,ha,hc,hac,HS⟩ := Hseg
    have Hlift : x∈openSegment ℝ (ex y) (ex z) := by
      refine ⟨a,c,ha,hc,hac,?_⟩
      funext e
      have Hac : a*x e+c*x e=x e := by
        rw [← add_mul,hac,one_mul]
      by_cases He : P e
      · have H := congrFun HS (⟨e,He⟩ : {e // P e})
        simpa [ex,capacityExtendVec,He,x',Pi.add_apply,Pi.smul_apply,smul_eq_mul] using H
      · simpa [ex,capacityExtendVec,He,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using Hac
    obtain ⟨HY,HZ⟩ := H.2 (HEv y hy) (HEv z hz) Hlift
    refine ⟨?_,?_⟩
    · funext e
      simpa [ex,capacityExtendVec,e.2,x'] using congrFun HY e.1
    · funext e
      simpa [ex,capacityExtendVec,e.2,x'] using congrFun HZ e.1

#print axioms capacity_restriction_load_eq
#print axioms capacity_restricted_extreme
end
end FKS
