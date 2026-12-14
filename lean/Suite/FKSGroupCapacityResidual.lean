import Suite.FKSGroupCapacityForcedFace
import Suite.FKSGroupCapacityMinimalFace
import Suite.FKSGroupCapacityBasicReduction

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def capacityResidualKeep (ed : E→Finset V) (x : E→ℝ) (e : E) : Prop :=
  0<x e ∧ ¬((ed e).card=1 ∧ x e=1)

instance capacityResidualKeep_decidable (ed : E→Finset V) (x : E→ℝ) : DecidablePred (capacityResidualKeep ed x) :=
  fun e => Classical.propDecidable (capacityResidualKeep ed x e)

abbrev CapacityResidualLabel (ed : E→Finset V) (x : E→ℝ) :=
  {e // capacityResidualKeep ed x e}

def capacityResidualForced (ed : E→Finset V) (x : E→ℝ) : Finset E := open Classical in
  capacityForcedOutside (capacityResidualKeep ed x) x

def capacityResidualBound (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ) (v : V) : ℕ :=
  b v-projectedDegree ed (capacityResidualForced ed x) v

theorem capacityResidual_outside_binary (ed : E→Finset V) (x : E→ℝ)
    (hx : ∀ e,0≤x e) (e : E) (h : ¬capacityResidualKeep ed x e) :
    x e=0 ∨ ((ed e).card=1 ∧ x e=1) := by
  by_cases hp : 0<x e
  · exact Or.inr (not_not.mp (fun hn => h ⟨hp,hn⟩))
  · exact Or.inl (le_antisymm (le_of_not_gt hp) (hx e))

theorem capacityResidualForced_eq (ed : E→Finset V) (x : E→ℝ) (hx : ∀ e,0≤x e) :
    capacityResidualForced ed x = Finset.univ.filter (fun e => (ed e).card=1 ∧ x e=1) := by
  classical
  ext e
  simp only [capacityResidualForced,capacityForcedOutside,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro ⟨H,hX⟩
    rcases capacityResidual_outside_binary ed x hx e H with h0|h1
    · rw [h0] at hX
      norm_num at hX
    · exact h1
  · intro h
    exact ⟨fun q => q.2 h,h.2⟩

theorem capacityResidual_feasible (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ)
    (hx : CapacityFeasible ed b x) :
    CapacityFeasible (fun e : CapacityResidualLabel ed x => ed e.1)
      (capacityResidualBound ed b x) (fun e => x e.1) := by
  classical
  let P := capacityResidualKeep ed x
  let F := capacityForcedOutside P x
  let y (e : CapacityResidualLabel ed x) := x e.1
  have hbin (e : E) (h : ¬P e) : x e=0 ∨ x e=1 :=
    (capacityResidual_outside_binary ed x (fun e => (hx.1 e).1) e h).imp_right And.right
  have hforce := capacity_forced_outside_feasible ed b P x hx hbin
  have HE : capacityExtendVec P x y=x := by funext e; simp [capacityExtendVec,y]
  refine ⟨fun e => hx.1 e.1,fun v => ?_⟩
  have HL := capacity_restriction_load_eq ed P x y hbin v
  rw [HE] at HL
  have hBound : (∑ e∈incidentEdges ed v,x e)≤(b v:ℝ) := hx.2 v
  rw [HL] at hBound
  change (∑ e∈incidentEdges (fun f : {e // P e} => ed f.1) v,y e)≤
    ((b v-projectedDegree ed F v:ℕ):ℝ)
  have hFC : projectedDegree ed F v≤b v := hforce v
  rw [Nat.cast_sub hFC]
  exact le_sub_iff_add_le.mpr hBound

theorem capacityResidual_hull_iff (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ)
    (hx : CapacityFeasible ed b x) (y : CapacityResidualLabel ed x→ℝ) :
    let P := capacityResidualKeep ed x
    let ext := open Classical in capacityExtendVec P x y
    y∈CapacityLawHull (fun e : CapacityResidualLabel ed x => ed e.1) (capacityResidualBound ed b x) ↔
      ext∈CapacityLawHull ed b := by
  classical
  let P := capacityResidualKeep ed x
  have hbin (e : E) (h : ¬P e) : x e=0 ∨ x e=1 :=
    (capacityResidual_outside_binary ed x (fun e => (hx.1 e).1) e h).imp_right And.right
  exact capacity_fixed_coordinates_hull_iff ed b P x hbin
    (capacity_forced_outside_feasible ed b P x hx hbin) y

theorem capacityResidual_target_extension (ed : E→Finset V) (x : E→ℝ) (hx : ∀ e,0≤x e) :
    (open Classical in capacityExtendVec (capacityResidualKeep ed x) x
      (fun e : CapacityResidualLabel ed x => edgeMass ed x e.1))=edgeMass ed x := by
  classical
  funext e
  by_cases H : capacityResidualKeep ed x e
  · simp [capacityExtendVec,H]
  · rw [capacityExtendVec,dif_neg H]
    rcases capacityResidual_outside_binary ed x hx e H with h0|⟨h1,hX⟩
    · simp [edgeMass,h0]
    · simp [edgeMass,h1,hX,discount,rankFactor]

#print axioms capacityResidual_hull_iff
#print axioms capacityResidual_feasible
end
end FKS
