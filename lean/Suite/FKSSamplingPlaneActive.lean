import Suite.FKSSamplingBlockEliminate
import Suite.FKSSamplingOutsidePlaneBudget
import Suite.FKSActiveIncidence

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def activePlaneRow (ed : E→Finset V) (x : E→ℝ) :=
  {v : V // MatroidBounds.rankLoad x (vertexRow ed v)=1}

theorem planeGround_eq_usedVertices (ed : E→Finset V) (S : Finset E) :
    planeGround ed S = usedVertices (fun e : ↥S => ed e.val) := by
  ext v
  change _ ∈ S.biUnion ed ↔ v∈Finset.univ.biUnion (fun e : ↥S => ed e.val)
  constructor
  · intro hv
    obtain ⟨e,he,hvE⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨⟨e,he⟩,Finset.mem_univ _,hvE⟩
  · intro hv
    obtain ⟨e,_,hvE⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨e.val,e.property,hvE⟩

/-- Every plane point is a truly tight original row on a basic positive
    fractional support. The square plane block can be eliminated without
    losing column independence on all other active original rows. -/
theorem actual_plane_eliminate_active (ed : E→Finset V) (x : E→ℝ) (S : Finset E)
    (k : ℕ) (P : SupportedPlane (fun e : ↥S => ed e.val) (fun _ => 1/(k:ℝ)))
    (hK : P.k=k) (hx : x∈(fracSet ed).extremePoints ℝ) (hxp : ∀ e,0<x e) :
    (∀ v∈planeGround ed S,MatroidBounds.rankLoad x (vertexRow ed v)=1) ∧
    LinearIndependent ℝ (fun e : {e : E // e∉S} =>
      fun v : {v : activePlaneRow ed x // v.val∉planeGround ed S} =>
        incidence ed v.val.val e.val) := by
  classical
  let R := activePlaneRow ed x
  letI : Fintype R := by unfold R activePlaneRow; infer_instance
  let W := planeGround ed S
  let A (e : E) (v : R) := incidence ed v.val e
  let T : Finset R := Finset.univ.filter (fun v => v.val∈W)
  let I : R ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have hI : LinearIndependent ℝ A := feasible_active_columns_independent ed x hx hxp
  have Hzero (e : E) (he : e∈S) (v : R) (hv : v∉T) : A e v=0 := by
    have he' : v.val∉ed e := fun H => hv (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨e,he,H⟩⟩)
    simp [A,incidence,he']
  have hSub : T.map I⊆W := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
    exact (Finset.mem_filter.mp hi).2
  have hPlane : S.card=W.card := by
    have hP := P.label_count.trans P.point_count.symm
    change Fintype.card ↥S=(usedVertices (fun e : ↥S => ed e.val)).card at hP
    rwa [Fintype.card_coe,← planeGround_eq_usedVertices ed S] at hP
  have HL := confined_columns_card_le A S T hI Hzero
  have HR : T.card≤W.card := by simpa only [Finset.card_map] using Finset.card_le_card hSub
  have HE : T.card=W.card := le_antisymm HR (hPlane ▸ HL)
  have hEq : T.map I=W := Finset.eq_of_subset_of_card_le hSub
    (by rw [Finset.card_map,HE])
  refine ⟨?_,?_⟩
  · intro v hv
    change v∈W at hv
    rw [← hEq] at hv
    obtain ⟨r,_,rfl⟩ := Finset.mem_map.mp hv
    exact r.property
  · have HL := complement_columns_independent_after_square_block A S T hI Hzero (hPlane.trans HE.symm)
    have hT (v : R) : v∉T ↔ v.val∉W := by simp [T]
    let e : {v : R // v∉T} ≃ {v : R // v.val∉W} := Equiv.subtypeEquivRight hT
    let L : ({v : R // v.val∉W}→ℝ) →ₗ[ℝ] ({v : R // v∉T}→ℝ) :=
      { toFun := fun f j => f (e j)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    apply LinearIndependent.of_comp L
    exact HL

#print axioms actual_plane_eliminate_active
end
end FKS
