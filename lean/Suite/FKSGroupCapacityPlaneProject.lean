import Suite.FKSGroupCapacityPlaneLines
import Suite.FKSEqualityPlaneReindex

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V U E : Type} [DecidableEq V] [Fintype V] [DecidableEq U] [Fintype U]
  [DecidableEq E] [Fintype E]

/-- A point map injective on a real plane carries all rank, incidence,
intersection and saturation certificates to genuine projected lines. -/
def SupportedPlane.project_vertices (ed : E→Finset U) (x : E→ℝ) (S : SupportedPlane ed x)
    (φ : U→V) (hφ : Set.InjOn φ (usedVertices ed : Set U)) :
    SupportedPlane (fun e => (ed e).image φ) x := by
  classical
  let ed' (e : E) := (ed e).image φ
  have hL (e : E) : ed e⊆usedVertices ed :=
    fun _ h => Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,h⟩
  have hU : usedVertices ed'=(usedVertices ed).image φ := by
    ext v
    constructor
    · intro h
      obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp h
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_image_of_mem _ (hL e hu)
    · intro h
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,Finset.mem_image_of_mem _ he⟩
  have hMem (e : E) (u : U) (hu : u∈usedVertices ed) :
      φ u∈ed' e ↔ u∈ed e := by
    constructor
    · intro h
      obtain ⟨z,hz,H⟩ := Finset.mem_image.mp h
      exact hφ (hL e hz) hu H ▸ hz
    · exact Finset.mem_image_of_mem _
  have hInter (e f : E) : ed' e∩ed' f=(ed e∩ed f).image φ := by
    ext v
    constructor
    · intro H
      obtain ⟨H₁,H₂⟩ := Finset.mem_inter.mp H
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp H₁
      exact Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hu,(hMem f u (hL e hu)).mp H₂⟩)
    · intro H
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp H
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_inter.mp hu).1,
        Finset.mem_image_of_mem _ (Finset.mem_inter.mp hu).2⟩
  refine ⟨S.k,S.two_le,fun e => ?_,S.weight_exact,S.label_count,?_,fun e f hne => ?_,?_,?_⟩
  · change ((ed e).image φ).card=S.k
    rw [Finset.card_image_of_injOn (hφ.mono (hL e)),S.rank_exact]
  · change (usedVertices ed').card=_
    rw [hU,Finset.card_image_of_injOn hφ]
    exact S.point_count
  · change (ed' e∩ed' f).card=1
    rw [hInter,Finset.card_image_of_injOn (hφ.mono (fun u h => hL e (Finset.mem_inter.mp h).1))]
    exact S.line_intersection e f hne
  · intro v hv
    change v∈usedVertices ed' at hv
    rw [hU] at hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    have HE : vertexRow ed' (φ u)=vertexRow ed u := by
      ext e
      simp only [vertexRow,Finset.mem_filter,Finset.mem_univ,true_and]
      exact hMem e u hu
    change (vertexRow ed' (φ u)).card=S.k ∧ MatroidBounds.rankLoad x (vertexRow ed' (φ u))=1
    rw [HE]
    exact S.tight_points u hu
  · intro v w hv hw H
    change v∈usedVertices ed' at hv
    change w∈usedVertices ed' at hw
    rw [hU] at hv hw
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨e,he,hE⟩ := S.unique_line u z hu hz (fun H' => H (congrArg φ H'))
    refine ⟨e,⟨(hMem e u hu).mpr he.1,(hMem e z hz).mpr he.2⟩,?_⟩
    intro f hf
    exact hE f ⟨(hMem f u hu).mp hf.1,(hMem f z hz).mp hf.2⟩

#print axioms SupportedPlane.project_vertices
end
end FKS
