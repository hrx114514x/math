import Suite.FKSEqualityAllPositiveGroups
import Suite.FKSGroupCapacityShapePlane

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {U P : Type}
  [DecidableEq U] [Fintype U] [DecidableEq P] [Fintype P]

def intersectingCloneBlock (ed : P→Finset U) (p : P) : Finset P :=
  Finset.univ.filter (fun q => ¬Disjoint (ed p) (ed q))

theorem saturated_plane_eq_intersecting_block (ed : P→Finset U) (x w : P→ℝ)
    (S : Finset P) (hs : IsSaturatedPlaneGroup ed x w S) (p : P) (hp : p∈S) :
    intersectingCloneBlock ed p=S := by
  classical
  obtain ⟨k,⟨Sp,hK⟩,_,hDis,_⟩ := hs
  ext q
  simp only [intersectingCloneBlock,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro H
    by_contra Hq
    exact H (hDis p hp q Hq)
  · intro hq
    let p' : S.image ed := ⟨ed p,Finset.mem_image_of_mem _ hp⟩
    let q' : S.image ed := ⟨ed q,Finset.mem_image_of_mem _ hq⟩
    by_cases H : p'=q'
    · have HE : ed p=ed q := congrArg Subtype.val H
      have hk : (ed p).card=Sp.k := Sp.rank_exact p'
      have hne : (ed p).Nonempty := Finset.card_pos.mp (hk.symm ▸ (show 0<Sp.k by have H := Sp.two_le; omega))
      rw [← HE]
      intro D
      obtain ⟨z,hz⟩ := hne
      exact (Finset.disjoint_left.mp D) hz hz
    · have HH := Sp.line_intersection p' q' H
      apply Finset.not_disjoint_iff_nonempty_inter.mpr
      apply Finset.card_pos.mp
      change (ed p∩ed q).card=1 at HH
      omega

abbrev CloneBlock (ed : P→Finset U) := {S : Finset P // S∈Finset.univ.image (intersectingCloneBlock ed)}

def classifyCloneBlock (ed : P→Finset U) (p : P) : CloneBlock ed :=
  ⟨intersectingCloneBlock ed p,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

theorem cloneBlock_mem_iff (ed : P→Finset U) (x w : P→ℝ)
    (hS : ∀ p,∃ S,p∈S ∧ IsSaturatedPlaneGroup ed x w S)
    (g : CloneBlock ed) (p : P) :
    classifyCloneBlock ed p=g ↔ p∈g.1 := by
  classical
  obtain ⟨q,hq,Hq⟩ := Finset.mem_image.mp g.2
  obtain ⟨T,hqT,hT⟩ := hS q
  have HE : g.1=T := Hq.symm.trans (saturated_plane_eq_intersecting_block ed x w T hT q hqT)
  constructor
  · intro H
    have HP := congrArg Subtype.val H
    obtain ⟨T',hpT',hT'⟩ := hS p
    have HE' := saturated_plane_eq_intersecting_block ed x w T' hT' p hpT'
    change intersectingCloneBlock ed p=g.1 at HP
    rwa [← HP,HE']
  · intro H
    apply Subtype.ext
    change intersectingCloneBlock ed p=g.1
    rw [HE] at H ⊢
    exact saturated_plane_eq_intersecting_block ed x w T hT p H

theorem actual_clone_blocks_geometry (ed : P→Finset U) (x w : P→ℝ)
    (hS : ∀ p,∃ S,p∈S ∧ IsSaturatedPlaneGroup ed x w S) :
    (∀ p q,classifyCloneBlock ed p≠classifyCloneBlock ed q→Disjoint (ed p) (ed q)) ∧
    (∀ p q,classifyCloneBlock ed p=classifyCloneBlock ed q→w p=w q) ∧
    ∀ g : CloneBlock ed,∃ k : ℕ,
      (∃ S : SupportedPlane (fun t : cloneBlockShapes ed (classifyCloneBlock ed) g => t.1)
        (fun _ => 1/(k:ℝ)), S.k=k) ∧
      (∀ B∈cloneBlockShapes ed (classifyCloneBlock ed) g,
        (∑ p∈g.1.filter (fun p => ed p=B),x p)=1/(k:ℝ)) := by
  classical
  have hg (g : CloneBlock ed) : IsSaturatedPlaneGroup ed x w g.1 := by
    obtain ⟨p,hp,Hp⟩ := Finset.mem_image.mp g.2
    obtain ⟨S,HpS,hPS⟩ := hS p
    rw [← Hp,saturated_plane_eq_intersecting_block ed x w S hPS p HpS]
    exact hPS
  have hSelf (p : P) : p∈(classifyCloneBlock ed p).1 :=
    (cloneBlock_mem_iff ed x w hS _ _).mp rfl
  refine ⟨?_,?_,?_⟩
  · intro p q H
    obtain ⟨k,_,_,Hd,_⟩ := hg (classifyCloneBlock ed p)
    exact Hd p (hSelf p) q (fun h =>
      H ((cloneBlock_mem_iff ed x w hS _ _).mpr h).symm)
  · intro p q H
    obtain ⟨k,_,_,_,Hprice⟩ := hg (classifyCloneBlock ed p)
    exact Hprice p (hSelf p) q ((cloneBlock_mem_iff ed x w hS _ _).mp H.symm)
  · intro g
    obtain ⟨k,Hgeo,Hcopy,_,_⟩ := hg g
    have HE : (Finset.univ.filter (fun p => classifyCloneBlock ed p=g))=g.1 := by
      ext p
      simp [cloneBlock_mem_iff ed x w hS g p]
    have HB : cloneBlockShapes ed (classifyCloneBlock ed) g=g.1.image ed :=
      congrArg (fun t : Finset P => t.image ed) HE
    rw [HB]
    exact ⟨k,Hgeo,Hcopy⟩

#print axioms actual_clone_blocks_geometry
end
end FKS
