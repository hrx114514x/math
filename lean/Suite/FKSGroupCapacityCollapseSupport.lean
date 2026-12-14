import Suite.FKSGroupCapacityActualPlaneBlocks
import Suite.FKSEqualityPlaneReindex
import Suite.FKSGroupCapacityExtreme

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E U P G : Type}
  [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq U] [Fintype U] [DecidableEq P] [Fintype P] [DecidableEq G] [Fintype G]
variable {ed : E→Finset V} {cap : V→ℕ} {x : E→ℝ}

/-- Collapse a real labelled clone plane whose repeated labels are
allowed. At a basic original point, two distinct fractional parallel
labels cannot survive the collapse. -/
theorem CloneRefinement.collapse_supported_shape_planes
    (C : CloneRefinement ed cap x U P) (group : P→G) (k : G→ℕ) (price : E→ℝ)
    (hx : ∀ e,0<x e) (hne : ∀ e,(ed e).Nonempty)
    (Hbasic : x∈(capacitySet ed cap).extremePoints ℝ)
    (hdis : ∀ p q,group p≠group q→Disjoint (C.cloned p) (C.cloned q))
    (hflat : ∀ p q,group p=group q→price (C.origin p)=price (C.origin q))
    (S : ∀ g,SupportedPlane
      (fun t : cloneBlockShapes C.cloned group g => t.1) (fun _ => 1/(k g:ℝ)))
    (hK : ∀ g,(S g).k=k g)
    (hMass : ∀ g B,B∈cloneBlockShapes C.cloned group g →
      (∑ p∈Finset.univ.filter (fun p => group p=g ∧ C.cloned p=B),C.weight p)=1/(k g:ℝ)) :
    ∃ (D : CloneRefinement ed cap x U E) (label : E→G),
      D.origin=id ∧ D.weight=x ∧
      (∀ p q,label p≠label q→Disjoint (D.cloned p) (D.cloned q)) ∧
      (∀ p q,label p=label q→price p=price q) ∧
      ∀ g,Nonempty (SupportedPlane (fun e : {e // label e=g} => D.cloned e.1) (fun e => x e.1)) := by
  classical
  obtain ⟨D,hV,hO,hW,hC⟩ := C.collapse_plane_shape_pieces group k hx hne hdis S
  have HR (e : E) : ∃ p,C.origin p=e := C.origin_surjective_on_positive e (hx e)
  choose rep hr using HR
  let label (e : E) := group (rep e)
  have Hrep (e : E) : D.cloned e=C.cloned (rep e) := by
    simpa only [hr e] using hC (rep e)
  have HL (p : P) : label (C.origin p)=group p :=
    (C.same_origin_same_shape_under_shape_planes group k hdis S (rep (C.origin p)) p
      (hr (C.origin p))).1
  have Hsh (g : G) (B : Finset U) (HB : B∈cloneBlockShapes C.cloned group g) :
      (∑ e∈Finset.univ.filter (fun e => label e=g ∧ D.cloned e=B),x e)=1/(k g:ℝ) := by
    rw [← hMass g B HB]
    simp only [Finset.sum_filter]
    have HM : ∀ p∈(Finset.univ : Finset P), C.origin p∈(Finset.univ : Finset E) :=
      fun _ _ => Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to HM
      (fun p => if group p=g ∧ C.cloned p=B then C.weight p else 0)]
    apply Finset.sum_congr rfl
    intro e _
    rw [← C.weight_sum e]
    by_cases H : label e=g ∧ D.cloned e=B
    · rw [if_pos H]
      apply Finset.sum_congr rfl
      intro p hp
      have HH := (Finset.mem_filter.mp hp).2
      have H' : group p=g ∧ C.cloned p=B := by
        rw [← HL p,← hC p,HH]
        exact H
      rw [if_pos H']
    · rw [if_neg H]
      symm
      apply Finset.sum_eq_zero
      intro p hp
      have HH := (Finset.mem_filter.mp hp).2
      have H' : ¬(group p=g ∧ C.cloned p=B) := by
        rw [← HL p,← hC p,HH]
        exact H
      rw [if_neg H']
  have Hmem (e : E) : D.cloned e∈cloneBlockShapes C.cloned group (label e) := by
    rw [Hrep e]
    exact cloned_mem_blockShapes C.cloned group (rep e)
  have hlt (e : E) : x e<1 := by
    have HE : x e≤1/(k (label e):ℝ) := by
      rw [← Hsh _ _ (Hmem e)]
      apply Finset.single_le_sum (fun f _ => (hx f).le)
      simp
    have hk : 2≤k (label e) := hK _ ▸ (S (label e)).two_le
    have hkR : (2:ℝ)≤k (label e) := by exact_mod_cast hk
    have hpos : 0<(k (label e):ℝ) := lt_of_lt_of_le (by norm_num) hkR
    exact HE.trans_lt ((div_lt_iff₀ hpos).mpr (by linarith only [hkR]))
  have Hproj (e : E) : (D.cloned e).image D.vertex=ed e := by
    simpa only [hO,id_eq] using D.origin_proj e
  have hInj : Function.Injective D.cloned := by
    intro e f HF
    have HE : ed e=ed f := by rw [← Hproj e,HF,Hproj f]
    exact capacity_extreme_fractional_parallel_unique ed cap x Hbasic e f HE
      ⟨hx e,hlt e⟩ ⟨hx f,hlt f⟩
  refine ⟨D,label,hO,hW,?_,?_,?_⟩
  · intro e f H
    rw [Hrep,Hrep]
    exact hdis _ _ H
  · intro e f H
    rw [← hr e,← hr f]
    exact hflat _ _ H
  · intro g
    let E' := {e // label e=g}
    let T := cloneBlockShapes C.cloned group g
    let shape (e : E') : T := ⟨D.cloned e.1,by
      change D.cloned e.1∈cloneBlockShapes C.cloned group g
      exact Eq.mp (congrArg (fun g' => D.cloned e.1∈cloneBlockShapes C.cloned group g') e.2) (Hmem e.1)⟩
    have shapeB : Function.Bijective shape := by
      refine ⟨fun e f H => Subtype.ext (hInj (congrArg Subtype.val H)),?_⟩
      intro t
      obtain ⟨p,hp,Hp⟩ := Finset.mem_image.mp t.2
      have HH : label (C.origin p)=g := (HL p).trans (Finset.mem_filter.mp hp).2
      exact ⟨⟨C.origin p,HH⟩,Subtype.ext ((hC p).trans Hp)⟩
    let eqv : E' ≃ T := Equiv.ofBijective shape shapeB
    have HW (e : E') : x e.1=1/(k g:ℝ) := by
      have HS₁ : (Finset.univ.filter (fun f => label f=g ∧ D.cloned f=D.cloned e.1))={e.1} := by
        ext f
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        constructor
        · exact fun H => hInj H.2
        · intro H
          subst f
          exact ⟨e.2,rfl⟩
      have H := Hsh g (D.cloned e.1) (show D.cloned e.1∈T from (shape e).2)
      simpa only [HS₁,Finset.sum_singleton] using H
    have TP := (S g).reindex _ _ eqv
    have EWeights : (fun _ : E' => 1/(k g:ℝ))=(fun e => x e.1) := funext fun e => (HW e).symm
    change SupportedPlane (fun e : E' => D.cloned e.1) (fun _ => 1/(k g:ℝ)) at TP
    rw [EWeights] at TP
    exact ⟨TP⟩

#print axioms CloneRefinement.collapse_supported_shape_planes
end
end FKS
