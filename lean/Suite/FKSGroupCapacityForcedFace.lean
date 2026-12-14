import Suite.FKSGroupCapacityRestrictionDegree
import Suite.FKSGroupCapacityPrescribedFace
import Suite.FKSGroupCapacitySampleUnion

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem capacity_marginal_zero_mem_absurd (p : Finset E→ℝ) (hp : ∀ m,0≤p m)
    (m : Finset E) (hm : 0<p m) (e : E) (h : marginal p e=0) :
    e∉m := by
  intro hmE
  have H := Finset.single_le_sum (f := fun n : Finset E => if e∈n then p n else 0)
    (fun n _ => by by_cases Hn : e∈n <;> simp [Hn,hp]) (Finset.mem_univ m)
  change (if e∈m then p m else 0)≤marginal p e at H
  rw [if_pos hmE,h] at H
  exact (not_le_of_gt hm) H

theorem capacity_marginal_one_mem_required (p : Finset E→ℝ) (hp : ∀ m,0≤p m)
    (hNorm : ∑ m,p m=1) (m : Finset E) (hm : 0<p m) (e : E) (h : marginal p e=1) :
    e∈m := by
  by_contra H
  have HS : marginal p e+(∑ n,if e∈n then 0 else p n)=1 := by
    rw [← hNorm,marginal,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hE : e∈n <;> simp [hE]
  have HH := Finset.single_le_sum (f := fun n : Finset E => if e∈n then 0 else p n)
    (fun n _ => by by_cases Hn : e∈n <;> simp [Hn,hp]) (Finset.mem_univ m)
  change (if e∈m then 0 else p m)≤∑ n,if e∈n then 0 else p n at HH
  rw [if_neg H] at HH
  linarith only [HS,HH,h,hm]

/-- The fixed zero/one coordinate slice is exactly the ordinary
capacity law polytope of the retained edge labels with reduced
capacities. The equivalence holds for every residual vector, not
just the original discounted point. -/
theorem capacity_fixed_coordinates_hull_iff
    (ed : E→Finset V) (b : V→ℕ) (P : E→Prop) [DecidablePred P] (x : E→ℝ)
    (hbin : ∀ e,¬P e→x e=0 ∨ x e=1)
    (hforce : CapacityMatching ed b (capacityForcedOutside P x))
    (y : {e // P e}→ℝ) :
    (y∈CapacityLawHull (fun e : {e // P e} => ed e.1)
      (fun v => b v-projectedDegree ed (capacityForcedOutside P x) v)) ↔
      capacityExtendVec P x y∈CapacityLawHull ed b := by
  classical
  let F := capacityForcedOutside P x
  let P' := {e // P e}
  let cap (v : V) := b v-projectedDegree ed F v
  let lift (m : Finset P') := (m.image Subtype.val)∪F
  let pr (m : Finset E) := m.subtype P
  have hI (m : Finset P') (e : E) (he : P e) : e∈lift m ↔ (⟨e,he⟩ : P')∈m := by
    constructor
    · intro H
      have HF : e∉F := by simp [F,capacityForcedOutside,he]
      obtain ⟨f,hf,HE⟩ := Finset.mem_image.mp ((Finset.mem_union.mp H).resolve_right HF)
      exact (Subtype.ext HE : f=⟨e,he⟩) ▸ hf
    · intro H
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨e,he⟩,H,rfl⟩)
  have hO (m : Finset P') (e : E) (he : ¬P e) : e∈lift m ↔ x e=1 := by
    have HE : e∉m.image Subtype.val := by
      intro H
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp H
      exact he f.2
    simp [lift,F,capacityForcedOutside,HE,he]
  constructor
  · rintro ⟨p,hp,hy⟩
    refine ⟨pushWeights lift p,pushWeights_capacity_law ed b lift p hp.1 hp.2.1
      (fun m hm => (capacity_restricted_subfamily_iff ed b P x hforce m).mpr (hp.2.2 _ hm)),?_⟩
    intro e
    rw [pushWeights_marginal]
    by_cases H : P e
    · simp only [hI _ _ H,capacityExtendVec,dif_pos H]
      exact hy ⟨e,H⟩
    · rw [capacityExtendVec,dif_neg H]
      rcases hbin e H with H₀|H₁
      · simp [hO _ _ H,H₀]
      · simp only [hO _ _ H,H₁,if_true]
        exact hp.2.1
  · rintro ⟨p,hp,hy⟩
    have hProj (m : Finset E) (hm : 0<p m) : lift (pr m)=m := by
      ext e
      by_cases H : P e
      · rw [hI _ _ H]
        exact Finset.mem_subtype
      · rw [hO _ _ H]
        have HE : marginal p e=x e := by rw [hy,capacityExtendVec,dif_neg H]
        rcases hbin e H with H₀|H₁
        · have Hn := capacity_marginal_zero_mem_absurd p hp.1 m hm e (HE.trans H₀)
          simp [H₀,Hn]
        · have Hm := capacity_marginal_one_mem_required p hp.1 hp.2.1 m hm e (HE.trans H₁)
          simp [H₁,Hm]
    refine ⟨pushWeights pr p,pushWeights_capacity_law (fun e : P' => ed e.1) cap pr p hp.1 hp.2.1
      (fun m hm => (capacity_restricted_subfamily_iff ed b P x hforce (pr m)).mp (by
        change CapacityMatching ed b (lift (pr m))
        rw [hProj m hm]
        exact hp.2.2 m hm)),?_⟩
    intro e
    rw [pushWeights_marginal]
    have H : (∑ i,if e∈pr i then p i else 0)=marginal p e.1 := by
      unfold marginal
      apply Finset.sum_congr rfl
      intro i _
      simp only [pr,Finset.mem_subtype]
    rw [H,hy,capacityExtendVec,dif_pos e.2]

#print axioms capacity_fixed_coordinates_hull_iff
end
end FKS
