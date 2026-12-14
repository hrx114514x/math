import Suite.MatroidV22PrivateHeavyStart
import Suite.MatroidV22PrivateClippedRounding

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V : Type} [Fintype V] [DecidableEq E] [DecidableEq V]

/-- If a prescribed label contacts all retained-heavy original
candidates, forcing those slots to zero charges their entire mass. -/
theorem private_forced_heavy_contact_cost
    (A : Finset E) (ed : E → Finset V) (x : E → ℝ) (hx : ∀ a∈A,0≤x a)
    (p : V → ℝ) (hP : ∀ v,p v=rankLoad x (A.filter (fun a => v∈ed a)))
    (hp : ∀ v,p v≤1)
    (K : Finset V) (z : V → ℝ) (hz : ∀ v∈K,z v=0)
    (hMeet : ∀ a∈A,(∀ v∈ed a,1/2<p v) → (ed a∩K).Nonempty) :
    rankLoad x A-2*(∑ a∈A,x a*(∑ v∈ed a,(1-p v)))≤
      ∑ v∈K,(p v-z v) := by
  classical
  let H := A.filter (fun a => ∀ v∈ed a,1/2<p v)
  let D := A.filter (fun a => ∃ v∈ed a,p v≤1/2)
  have hD := private_light_label_mass_bound A ed x p hx hp
  have hUnion : H∪D=A := by
    ext a
    simp only [H,D,Finset.mem_filter,Finset.mem_union]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro ha
      by_cases h : ∀ v∈ed a,1/2<p v
      · exact Or.inl ⟨ha,h⟩
      · push_neg at h
        exact Or.inr ⟨ha,h⟩
  have hDis : Disjoint H D := by
    rw [Finset.disjoint_left]
    intro a ha hd
    obtain ⟨v,hv,h⟩ := (Finset.mem_filter.mp hd).2
    exact (not_lt_of_ge h) ((Finset.mem_filter.mp ha).2 v hv)
  have hMass : rankLoad x A=rankLoad x H+rankLoad x D := by
    unfold rankLoad
    rw [← hUnion,Finset.sum_union hDis]
  have hCover : H⊆K.biUnion (fun v => A.filter (fun a => v∈ed a)) := by
    intro a ha
    obtain ⟨ha,hHeavy⟩ := Finset.mem_filter.mp ha
    obtain ⟨v,hv⟩ := hMeet a ha hHeavy
    exact Finset.mem_biUnion.mpr ⟨v,(Finset.mem_inter.mp hv).2,
      Finset.mem_filter.mpr ⟨ha,(Finset.mem_inter.mp hv).1⟩⟩
  have hUnionA : (K.biUnion (fun v => A.filter (fun a => v∈ed a)))⊆A := by
    intro a ha
    obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp ha
    exact (Finset.mem_filter.mp hv).1
  let x' (e : E) := if e∈A then x e else 0
  have hx' (e : E) : 0≤x' e := by by_cases he : e∈A <;> simp [x',he,hx]
  have hAgree (S : Finset E) (hS : S⊆A) : rankLoad x S=rankLoad x' S :=
    Finset.sum_congr rfl (fun e he => by simp [x',hS he])
  have hQ : rankLoad x H≤∑ v∈K,p v := by
    rw [hAgree H (Finset.filter_subset _ _)]
    apply (Finset.sum_le_sum_of_subset_of_nonneg hCover (fun e _ _ => hx' e)).trans
    apply (rank_load_biUnion_le x' hx' _ _).trans
    exact Finset.sum_le_sum (fun v _ => by rw [← hAgree _ (Finset.filter_subset _ _),hP])
  have hZeq : (∑ v∈K,(p v-z v))=∑ v∈K,p v :=
    Finset.sum_congr rfl (fun v hv => by rw [hz v hv,sub_zero])
  change rankLoad x D≤2*(∑ a∈A,x a*(∑ v∈ed a,(1-p v))) at hD
  linarith only [hMass,hD,hQ,hZeq]

/-- Pin down the Section 4 two-label residual deficit. The argument
uses actual disjoint sets of forced-zero slots and cannot double
charge one slot for both prescribed labels. -/
theorem private_two_prescribed_other_deficit
    (Vg K L : Finset V) (hK : K⊆Vg) (hL : L⊆Vg) (hDis : Disjoint K L)
    (d W Λ : ℝ) (deficit : V → ℝ) (hDef : ∀ v,0≤deficit v)
    (hMass : (∑ v : V,deficit v)≤2*(d+1))
    (hDK : W-2*Λ≤∑ v∈K,deficit v) (hDL : W-2*Λ≤∑ v∈L,deficit v) :
    (∑ v∈Finset.univ\Vg, deficit v) ≤2*(d+1-W+2*Λ) := by
  classical
  have hd : Disjoint (K∪L) (Finset.univ\Vg) := by
    rw [Finset.disjoint_left]
    intro v hv hO
    exact (Finset.mem_sdiff.mp hO).2 (Finset.union_subset hK hL hv)
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ((K∪L)∪(Finset.univ\Vg)))
    (fun v _ _ => hDef v)
  rw [Finset.sum_union hd,Finset.sum_union hDis] at hh
  linarith only [hh,hMass,hDK,hDL]

#print axioms private_forced_heavy_contact_cost
#print axioms private_two_prescribed_other_deficit
end
end MatroidBounds
