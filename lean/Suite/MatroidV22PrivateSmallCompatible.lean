import Suite.MatroidV22PrivateChooseCompatible
import Suite.MatroidV22PrivateSecondOriginalSaving

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V : Type} [Fintype V] [DecidableEq E] [DecidableEq V]

/-- Handle the small-compatible-mass branch using actual heavy contact
coverage and disjointness: every compatible label's deficit fits within
the remainder after forced heavy zeroing. -/
theorem private_small_compatible_cost_from_forced_slots
    (A B : Finset E) (hB : B⊆A) (ed : E → Finset V) (x : E → ℝ) (hx : ∀ a,0≤x a)
    (p : V → ℝ) (hP : ∀ v,p v=rankLoad x (A.filter (fun a => v∈ed a)))
    (hp : ∀ v,p v≤1)
    (K : Finset V) (δ : V → ℝ) (hδ : ∀ v,0≤δ v) (hForce : ∀ v∈K,δ v=p v)
    (hMeet : ∀ a∈A\B,(∀ v∈ed a,1/2<p v) → (ed a∩K).Nonempty)
    (hAvoid : ∀ a∈B,Disjoint (ed a) K)
    (k : ℝ) (hTotal : (∑ v : V,δ v)≤k) :
    ∀ a∈B,(∑ v∈ed a,δ v) ≤
      k-rankLoad x A+rankLoad x B+2*(∑ a∈A,x a*(∑ v∈ed a,(1-p v))) := by
  classical
  let H := (A\B).filter (fun a => ∀ v∈ed a,1/2<p v)
  let D := A.filter (fun a => ∃ v∈ed a,p v≤1/2)
  let Λ := ∑ a∈A,x a*(∑ v∈ed a,(1-p v))
  have hD : rankLoad x D≤2*Λ := private_light_label_mass_bound A ed x p (fun a _ => hx a) hp
  have hCover : A⊆(H∪B)∪D := by
    intro a ha
    by_cases hb : a∈B
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb)
    · by_cases hh : ∀ v∈ed a,1/2<p v
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha,hb⟩,hh⟩))
      · push_neg at hh
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha,hh⟩)
  have hU (S T : Finset E) : rankLoad x (S∪T)≤rankLoad x S+rankLoad x T := by
    unfold rankLoad
    have he := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := x)
    have hn : 0≤∑ e∈S∩T,x e := Finset.sum_nonneg (fun a _ => hx a)
    linarith
  have hMass : rankLoad x A≤rankLoad x H+rankLoad x B+rankLoad x D := by
    have hh : rankLoad x A≤rankLoad x ((H∪B)∪D) :=
      Finset.sum_le_sum_of_subset_of_nonneg hCover (fun a _ _ => hx a)
    linarith only [hh,hU H B,hU (H∪B) D]
  have hCov : H⊆K.biUnion (fun v => A.filter (fun a => v∈ed a)) := by
    intro a ha
    obtain ⟨ha,hHeavy⟩ := Finset.mem_filter.mp ha
    obtain ⟨v,hv⟩ := hMeet a ha hHeavy
    exact Finset.mem_biUnion.mpr ⟨v,(Finset.mem_inter.mp hv).2,
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1,(Finset.mem_inter.mp hv).1⟩⟩
  have hForced : rankLoad x H≤∑ v∈K,δ v := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hCov (fun a _ _ => hx a)).trans
    apply (rank_load_biUnion_le x hx _ _).trans
    exact Finset.sum_le_sum (fun v hv => by rw [hForce v hv,hP])
  intro a ha
  have he := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (ed a∪K))
    (fun v _ _ => hδ v)
  rw [Finset.sum_union (hAvoid a ha)] at he
  change (∑ v∈ed a,δ v)≤k-rankLoad x A+rankLoad x B+2*Λ
  linarith only [he,hTotal,hMass,hForced,hD]

#print axioms private_small_compatible_cost_from_forced_slots
end
end MatroidBounds
