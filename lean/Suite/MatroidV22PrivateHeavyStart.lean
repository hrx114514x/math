import Suite.MatroidV10PrivateHeavyBudget

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V : Type} [Fintype V] [DecidableEq E] [DecidableEq V]

/-- Starting objective on the actual heavy subfamily: clipping
light labels loses at most 2Λ, and the product losses at most Λ. -/
theorem private_near_heavy_monomial_start
    (A : Finset E) (ed : E → Finset V) (x : E → ℝ) (p : V → ℝ)
    (hx : ∀ a∈A,0≤x a) (hp : ∀ v,0≤p v ∧ p v≤1) :
    let H := A.filter (fun a => ∀ v∈ed a,1/2<p v)
    let Λ := ∑ a∈A,x a*(∑ v∈ed a,(1-p v))
    rankLoad x A-3*Λ ≤ ∑ a∈H,x a*(∏ v∈ed a,p v) := by
  classical
  let H := A.filter (fun a => ∀ v∈ed a,1/2<p v)
  let D := A.filter (fun a => ∃ v∈ed a,p v≤1/2)
  let Λ := ∑ a∈A,x a*(∑ v∈ed a,(1-p v))
  have hD : rankLoad x D≤2*Λ :=
    private_light_label_mass_bound A ed x p hx (fun v => (hp v).2)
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
  have hClip : rankLoad x H-(∑ a∈H,x a*(∏ v∈ed a,p v))≤Λ := by
    simp only [rankLoad,← Finset.sum_sub_distrib]
    have hs : (∑ a∈H,x a*(∑ v∈ed a,(1-p v)))≤Λ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun a ha _ => mul_nonneg (hx a ha) (Finset.sum_nonneg (fun v _ => sub_nonneg.mpr (hp v).2)))
    apply le_trans _ hs
    apply Finset.sum_le_sum
    intro a ha
    rw [← mul_one_sub]
    apply mul_le_mul_of_nonneg_left _ (hx a (Finset.mem_filter.mp ha).1)
    simpa using private_product_coordinate_loss (ed a) (fun _ => (1:ℝ)) p
      (fun v => (hp v).1) (fun _ => le_rfl) (fun v => (hp v).2)
  change rankLoad x A-3*Λ ≤ _
  linarith only [hClip,hD,hMass]

#print axioms private_near_heavy_monomial_start
end
end MatroidBounds
