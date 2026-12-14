import Suite.FKSStarMain

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- The one-leaf version of the manuscript's stronger overlap estimate:
the two exclusive groups are cross-intersecting off both endpoints.
Endpoint loads and the total are supplied explicitly to make the lemma
reusable for different encodings of the fourth group. -/
theorem one_leaf_overlap (edges : E → Finset V) (y : E → ℝ) (c l : V) (hcl : c ≠ l)
    (left right : Finset E) (hd : Disjoint left right) (hy : ∀ e, 0 ≤ y e)
    (hcr : ∀ e ∈ left, ∀ f ∈ right, (edges e ∩ edges f).Nonempty)
    (hl : ∀ e ∈ left, l ∉ edges e) (hr : ∀ f ∈ right, c ∉ edges f)
    (mass : ℝ) (hmc : pointMass edges y c = mass + ∑ e ∈ left, y e)
    (hml : pointMass edges y l = mass + ∑ f ∈ right, y f)
    (hmt : (∑ e, y e) = mass+(∑ e ∈ left, y e)+(∑ f ∈ right, y f)) :
    mass^2+2*(∑ e ∈ left, y e)*(∑ f ∈ right, y f) ≤ Moments edges y-(∑ e, y e)^2 := by
  let trimmed (e : E) := edges e \ ({c,l} : Finset V)
  let a := starLoad trimmed y c left
  let b := starLoad trimmed y c right
  let p (v : V) := if v = c ∨ v = l then 0 else pointMass edges y v
  let u := ∑ e ∈ left, y e
  let v := ∑ f ∈ right, y f
  have hcross : u*v ≤ ∑ z, a z*b z := by
    apply star_cross_load trimmed y c left right hy
    intro e he f hf
    obtain ⟨z,hz⟩ := hcr e he f hf
    obtain ⟨hez,hfz⟩ := Finset.mem_inter.mp hz
    have hzc : z ≠ c := fun H => hr f hf (H ▸ hfz)
    have hzl : z ≠ l := fun H => hl e he (H ▸ hez)
    exact ⟨z,by simp only [trimmed,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_insert,
      Finset.mem_singleton,hez,hfz,hzc,hzl,or_self,not_false_eq_true,and_self],hzc⟩
  have hab (z : V) : a z+b z ≤ p z := by
    by_cases hz : z = c ∨ z = l
    · rcases hz with rfl | rfl
      · simp [a,b,p,starLoad]
      · have hx (e : E) : z ∉ trimmed e := by simp [trimmed]
        simp [a,b,p,starLoad,hcl.symm,incidence,hx]
    · have hzc : z ≠ c := fun h => hz (Or.inl h)
      have hz' : z ≠ l := fun h => hz (Or.inr h)
      have his (e : E) : incidence trimmed z e = incidence edges z e := by
        simp [incidence,trimmed,hzc,hz']
      have pz : p z = pointMass edges y z := if_neg hz
      rw [pz]
      simp only [a,b,starLoad,hzc,if_false,his,←Finset.sum_union hd,pointMass]
      exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun e => incidence edges z e * y e)
        (Finset.subset_univ (left ∪ right))
        (fun e _ _ => by by_cases he : z ∈ edges e <;> simp [incidence,he,hy e])
  have hnorm : 4*(∑ z, a z*b z) ≤ ∑ z, (p z)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    have h0 : 0 ≤ a z+b z := add_nonneg (starLoad_nonneg trimmed y c left hy z)
      (starLoad_nonneg trimmed y c right hy z)
    have hp := (sq_le_sq₀ h0 (h0.trans (hab z))).mpr (hab z)
    nlinarith only [hp,sq_nonneg (a z-b z)]
  have hsum : Moments edges y = (pointMass edges y c)^2+(pointMass edges y l)^2+∑ z, (p z)^2 := by
    unfold Moments
    have hsplit (z : V) : (pointMass edges y z)^2 =
        (if z = c then (pointMass edges y c)^2 else 0)+
        (if z = l then (pointMass edges y l)^2 else 0)+(p z)^2 := by
      by_cases hzc : z = c
      · simp [hzc,hcl,p]
      · by_cases hzl : z = l
        · simp [hzl,hcl.symm,p]
        · simp [hzc,hzl,p]
    calc
      _ = ∑ z, ((if z = c then (pointMass edges y c)^2 else 0)+
          (if z = l then (pointMass edges y l)^2 else 0)+(p z)^2) :=
        Finset.sum_congr rfl (fun z _ => hsplit z)
      _ = _ := by simp [Finset.sum_add_distrib]
  change mass^2+2*u*v ≤ Moments edges y-(∑ e,y e)^2
  rw [hsum,hmc,hml,hmt]
  change mass^2+2*u*v ≤ (mass+u)^2+(mass+v)^2+(∑ z, (p z)^2)-(mass+u+v)^2
  nlinarith only [hcross,hnorm]
#print axioms one_leaf_overlap
end
end FKS
