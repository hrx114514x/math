import Suite.FKSSamplingPlaneKernelAssemble

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
attribute [local instance] Classical.propDecidable
variable {I J : Type} [Fintype I] [Fintype J]

theorem gain_plane_residual_fill (w : I→ℝ) (d : J→ℝ) (q : I→J→ℝ) (Free : I→Prop)
    (hw : ∀ i,0≤w i) (hq : ∀ i j,0≤q i j)
    (hq1 : ∀ i,(∑ j,q i j)≤1)
    (hFree : ∀ i,Free i→∀ j,q i j=0)
    (hD : ∀ j,(∑ i,w i*q i j)≤d j)
    (hTot : (∑ j,d j)≤(∑ i,∑ j,w i*q i j)+(∑ i,if Free i then w i else 0)) :
    ∃ Q : I→J→ℝ,
      (∀ i j,0≤Q i j) ∧ (∀ i,(∑ j,Q i j)≤1) ∧
      (∀ i j,0<Q i j→0<q i j∨Free i) ∧
      ∀ j,(∑ i,w i*Q i j)=d j := by
  classical
  let Z := ∑ i,if Free i then w i else 0
  let d' (j : J) := d j-(∑ i,w i*q i j)
  have hq0 (j : J) : 0≤d' j := sub_nonneg.mpr (hD j)
  have Z0 : 0≤Z := Finset.sum_nonneg (fun i _=>by split <;> simp [hw])
  have H : (∑ j,d' j)≤Z := by
    unfold d'
    rw [Finset.sum_sub_distrib,Finset.sum_comm (f:=fun j i=>w i*q i j)]
    exact sub_le_iff_le_add.mpr (hTot.trans_eq (add_comm _ _))
  by_cases HZ : 0<Z
  · let Q (i : I) (j : J) := if Free i then d' j/Z else q i j
    refine ⟨Q,?_,?_,?_,?_⟩
    · intro i j
      unfold Q
      split
      · exact div_nonneg (hq0 j) Z0
      · exact hq i j
    · intro i
      by_cases HF : Free i
      · simp only [Q,HF,if_true,← Finset.sum_div]
        exact (div_le_one HZ).mpr H
      · simpa only [Q,HF,if_false] using hq1 i
    · intro i j H
      by_cases HF : Free i
      · exact Or.inr HF
      · exact Or.inl (by simpa only [Q,HF,if_false] using H)
    · intro j
      have Hpoint (i : I) : w i*Q i j=w i*q i j+(if Free i then w i else 0)*(d' j/Z) := by
        by_cases HF : Free i <;> simp [Q,HF,hFree]
      simp_rw [Hpoint]
      rw [Finset.sum_add_distrib,← Finset.sum_mul]
      change (∑ i,w i*q i j)+Z*(d' j/Z)=d j
      rw [show Z*(d' j/Z)=d' j by field_simp]
      unfold d'
      ring
  · have HE : Z=0 := le_antisymm (le_of_not_gt HZ) Z0
    refine ⟨q,hq,hq1,fun i j H=>Or.inl H,?_⟩
    intro j
    have HJ := Finset.single_le_sum (s:=(Finset.univ : Finset J)) (fun j _=>hq0 j) (Finset.mem_univ j)
    have h : d' j=0 := le_antisymm (HJ.trans (H.trans_eq HE)) (hq0 j)
    exact (sub_eq_zero.mp h).symm

#print axioms gain_plane_residual_fill
end
end FKS
