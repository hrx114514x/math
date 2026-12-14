import Suite.MatroidV10PrivateLineDerivative
import Suite.MatroidV10PrivateCurvature
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V : Type} [DecidableEq V]

def privateGroupMixed (A : Finset E) (vars : E → Finset V) (w : E → ℝ)
    (x : V → ℝ) (i j : V) : ℝ :=
  ∑ a ∈ A.filter (fun a => i∈vars a ∧ j∈vars a),
    w a*(∏ b ∈ ((vars a).erase i).erase j,x b)

/-- The actual second derivative of each group polynomial is exactly
its mixed-slot matrix on the moving support. -/
theorem private_group_hessian_support
    (A : Finset E) (vars : E → Finset V) (w : E → ℝ)
    (x z : V → ℝ) (S : Finset V) (hSupp : ∀ v,v∉S → z v=0) (t : ℝ) :
    (∑ a ∈ A,w a*privateAffineProductDeriv2 (vars a) x z t) =
      ∑ i ∈ S,∑ j ∈ S.erase i,
        privateGroupMixed A vars w (fun v => x v+t*z v) i j*z i*z j := by
  classical
  let P (a : E) (i j : V) := privateAffineProduct (((vars a).erase i).erase j) x z t
  have hSwap (a : E) :
      w a*privateAffineProductDeriv2 (vars a) x z t =
      ∑ i ∈ S,∑ j ∈ S.erase i,
        if i∈vars a ∧ j∈vars a then w a*P a i j*z i*z j else 0 := by
    unfold privateAffineProductDeriv2
    simp only [Finset.mul_sum]
    let U := vars a∩S
    have hRestrict : (∑ i ∈ vars a,∑ j ∈ (vars a).erase i,
        w a*(P a i j*z j*z i)) =
        ∑ i ∈ U,∑ j ∈ (vars a).erase i,w a*(P a i j*z j*z i) := by
      symm
      apply Finset.sum_subset (show U⊆vars a from Finset.inter_subset_left)
      intro i hi hni
      have hz : z i=0 := hSupp i (fun hs => hni (Finset.mem_inter.mpr ⟨hi,hs⟩))
      simp [hz]
    rw [hRestrict]
    have hU : U=S.filter (fun i => i∈vars a) := by
      ext i
      simp [U,and_comm]
    rw [hU,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i∈vars a
    · simp only [if_pos hi,true_and]
      let B := (S.erase i).filter (fun j => j∈vars a)
      have hB : B⊆(vars a).erase i := by
        intro j hj
        obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h1).1,h2⟩
      have hCut : (∑ j ∈ B,w a*(P a i j*z j*z i)) =
          ∑ j ∈ (vars a).erase i,w a*(P a i j*z j*z i) := by
        apply Finset.sum_subset hB
        intro j hj hn
        have hz : z j=0 := hSupp j (fun hmem => hn
          (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,hmem⟩,
            (Finset.mem_erase.mp hj).2⟩))
        simp [hz]
      rw [← hCut,show B=(S.erase i).filter (fun j => j∈vars a) from rfl,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j∈vars a <;> simp [hi,hj] <;> ring
    · simp [hi]
  simp_rw [hSwap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  unfold privateGroupMixed
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : i∈vars a ∧ j∈vars a <;> simp [h,privateAffineProduct,P]

#print axioms private_group_hessian_support
end
end MatroidBounds
