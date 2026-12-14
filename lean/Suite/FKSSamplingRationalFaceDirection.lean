import Suite.FKSSamplingTightBoundary

namespace FKS
open scoped BigOperators Matrix
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
attribute [local instance] Classical.propDecidable
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

theorem sampling_rational_null_direction (Q : Matrix I E ℚ) (d : E→ℝ)
    (hd : d≠0) (hD : (Q.map (Rat.castHom ℝ))*ᵥ d=0) :
    ∃ u : E→ℚ,u≠0 ∧ Q*ᵥ u=0 := by
  classical
  let A := Q.map (Rat.castHom ℝ)
  let M : Matrix E E ℝ := Aᴴ*A
  let N : Matrix E E ℚ := Qᵀ*Q
  have hMD : M*ᵥ d=0 := by
    unfold M
    rw [← Matrix.mulVec_mulVec,hD,Matrix.mulVec_zero]
  have hDet : M.det=0 := by
    by_cases H : M.det=0
    · exact H
    · have HC := (Matrix.mulVec_injective_iff_isUnit).mpr ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr H))
      exact False.elim (hd (HC (hMD.trans (Matrix.mulVec_zero M).symm)))
  have hTrans : Aᴴ=Qᵀ.map (Rat.castHom ℝ) := by
    ext i j
    simp [A,Matrix.conjTranspose,Matrix.transpose,Matrix.map_apply]
  have hMN : M=N.map (Rat.castHom ℝ) := by
    unfold M N
    rw [hTrans]
    ext i j
    exact (RingHom.map_matrix_mul Qᵀ Q i j (Rat.castHom ℝ)).symm
  have hDetN : N.det=0 := by
    have H : (N.det:ℝ)=0 := (Rat.cast_det N).trans (hMN.symm ▸ hDet)
    exact_mod_cast H
  have hSing : ¬Function.Injective N.mulVec := by
    intro H
    have HE := (Matrix.isUnit_iff_isUnit_det N).mp (Matrix.mulVec_injective_iff_isUnit.mp H)
    exact HE.ne_zero hDetN
  obtain ⟨p,q,hEq,hNe⟩ := Function.not_injective_iff.mp hSing
  let u := p-q
  have HU : u≠0 := fun H=>hNe (sub_eq_zero.mp H)
  have HNu : N*ᵥ u=0 := by
    unfold u
    rw [Matrix.mulVec_sub,hEq,sub_self]
  let v (e : E) : ℝ := u e
  have HMu : M*ᵥ v=0 := by
    rw [hMN]
    funext e
    have H := RingHom.map_mulVec (Rat.castHom ℝ) N u e
    rw [HNu] at H
    simpa [v,Function.comp_apply] using H.symm
  have Hnorm : dotProduct (star (A*ᵥ v)) (A*ᵥ v)=0 := by
    have H := congrArg (dotProduct (star v)) HMu
    dsimp only [M] at H
    rwa [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose,star_star,dotProduct_zero] at H
  have HA : A*ᵥ v=0 := by
    funext i
    have H0 : (A*ᵥ v) i*(A*ᵥ v) i=0 := by
      apply le_antisymm _ (mul_self_nonneg _)
      have H := Finset.single_le_sum
        (f:=fun j=>(A*ᵥ v) j*(A*ᵥ v) j) (fun j _=>mul_self_nonneg _) (Finset.mem_univ i)
      simpa [dotProduct,Pi.star_apply,star_trivial] using H.trans_eq Hnorm
    exact (mul_eq_zero.mp H0).elim id id
  refine ⟨u,HU,?_⟩
  funext i
  have H := RingHom.map_mulVec (Rat.castHom ℝ) Q u i
  change (↑((Q*ᵥ u) i):ℝ)=(A*ᵥ v) i at H
  rw [HA] at H
  change (↑((Q*ᵥ u) i):ℝ)=0 at H
  change (Q*ᵥu) i=0
  exact_mod_cast H

#print axioms sampling_rational_null_direction
end
end FKS
