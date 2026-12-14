import Suite.RankV10BinaryPencilCofactors
namespace PPTRank
open scoped Matrix BigOperators Polynomial
set_option maxHeartbeats 3800000

/-- Degree saturation of the common cofactor factor fixes a single
genuine annihilator for both coefficient matrices of a tall pencil. -/
theorem saturated_common_cofactor_factor_gives_fixed_pencil_annihilator
    {n : ℕ} (U V : Matrix (Fin (n+1)) (Fin n) ℂ) (p : ℂ[X])
    (hdeg : p.natDegree=n) (hp : p≠0)
    (hdiv : ∀ i, p∣signedTallMaximalMinors (affinePolynomialPencil U V) i)
    (hd : ∀ i, (signedTallMaximalMinors (affinePolynomialPencil U V) i).natDegree≤n)
    (hn : ∃ i, signedTallMaximalMinors (affinePolynomialPencil U V) i≠0) :
    ∃ a : Fin (n+1)→ℂ, a≠0 ∧ Uᵀ *ᵥ a=0 ∧ Vᵀ *ᵥ a=0 := by
  classical
  let A := affinePolynomialPencil U V
  let f := signedTallMaximalMinors A
  choose q hq using hdiv
  have deg (i : Fin (n+1)) : (q i).natDegree≤0 := by
    by_cases hz : q i=0
    · simp [hz]
    · have H := hd i
      rw [hq i,Polynomial.natDegree_mul hp hz,hdeg] at H
      omega
  let a (i : Fin (n+1)) := (q i).coeff 0
  have hqa (i : Fin (n+1)) : q i=Polynomial.C (a i) := Polynomial.eq_C_of_natDegree_le_zero (deg i)
  have hf (i : Fin (n+1)) : f i=p*Polynomial.C (a i) := (hq i).trans (congrArg (p*·) (hqa i))
  have ha : a≠0 := by
    obtain ⟨i,hi⟩ := hn
    intro h0
    apply hi
    change f i=0
    rw [hf,show a i=0 from congrFun h0 i,Polynomial.C_0,mul_zero]
  have hKer (j : Fin n) : ∑ i, A i j*Polynomial.C (a i)=0 := by
    have H := congrFun (signed_tall_maximal_minors_kernel A) j
    change (∑ i,A i j*f i)=0 at H
    simp_rw [hf,mul_left_comm (A _ _) p _,←Finset.mul_sum] at H
    exact (mul_eq_zero.mp H).resolve_left hp
  have hcoeff0 (j : Fin n) : (∑ i,A i j*Polynomial.C (a i)).coeff 0=(Uᵀ *ᵥ a) j := by
    rw [Polynomial.finset_sum_coeff]
    apply Finset.sum_congr rfl
    intro i _
    simp [A,affinePolynomialPencil,Polynomial.coeff_mul_C,Polynomial.coeff_X_mul]
  have hcoeff1 (j : Fin n) : (∑ i,A i j*Polynomial.C (a i)).coeff 1=(Vᵀ *ᵥ a) j := by
    rw [Polynomial.finset_sum_coeff]
    apply Finset.sum_congr rfl
    intro i _
    simp [A,affinePolynomialPencil,Polynomial.coeff_mul_C,Polynomial.coeff_X_mul]
  refine ⟨a,ha,funext (fun j => ?_),funext (fun j => ?_)⟩
  · rw [←hcoeff0,hKer,Polynomial.coeff_zero]
    rfl
  · rw [←hcoeff1,hKer,Polynomial.coeff_zero]
    rfl
#print axioms saturated_common_cofactor_factor_gives_fixed_pencil_annihilator
end PPTRank
