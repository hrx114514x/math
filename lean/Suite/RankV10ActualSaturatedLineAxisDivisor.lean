import Suite.RankV10DistinctLineRootBudget
import Suite.RankV10MaximalMinorExtraVanishing
import Suite.RankV10ActualPencilLineBudget
namespace PPTRank
set_option maxHeartbeats 2500000
open scoped Polynomial Matrix BigOperators
private theorem one_variable_linear_pencil_minor_degree {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) :
    (affinePolynomialPencil U V).det.natDegree ≤ n := by
  classical
  rw [Matrix.det_apply']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e _
  have hsign : (↑(↑(Equiv.Perm.sign e) : ℤ) : ℂ[X]).natDegree = 0 := by
    rw [show (↑(↑(Equiv.Perm.sign e) : ℤ) : ℂ[X]) =
      Polynomial.C (↑(↑(Equiv.Perm.sign e) : ℤ) : ℂ) by simp,Polynomial.natDegree_C]
  apply (Polynomial.natDegree_mul_le).trans
  rw [hsign,zero_add]
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ i : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro i _
      apply (Polynomial.natDegree_add_le _ _).trans
      refine max_le_iff.mpr ⟨by simp [affinePolynomialPencil],?_⟩
      exact Polynomial.natDegree_mul_le.trans (by simp)
    _ = n := by simp

private theorem restrict_pencil_affine_line_is_univariate
    {B F I J : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    [Fintype I] [DecidableEq I] [Finite J]
    (b : Basis I ℂ B) (f : Basis J ℂ F) (T U V : B →ₗ[ℂ] F) (u v : Fin 2 → ℂ) :
    (affineCoordinatePencil b f T U V).map (restrictAffineLinePolynomial u v) =
      affinePolynomialPencil (LinearMap.toMatrix b f (T+u 0 • U+u 1 • V))
        (LinearMap.toMatrix b f (v 0 • U+v 1 • V)) := by
  apply Matrix.ext
  intro i j
  simp only [affineCoordinatePencil,affinePolynomialPencil,Matrix.of_apply,Matrix.map_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_mul,restrictAffineLinePolynomial,
    MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',LinearMap.toMatrix_apply,LinearMap.add_apply,
    LinearMap.smul_apply,map_smul,Finsupp.add_apply,Finsupp.smul_apply]
  ring


/-- The literal nonvertical affine line has the expected principal restriction kernel. -/
theorem affine_graph_restriction_kernel (a b : ℂ)
    (f : MvPolynomial (Fin 2) ℂ)
    (h : restrictAffineLinePolynomial ![0,a] ![1,b] f = 0) :
    (MvPolynomial.X (1 : Fin 2) -
      (MvPolynomial.C a + MvPolynomial.X (0 : Fin 2)*MvPolynomial.C b)) ∣ f := by
  classical
  let R := MvPolynomial (Fin 2) ℂ
  let L : R := MvPolynomial.X 1-(MvPolynomial.C a+MvPolynomial.X 0*MvPolynomial.C b)
  let I : Ideal R := Ideal.span {L}
  let Q := Ideal.Quotient.mk I
  let S : ℂ[X] →+* R ⧸ I :=
    Polynomial.eval₂RingHom (Q.comp MvPolynomial.C) (Q (MvPolynomial.X 0))
  have hL : Q L=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have he : Q (MvPolynomial.X 1)= Q (MvPolynomial.C a)+Q (MvPolynomial.X 0)*Q (MvPolynomial.C b) := by
    simpa [L,map_sub,map_add,map_mul,sub_eq_zero] using hL
  have hm : S.comp (restrictAffineLinePolynomial ![0,a] ![1,b]) = Q := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [S,restrictAffineLinePolynomial,RingHom.comp_apply] <;> rfl
    · intro i
      fin_cases i
      · simp [S,restrictAffineLinePolynomial,RingHom.comp_apply] <;> rfl
      · simpa [S,restrictAffineLinePolynomial,RingHom.comp_apply] using ((congrArg (Q (MvPolynomial.C a) + ·) (mul_comm (Q (MvPolynomial.C b)) (Q (MvPolynomial.X 0)))).trans he.symm)
  have hf : Q f=0 := by
    rw [←hm,RingHom.comp_apply,h,map_zero]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hf)
#print axioms affine_graph_restriction_kernel
/-- A saturated line through the actual nullity nodes divides the
cofactor of every axis represented in at least one of their evaluated ranges. -/
theorem actual_saturated_affine_graph_divides_axis_cofactor
    {J : Type*} [Fintype J] {n : ℕ} (a b : ℂ) (t : J → ℂ)
    (ht : Function.Injective t)
    (A : Matrix (Fin (n+1)) (Fin n) (MvPolynomial (Fin 2) ℂ))
    (i : Fin (n+1))
    (hdeg : (restrictAffineLinePolynomial ![0,a] ![1,b] (signedTallMaximalMinors A i)).natDegree ≤ n)
    (hsat : n ≤ ∑ j, Module.finrank ℂ (LinearMap.ker
      (A.map (MvPolynomial.eval (![0,a]+t j • ![1,b]))).mulVecLin))
    (haxis : ∃ j, Pi.single i (1:ℂ) ∈ LinearMap.range
      (A.map (MvPolynomial.eval (![0,a]+t j • ![1,b]))).mulVecLin) :
    (MvPolynomial.X (1 : Fin 2) -
      (MvPolynomial.C a + MvPolynomial.X (0 : Fin 2)*MvPolynomial.C b)) ∣
        signedTallMaximalMinors A i := by
  classical
  obtain ⟨j₀,hj₀⟩ := haxis
  let x (j : J) : Fin 2 → ℂ := ![0,a]+t j • ![1,b]
  let k (j : J) := Module.finrank ℂ (LinearMap.ker (A.map (MvPolynomial.eval (x j))).mulVecLin)
  let k' (j : J) := k j + if j=j₀ then 1 else 0
  have hord (j : J) : signedTallMaximalMinors A i ∈ (affineJetPointIdeal (x j))^(k' j) := by
    by_cases h : j=j₀
    · subst j
      simpa [k',k,x] using affine_nullity_cofactor_axis_in_evaluated_range_has_extra_order A
        (![0,a]+t j₀ • ![1,b]) i hj₀
    · have H := maximal_minor_ideal_le_affine_point_power_of_kernel A (x j)
        (show signedTallMaximalMinors A i ∈ signedMaximalMinorIdeal A from Ideal.subset_span ⟨i,rfl⟩)
      simpa [k',h,k] using H
  have Hsum : (∑ j, k' j) = (∑ j,k j)+1 := by simp [k',Finset.sum_add_distrib]
  apply affine_graph_restriction_kernel
  by_contra hn
  have H := distinct_affine_line_orders_le_restriction_degree ![0,a] ![1,b] t ht k'
    (signedTallMaximalMinors A i) hn hord
  rw [Hsum] at H
  exact (Nat.not_succ_le_self _ ((Nat.succ_le_succ hsat).trans (H.trans hdeg)))
#print axioms actual_saturated_affine_graph_divides_axis_cofactor
/-- In a literal affine-coordinate pencil the input degree bound is automatic. -/
theorem actual_affine_coordinate_saturated_line_divides_axis_cofactor
    {B F J : Type*} [Fintype J] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup F] [Module ℂ F] {n : ℕ}
    (e : Basis (Fin n) ℂ B) (f : Basis (Fin (n+1)) ℂ F)
    (T U V : B →ₗ[ℂ] F) (a b : ℂ) (t : J → ℂ) (ht : Function.Injective t)
    (i : Fin (n+1))
    (hsat : n ≤ ∑ j, Module.finrank ℂ (LinearMap.ker
      ((affineCoordinatePencil e f T U V).map
        (MvPolynomial.eval (![0,a]+t j • ![1,b]))).mulVecLin))
    (haxis : ∃ j, Pi.single i (1:ℂ) ∈ LinearMap.range
      ((affineCoordinatePencil e f T U V).map
        (MvPolynomial.eval (![0,a]+t j • ![1,b]))).mulVecLin) :
    (MvPolynomial.X (1 : Fin 2) -
      (MvPolynomial.C a + MvPolynomial.X (0 : Fin 2)*MvPolynomial.C b)) ∣
        signedTallMaximalMinors (affineCoordinatePencil e f T U V) i := by
  classical
  apply actual_saturated_affine_graph_divides_axis_cofactor a b t ht _ i _ hsat haxis
  change (restrictAffineLinePolynomial ![0,a] ![1,b]
    ((-1 : MvPolynomial (Fin 2) ℂ)^(i:ℕ) *
      ((affineCoordinatePencil e f T U V).submatrix i.succAbove id).det)).natDegree ≤ n
  rw [map_mul,map_pow,map_neg,map_one,RingHom.map_det]
  apply Polynomial.natDegree_mul_le.trans
  simp only [Polynomial.natDegree_pow,Polynomial.natDegree_neg,Polynomial.natDegree_one,
    mul_zero,zero_add]
  change (((affineCoordinatePencil e f T U V).map
    (restrictAffineLinePolynomial ![0,a] ![1,b])).submatrix i.succAbove id).det.natDegree ≤ n
  rw [restrict_pencil_affine_line_is_univariate]
  exact one_variable_linear_pencil_minor_degree _ _
#print axioms actual_affine_coordinate_saturated_line_divides_axis_cofactor
end PPTRank
