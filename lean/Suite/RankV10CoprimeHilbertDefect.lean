import Suite.RankV10CoprimeMinorSyzygy
import Suite.RankV10GradedCofactorMaps
import Suite.RankV10GradedMinorSyzygy
import Suite.RankV10HomogeneousScaleEquivalence
import Suite.RankV10HomogeneousThreeVariableDimension
import Suite.RankV10DeterminantalHilbertArithmetic

open scoped Matrix BigOperators
namespace PPTRank
set_option maxHeartbeats 2600000

private theorem augmented_column_in_image_has_zero_determinant
    {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin n) R) (c : Fin n → R) :
    (augmentColumn A (A *ᵥ c)).det = 0 := by
  let M := augmentColumn A (A *ᵥ c)
  let v : Fin (n+1) → R := Fin.cons 1 (-c)
  have h0 : M *ᵥ v = 0 := by
    funext i
    simp only [M,v,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,augmentColumn,Matrix.of_apply,
      Fin.cons_zero,Fin.cons_succ,mul_one,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,
      add_neg_cancel,Pi.zero_apply]
  have he := cramer_num_eq_minor_times_coordinate M v 0 h0 0
  simpa [v] using he.symm

/-- The verified maximal-minor syzygy gives the middle exactness of the
actual homogeneous matrix/cofactor sequence. The first map is injective
because a single maximal minor is nonzero. -/
theorem graded_maximal_minor_exact_sequence_coprime
    {σ : Type*} [Fintype σ] {n : ℕ} (d : ℕ)
    (A : Matrix (Fin (n+1)) (Fin n) (MvPolynomial σ ℂ))
    (hA : ∀ i k, (A i k).IsHomogeneous 1)
    (j : Fin (n+1)) (hj : (A.submatrix j.succAbove id).det ≠ 0)
    (hcop : ∀ g, Irreducible g → ¬ ∀ j : Fin (n+1), g ∣ (A.submatrix j.succAbove id).det) :
    Function.Injective (gradedLinearMatrixMul A hA d) ∧
      LinearMap.range (gradedLinearMatrixMul A hA d) = LinearMap.ker (gradedMaximalMinorMap A hA d) := by
  let P := gradedLinearMatrixMul A hA d
  let G := gradedMaximalMinorMap A hA d
  have hP : Function.Injective P := by
    intro a b h
    let v (i : Fin n) := (a i : MvPolynomial σ ℂ)
    let w (i : Fin n) := (b i : MvPolynomial σ ℂ)
    let D := A.submatrix j.succAbove id
    have he : D *ᵥ v = D *ᵥ w := by
      funext i
      exact congrArg Subtype.val (congrFun h (j.succAbove i))
    funext i
    apply Subtype.ext
    have h₁ := cramer_num_eq_minor_times_coordinate D v (D *ᵥ w) he i
    have h₂ := cramer_num_eq_minor_times_coordinate D w (D *ᵥ w) rfl i
    exact mul_left_cancel₀ hj (h₁.symm.trans h₂)
  refine ⟨hP,?_⟩
  change LinearMap.range P = LinearMap.ker G
  apply le_antisymm
  · rintro _ ⟨c,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change (gradedMaximalMinorMap A hA d (P c) : MvPolynomial σ ℂ) = 0
    rw [graded_maximal_minor_map_eq_determinant]
    exact augmented_column_in_image_has_zero_determinant A (fun i => (c i : MvPolynomial σ ℂ))
  · intro bv hb
    let b (i : Fin (n+1)) := (bv i : MvPolynomial σ ℂ)
    have hb0 : (augmentColumn A b).det = 0 := by
      rw [← graded_maximal_minor_map_eq_determinant A hA d bv]
      exact congrArg Subtype.val (LinearMap.mem_ker.mp hb)
    have hbH (i : Fin (n+1)) : (b i).IsHomogeneous (d+1) := (bv i).2
    obtain ⟨c,hc⟩ := maximal_minor_syzygy_is_polynomial_matrix_image_of_coprime A b j hj hcop hb0
    have hdeg := homogeneous_preimage_of_degree_one_polynomial_matrix d A b c j hj
      (fun i k => by simpa only [pow_one] using
        (isHomogeneous_iff_scale_all_variables 1 (A i k)).mp (hA i k))
      (fun i => (isHomogeneous_iff_scale_all_variables _ _).mp (hbH i)) hc
    refine ⟨(fun i => ⟨c i,(isHomogeneous_iff_scale_all_variables d (c i)).mpr (hdeg i)⟩),?_⟩
    funext i
    exact Subtype.ext (congrFun hc i)

/-- Actual eventual graded codimension of the signed-maximal-minor image
in three variables. This establishes the global Hilbert numerical
defect directly. Identifying it with the sum of local scheme lengths,
and proving the clean local lengths, are separate. -/
theorem three_variable_maximal_minor_graded_hilbert_defect_coprime
    {n : ℕ} (d : ℕ)
    (A : Matrix (Fin (n+1)) (Fin n) (MvPolynomial (Fin 3) ℂ))
    (hA : ∀ i k, (A i k).IsHomogeneous 1)
    (j : Fin (n+1)) (hj : (A.submatrix j.succAbove id).det ≠ 0)
    (hcop : ∀ g, Irreducible g → ¬ ∀ j : Fin (n+1), g ∣ (A.submatrix j.succAbove id).det) :
    Module.finrank ℂ ((MvPolynomial.homogeneousSubmodule (Fin 3) ℂ (d+n+1)) ⧸
      LinearMap.range (gradedMaximalMinorMap A hA d)) = (n+1).choose 2 := by
  have hF (k : ℕ) : FiniteDimensional ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ k) :=
    FiniteDimensional.of_finrank_pos (by rw [homogeneous_three_variable_finrank]; exact Nat.choose_pos (by omega))
  letI : FiniteDimensional ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ d) := hF d
  letI : FiniteDimensional ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ (d+1)) := hF (d+1)
  letI : FiniteDimensional ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ (d+n+1)) := hF (d+n+1)
  obtain ⟨hinj,hexact⟩ := graded_maximal_minor_exact_sequence_coprime d A hA j hj hcop
  have h1 := (LinearEquiv.ofInjective (gradedLinearMatrixMul A hA d) hinj).finrank_eq
  rw [hexact] at h1
  have h2 := (gradedMaximalMinorMap A hA d).finrank_range_add_finrank_ker
  have h3 := Submodule.finrank_quotient_add_finrank (LinearMap.range (gradedMaximalMinorMap A hA d))
  have hcol (k t : ℕ) [FiniteDimensional ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ k)] :
      Module.finrank ℂ (HomogeneousColumn (Fin 3) k (Fin t)) = t * (k+2).choose 2 := by
    letI : Module.Free ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ k) := Module.Free.of_divisionRing ℂ _
    let e := Pi.basis (fun _ : Fin t => Module.finBasis ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ k))
    rw [Module.finrank_eq_card_basis e,Fintype.card_sigma]
    simp only [homogeneous_three_variable_finrank,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  rw [hcol] at h1
  rw [hcol] at h2
  rw [homogeneous_three_variable_finrank] at h3
  have h4 := determinantal_hilbert_defect_arithmetic n (d+1)
  have hnm : d+1+n+2 = d+n+1+2 := by omega
  rw [hnm,show d+1+1 = d+2 by omega] at h4
  omega

#print axioms graded_maximal_minor_exact_sequence_coprime
#print axioms three_variable_maximal_minor_graded_hilbert_defect_coprime
end PPTRank
