import Suite.RankV10MaximalMinorSyzygy
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open scoped BigOperators Matrix
namespace PPTRank
set_option maxHeartbeats 2300000

open MvPolynomial

/-- Determinants of square homogeneous degree-one matrices are homogeneous
of the expected degree. -/
theorem determinant_of_homogeneous_linear_forms
    {σ : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ))
    (hA : ∀ i j, (A i j).IsHomogeneous 1) : A.det.IsHomogeneous n := by
  classical
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro s _
  have hprod := IsHomogeneous.prod Finset.univ (fun i => A (s i) i) (fun _ => 1)
    (fun i _ => hA (s i) i)
  have hp : (∏ i, A (s i) i).IsHomogeneous n := by simpa using hprod
  have hs : (↑(↑(Equiv.Perm.sign s) : ℤ) : MvPolynomial σ ℂ).IsHomogeneous 0 := by
    simpa only [map_intCast] using (MvPolynomial.isHomogeneous_C (σ := σ) (↑(↑(Equiv.Perm.sign s) : ℤ) : ℂ))
  simpa only [zero_add] using hs.mul hp

/-- Homogeneous polynomial column space used by the graded
maximal-minor presentation. -/
abbrev HomogeneousColumn (σ : Type*) (d : ℕ) (I : Type*) :=
  I → MvPolynomial.homogeneousSubmodule σ ℂ d

/-- Rectangular multiplication by a degree-one matrix, with grading. -/
noncomputable def gradedLinearMatrixMul
    {σ : Type*} {n : ℕ} (A : Matrix (Fin (n+1)) (Fin n) (MvPolynomial σ ℂ))
    (hA : ∀ i j, (A i j).IsHomogeneous 1) (d : ℕ) :
    HomogeneousColumn σ d (Fin n) →ₗ[ℂ] HomogeneousColumn σ (d+1) (Fin (n+1)) where
  toFun c i := ⟨(A *ᵥ (fun j => (c j : MvPolynomial σ ℂ))) i, by
    change (∑ j, A i j * (c j : MvPolynomial σ ℂ)).IsHomogeneous (d+1)
    apply IsHomogeneous.sum
    intro j _
    rw [add_comm]
    exact (hA i j).mul (c j).2⟩
  map_add' c b := by
    funext i
    apply Subtype.ext
    change (∑ j, A i j * ((c j : MvPolynomial σ ℂ) + (b j : MvPolynomial σ ℂ))) =
      (∑ j, A i j * (c j : MvPolynomial σ ℂ)) + (∑ j, A i j * (b j : MvPolynomial σ ℂ))
    simp only [mul_add,Finset.sum_add_distrib]
  map_smul' a c := by
    funext i
    apply Subtype.ext
    change (∑ j, A i j * (a • (c j : MvPolynomial σ ℂ))) =
      a • (∑ j, A i j * (c j : MvPolynomial σ ℂ))
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_eq_C_mul,smul_eq_C_mul]
    ring

/-- Graded signed-maximal-minor map, with the target degree reflected
in its codomain. -/
noncomputable def gradedMaximalMinorMap
    {σ : Type*} {n : ℕ} (A : Matrix (Fin (n+1)) (Fin n) (MvPolynomial σ ℂ))
    (hA : ∀ i j, (A i j).IsHomogeneous 1) (d : ℕ) :
    HomogeneousColumn σ (d+1) (Fin (n+1)) →ₗ[ℂ]
      MvPolynomial.homogeneousSubmodule σ ℂ (d+n+1) := by
  let f (i : Fin (n+1)) := (-1 : MvPolynomial σ ℂ)^(i:ℕ) * (A.submatrix i.succAbove id).det
  have hf (i : Fin (n+1)) : (f i).IsHomogeneous n := by
    have hd := determinant_of_homogeneous_linear_forms (A.submatrix i.succAbove id)
      (fun j k => hA (i.succAbove j) k)
    have hs : ((-1 : MvPolynomial σ ℂ)^(i:ℕ)).IsHomogeneous 0 := by
      simpa only [map_pow,map_neg,map_one] using
        (MvPolynomial.isHomogeneous_C (σ := σ) ((-1:ℂ)^(i:ℕ)))
    simpa only [zero_add] using hs.mul hd
  refine {
    toFun := fun c => ⟨∑ i, (c i : MvPolynomial σ ℂ)*f i,?_⟩
    map_add' := ?_
    map_smul' := ?_
  }
  · apply IsHomogeneous.sum
    intro i _
    have h := (c i).2
    change (c i : MvPolynomial σ ℂ).IsHomogeneous (d+1) at h
    convert h.mul (hf i) using 1 <;> omega
  · intro c b
    apply Subtype.ext
    change (∑ i, ((c i : MvPolynomial σ ℂ)+(b i : MvPolynomial σ ℂ))*f i) =
      (∑ i, (c i : MvPolynomial σ ℂ)*f i) + (∑ i, (b i : MvPolynomial σ ℂ)*f i)
    simp only [add_mul,Finset.sum_add_distrib]
  · intro a c
    apply Subtype.ext
    change (∑ i, (a • (c i : MvPolynomial σ ℂ))*f i) =
      a • (∑ i, (c i : MvPolynomial σ ℂ)*f i)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_C_mul,smul_eq_C_mul]
    ring

/-- The graded map is exactly the actual augmented determinant. -/
theorem graded_maximal_minor_map_eq_determinant
    {σ : Type*} {n : ℕ} (A : Matrix (Fin (n+1)) (Fin n) (MvPolynomial σ ℂ))
    (hA : ∀ i j, (A i j).IsHomogeneous 1) (d : ℕ)
    (c : HomogeneousColumn σ (d+1) (Fin (n+1))) :
    (gradedMaximalMinorMap A hA d c : MvPolynomial σ ℂ) =
      (augmentColumn A (fun i => (c i : MvPolynomial σ ℂ))).det := by
  rw [Matrix.det_succ_column_zero]
  change (∑ i, (c i : MvPolynomial σ ℂ) *
      ((-1 : MvPolynomial σ ℂ)^(i:ℕ) * (A.submatrix i.succAbove id).det)) = _
  apply Finset.sum_congr rfl
  intro i _
  have he : (augmentColumn A (fun i => (c i : MvPolynomial σ ℂ))).submatrix i.succAbove Fin.succ =
      A.submatrix i.succAbove id := by ext; rfl
  rw [he]
  change (c i : MvPolynomial σ ℂ) * ((-1 : MvPolynomial σ ℂ)^(i:ℕ) * _) =
    (-1 : MvPolynomial σ ℂ)^(i:ℕ) * (c i : MvPolynomial σ ℂ) * _
  ring

#print axioms determinant_of_homogeneous_linear_forms
#print axioms graded_maximal_minor_map_eq_determinant
end PPTRank
