import Suite.RankV10ActualLaurentGridSupport
namespace PPTRank
open scoped BigOperators

def segreLaurentBasisExp {I : Type*} [DecidableEq I] (i : I) : I→ℤ :=
  fun j => if j=i then 1 else 0

private theorem segre_basis_exp_sum {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    (∑ j,segreLaurentBasisExp i j)=1 := by simp [segreLaurentBasisExp]

/-- Actual bilinear defining section with its finite Laurent coordinate
expression. -/
noncomputable def segreCoordinateBilinearSection {I J R : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommRing R]
    (c : I→J→R) : SegreLaurentRing I J R :=
  ∑ i,∑ j,AddMonoidAlgebra.single (segreLaurentBasisExp i,segreLaurentBasisExp j) (c i j)

/-- A true first-coordinate section used after adapting the first basis
to a hyperplane. -/
noncomputable def segreFirstCoordinate {I J R : Type*} [DecidableEq I] [CommRing R]
    (i : I) : SegreLaurentRing I J R :=
  AddMonoidAlgebra.single (segreLaurentBasisExp i,0) 1

theorem segre_laurent_bilinear_section_nonnegative_bidegree
    {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommRing R]
    (c : I→J→R) (a : SegreLaurentExponent I J) (ha : a∈(segreCoordinateBilinearSection c).support) :
    (∀ i,0≤a.1 i) ∧ (∀ j,0≤a.2 j) ∧
      (∑ i,a.1 i)=1 ∧ (∑ j,a.2 j)=1 := by
  classical
  have h := Finsupp.mem_support_iff.mp ha
  change (∑ i,∑ j,AddMonoidAlgebra.single (segreLaurentBasisExp i,segreLaurentBasisExp j) (c i j)) a≠0 at h
  rw [Finsupp.finset_sum_apply] at h
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finsupp.finset_sum_apply] at hi
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have H : a=(segreLaurentBasisExp i,segreLaurentBasisExp j) :=
    Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr hj))
  rw [H]
  refine ⟨fun _ => ?_,fun _ => ?_,segre_basis_exp_sum i,segre_basis_exp_sum j⟩ <;>
    simp [segreLaurentBasisExp] <;> split_ifs <;> norm_num

theorem segre_first_coordinate_power_nonzero_and_bidegree
    {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq I] [CommRing R] [Nontrivial R]
    (i : I) (n : ℕ) :
    (segreFirstCoordinate (I:=I) (J:=J) (R:=R) i)^n≠0 ∧
    ∀ a∈((segreFirstCoordinate (I:=I) (J:=J) (R:=R) i)^n).support,
      (∀ k,0≤a.1 k) ∧ (∀ k,0≤a.2 k) ∧ (∑ k,a.1 k)=(n:ℤ) ∧ (∑ k,a.2 k)=0 := by
  classical
  let b : SegreLaurentExponent I J := (segreLaurentBasisExp i,0)
  have hEq : (segreFirstCoordinate (I:=I) (J:=J) (R:=R) i)^n=
      AddMonoidAlgebra.single (n • b) 1 := by
    change (AddMonoidAlgebra.single b (1:R))^n=_
    rw [AddMonoidAlgebra.single_pow,one_pow]
  rw [hEq]
  constructor
  · intro H
    have hF := congrArg (fun f : SegreLaurentRing I J R => f (n • b)) H
    simpa [AddMonoidAlgebra.single] using hF
  · intro a ha
    have H : a=n • b := Finset.mem_singleton.mp (Finsupp.support_single_subset ha)
    subst a
    change (∀ k,0≤n • segreLaurentBasisExp i k) ∧ (∀ k,0≤n • (0:ℤ)) ∧
      (∑ k,n • segreLaurentBasisExp i k)=(n:ℤ) ∧ (∑ _k : J,n • (0:ℤ))=0
    refine ⟨fun k => ?_,by simp,?_,by simp⟩
    · simp [segreLaurentBasisExp] <;> split_ifs <;> norm_num
    · rw [←Finset.smul_sum,segre_basis_exp_sum]
      simp

#print axioms segre_laurent_bilinear_section_nonnegative_bidegree
#print axioms segre_first_coordinate_power_nonzero_and_bidegree
end PPTRank
