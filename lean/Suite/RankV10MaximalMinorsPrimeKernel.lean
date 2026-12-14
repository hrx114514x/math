import Suite.RankV10RectangularFieldNonzeroMinor
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
namespace PPTRank
open scoped Matrix
set_option maxHeartbeats 1800000

/-- Clear the actual fraction-field denominators in a kernel modulo
a prime divisor of all full-column minors. The lifted polynomial
vector has at least one coordinate surviving modulo that divisor. -/
theorem all_maximal_minors_divisible_gives_nontrivial_kernel_mod_prime
    {R I J : Type*} [CommRing R] [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J R) (p : R) (hp : Prime p)
    (divides : ∀ j : J ↪ I,p∣(A.submatrix j id).det) :
    ∃ b : J→R,(∃ i,¬p∣b i) ∧ ∀ i,p∣(A *ᵥ b) i := by
  classical
  let P : Ideal R := Ideal.span {p}
  letI : P.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let Q := R⧸P
  let K := FractionRing Q
  let q : R→+*Q := Ideal.Quotient.mk P
  let f := algebraMap Q K
  let F := f.comp q
  let M := A.map F
  have hp0 : q p=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hF0 : F p=0 := by change f (q p)=0; rw [hp0,map_zero]
  have hDet (j : J ↪ I) : (M.submatrix j id).det=0 := by
    have H := F.map_det (A.submatrix j id)
    change F (A.submatrix j id).det=(M.submatrix j id).det at H
    rw [←H]
    obtain ⟨b,hb⟩ := divides j
    rw [hb,map_mul,hF0,zero_mul]
  have hN : ¬Function.Injective M.mulVec := fun H => by
    obtain ⟨j,hj⟩ := injective_rectangular_field_matrix_has_nonzero_maximal_minor M H
    exact hj (hDet j)
  obtain ⟨c,hc,hker⟩ : ∃ c : J→K,c≠0 ∧ M.mulVec c=0 := by
    by_contra! H
    apply hN
    intro u v huv
    apply sub_eq_zero.mp
    apply Classical.byContradiction
    intro ne
    apply H (u-v) ne
    change M.mulVecLin (u-v)=0
    rw [map_sub,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,huv,sub_self]
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors Q) c
  choose w hw using hd
  have hW (i : J) : f (w i)=f (d:Q)*c i := by
    simpa [f,Algebra.smul_def] using hw i
  have hDen : IsUnit (f (d:Q)) := IsLocalization.map_units K d
  have hsurvive : ∃ i,w i≠0 := by
    apply Classical.byContradiction
    intro H
    apply hc
    funext i
    have z : w i=0 := Classical.byContradiction (fun ne => H ⟨i,ne⟩)
    have H' := hW i
    rw [z,map_zero] at H'
    exact (mul_eq_zero.mp H'.symm).resolve_left hDen.ne_zero
  have hZ (i : I) : ((A.map q)*ᵥ w) i=0 := by
    apply IsFractionRing.injective Q K
    rw [RingHom.map_mulVec,map_zero]
    change (M *ᵥ (fun j => f (w j))) i=0
    simp_rw [hW]
    have H : M *ᵥ (fun j => f (d:Q)*c j)=f (d:Q) • (M *ᵥ c) := by
      simpa only [Pi.smul_apply,smul_eq_mul] using (Matrix.mulVec_smul M (f (d:Q)) c)
    rw [H,hker,smul_zero]
    rfl
  have hsurj : Function.Surjective q := Ideal.Quotient.mk_surjective
  choose b hb using (fun j => hsurj (w j))
  refine ⟨b,?_,?_⟩
  · obtain ⟨i,hi⟩ := hsurvive
    refine ⟨i,fun HD => hi ?_⟩
    rw [←hb]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr HD)
  · intro i
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q ((A *ᵥ b) i)=0
    rw [RingHom.map_mulVec]
    change (A.map q *ᵥ (fun j => q (b j))) i=0
    simp_rw [hb]
    exact hZ i

#print axioms all_maximal_minors_divisible_gives_nontrivial_kernel_mod_prime
end PPTRank
