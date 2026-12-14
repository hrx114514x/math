import Suite.RankV10CleanKoszulLocalizedCoordinateGLReindexed
import Suite.RankV10KoszulCleanBlockGL
import Suite.RankV10KoszulCleanBlockIdeal
import Suite.RankV10ActualKoszulHomogeneousIdealAnnihilation
import Suite.RankV10ActualKoszulEquationIdealGLInvariant
namespace PPTRank
open scoped Matrix BigOperators

/-- Genuine local stalk primitive for a clean coordinate block:
either low wedge degree (exactness) or multiplication by an actual
normal-ideal element (annihilation) gives an actual homogeneous
Koszul boundary of the original equation list. -/
theorem clean_local_koszul_actual_block_primitive
    {K T J R S : Type*} [Fintype K] [Fintype T] [Fintype J]
    [LinearOrder (K⊕T)] [LinearOrder J] [DecidableEq K]
    [CommRing R] [CommRing S] [NoZeroDivisors S] [CharZero S]
    (M : Submonoid (MvPolynomial (K⊕T) R))
    [Algebra (MvPolynomial (K⊕T) R) S] [IsLocalization M S]
    (inject : Function.Injective (algebraMap (MvPolynomial (K⊕T) R) S))
    (w : J→S) (E : (J→S)≃ₗ[S](K⊕T→S))
    (A : Matrix K K S) (B : Matrix T K S) (hA : IsUnit A.det)
    (x : K→S)
    (hx : ∀ i,x i=algebraMap (MvPolynomial (K⊕T) R) S (MvPolynomial.X (Sum.inl i)))
    (hTop : ∀ i,(E w) (Sum.inl i)=(A *ᵥ x) i)
    (hBottom : ∀ i,(E w) (Sum.inr i)=(B *ᵥ x) i)
    (p : ℕ) (c : Finset J→S) (degree : ∀ s,s.card≠p→c s=0)
    (closed : ∀ s,weightedKoszulDifferential w c s=0) (ell : S)
    (mode : (p < Fintype.card K ∧ ell=1) ∨ ell∈Ideal.span (Set.range x)) :
    ∃ e : Finset J→S,(∀ s,s.card+1≠p→e s=0) ∧
      ∀ s,weightedKoszulDifferential w e s=ell*c s := by
  classical
  letI : DecidableEq (K⊕T) := LinearOrder.toDecidableEq
  rcases mode with ⟨hp,rfl⟩|hIdeal
  · obtain ⟨F,hF⟩ := actual_koszul_clean_block_unit_jacobian_has_normalizing_GL
      A B hA x (E w) hTop hBottom
    let U : Finset (K⊕T) := Finset.univ.image Sum.inl
    have hU : U.card=Fintype.card K := by
      unfold U
      rw [Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_univ]
    have hW : (E.trans F) w=
        fun i => if i∈U then algebraMap (MvPolynomial (K⊕T) R) S (MvPolynomial.X i) else 0 := by
      change F (E w)=_
      rw [hF]
      funext i
      cases i with
      | inl i => simp [U,hx]
      | inr i => simp [U]
    cases p with
    | zero =>
      have hC := clean_koszul_localized_GL_normal_zero_degree_cycle_eq_zero_reindexed
        M inject U (by rw [hU]; exact hp) w (E.trans F) hW c degree closed
      refine ⟨0,(fun _ _ => rfl),?_⟩
      intro k
      simp [weightedKoszulDifferential,hC]
    | succ n =>
      have hp' : n+1 < U.card := by rw [hU]; exact hp
      obtain ⟨z,hz,hE⟩ := clean_koszul_localized_GL_normal_coordinates_exact_reindexed
        M inject U n hp' w (E.trans F) hW c degree closed
      refine ⟨z,fun s hs => hz s (by omega),?_⟩
      intro s
      rw [one_mul,hE s]
  · apply actual_weighted_koszul_equation_ideal_annihilates_homogeneous_cocycles w c closed p degree ell
    rw [←ideal_span_invariant_under_invertible_equation_rows E w,
      clean_koszul_local_block_equation_ideal_eq_normal A B hA x (E w) hTop hBottom]
    exact hIdeal

/-- Outside the actual zero locus, a unit equation makes every
multiplication-by-a-function on the local homogeneous Koszul complex
a boundary, without a rank restriction. -/
theorem actual_koszul_unit_equation_gives_all_homogeneous_primitives
    {J S : Type*} [Fintype J] [LinearOrder J] [CommRing S]
    (w : J→S) (i : J) (hw : IsUnit (w i))
    (p : ℕ) (c : Finset J→S) (deg : ∀ s,s.card≠p→c s=0)
    (closed : ∀ s,weightedKoszulDifferential w c s=0) (ell : S) :
    ∃ e : Finset J→S,(∀ s,s.card+1≠p→e s=0) ∧
      ∀ s,weightedKoszulDifferential w e s=ell*c s := by
  apply actual_weighted_koszul_equation_ideal_annihilates_homogeneous_cocycles w c closed p deg ell
  have hf : w i∈Ideal.span (Set.range w) := Ideal.subset_span ⟨i,rfl⟩
  rw [Ideal.eq_top_of_isUnit_mem _ hf hw]
  exact Submodule.mem_top

#print axioms clean_local_koszul_actual_block_primitive
#print axioms actual_koszul_unit_equation_gives_all_homogeneous_primitives
end PPTRank
