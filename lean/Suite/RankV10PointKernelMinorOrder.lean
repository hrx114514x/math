import Suite.RankV10MinorVanishingIdealPower
import Suite.RankV10AffineJetInterpolation
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace PPTRank
open scoped Matrix BigOperators
open MvPolynomial
set_option maxHeartbeats 2300000

/-- The nullity k of an evaluated pencil forces all its maximal minors
into the kth power of the actual affine point ideal. A basis of the
kernel is extended and the corresponding constant column change is
proved invertible in the polynomial ring. -/
theorem maximal_minor_ideal_le_affine_point_power_of_kernel
    {σ : Type*} {n : ℕ} (A : Matrix (Fin (n+1)) (Fin n) (MvPolynomial σ ℂ))
    (x : σ → ℂ) :
    signedMaximalMinorIdeal A ≤ (affineJetPointIdeal x) ^
      Module.finrank ℂ (LinearMap.ker (A.map (MvPolynomial.eval x)).mulVecLin) := by
  classical
  let N := (A.map (MvPolynomial.eval x)).mulVecLin
  let K := LinearMap.ker N
  let k := Module.finrank ℂ K
  let e := Module.finBasis ℂ K
  let v : Fin k → (Fin n → ℂ) := fun i => e i
  have hli : LinearIndependent ℂ v := e.linearIndependent.map' K.subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hs : LinearIndepOn ℂ id (Set.range v) := hli.linearIndepOn_id
  let U := hs.extend (Set.subset_univ _)
  let b₀ : Basis U ℂ (Fin n → ℂ) := Basis.extend hs
  letI : Finite U := b₀.linearIndependent.finite
  letI : Fintype U := Fintype.ofFinite U
  have hn : Fintype.card U = n := by
    rw [← Module.finrank_eq_card_basis b₀,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  let f := Fintype.equivFinOfCardEq hn
  let b := b₀.reindex f
  let j (i : Fin k) : Fin n := f ⟨v i,hs.subset_extend (Set.subset_univ _) (Set.mem_range_self i)⟩
  have hj : Function.Injective j := by
    intro i l h
    apply hli.injective
    exact congrArg (fun a : U => (a : Fin n → ℂ)) (f.injective h)
  have hbij (i : Fin k) : b (j i) = v i := by
    rw [Basis.reindex_apply]
    have he : f.symm (j i) = ⟨v i,hs.subset_extend (Set.subset_univ _) (Set.mem_range_self i)⟩ := f.symm_apply_apply _
    rw [he]
    exact Basis.extend_apply_self hs _
  let S : Finset (Fin n) := Finset.univ.image j
  have hS : S.card = k := by rw [Finset.card_image_of_injective _ hj,Finset.card_univ,Fintype.card_fin]
  let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => b j i
  have hP : IsUnit P := Matrix.mulVec_surjective_iff_isUnit.mp (fun y => ⟨b.equivFun y,by
    ext i
    simp only [P,Matrix.mulVec,dotProduct,Matrix.of_apply]
    have hh := congrArg (fun q : Fin n → ℂ => q i) (b.sum_equivFun y)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
    rw [← hh]
    apply Finset.sum_congr rfl
    intro l _
    exact mul_comm _ _⟩)
  letI : Invertible P := hP.invertible
  let P' := (MvPolynomial.C : ℂ →+* MvPolynomial σ ℂ).mapMatrix P
  letI : Invertible P' := Invertible.map (MvPolynomial.C : ℂ →+* MvPolynomial σ ℂ).mapMatrix P
  change signedMaximalMinorIdeal A ≤ (affineJetPointIdeal x)^k
  rw [← hS]
  apply maximal_minors_mem_ideal_power_after_column_change _ A P' S
  intro r j' hj'
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj'
  change MvPolynomial.eval x ((A*P') r (j i)) = 0
  have he : N (v i) = 0 := (e i).2
  rw [← hbij i] at he
  have h := congrFun he r
  change (∑ a, MvPolynomial.eval x (A r a) * b (j i) a) = 0 at h
  rw [Matrix.mul_apply,map_sum,← h]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul]
  change eval x (A r l) * eval x (C (b (j i) l)) = eval x (A r l) * b (j i) l
  rw [MvPolynomial.eval_C]

#print axioms maximal_minor_ideal_le_affine_point_power_of_kernel
end PPTRank
