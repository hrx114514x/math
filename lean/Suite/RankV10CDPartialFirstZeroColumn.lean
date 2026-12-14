import Suite.RankMatrixGram

namespace PPTRank
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 600000

theorem psd_zero_diagonal_zero_column {P : Type} [Fintype P] [DecidableEq P]
    (X : Matrix P P ℂ) (h : X.PosSemidef) (i : P) (hi : X i i=0) :
    ∀ j,X j i=0 := by
  let u : P→ℂ := Pi.single i 1
  have hu : star u=u := by
    funext j
    by_cases e : j=i <;> simp [u,Pi.single_apply,e]
  have hp : star u ⬝ᵥ (X *ᵥ u)=0 := by
    rw [hu]
    change (Pi.single i (1:ℂ)) ⬝ᵥ (X*ᵥPi.single i 1)=0
    rw [Matrix.mulVec_single_one,single_dotProduct,one_mul,Matrix.transpose_apply,hi]
  have z := (h.dotProduct_mulVec_zero_iff u).mp hp
  intro j
  have eq := congrFun z j
  simpa only [u,Matrix.mulVec_single_one,Matrix.transpose_apply,Pi.zero_apply] using eq

/-- Source of CD's off-block equations. A zero column of the actual
Gram factor kills the crossed, not just ordinary, Gram coefficient
in every positive partial-transpose-supported perturbation. -/
theorem partial_first_supported_zero_column_cross
    {I J R : Type} [Fintype I] [Fintype J] [Fintype R]
    (C : Matrix R (I×J) ℂ) (H G : Matrix R R ℂ)
    (eq : partialFirst (Cᴴ*H*C)=Cᴴ*G*C) (hG : (Cᴴ*G*C).PosSemidef)
    (a : I) (b : J) (hz : ∀ r,C r (a,b)=0) :
    ∀ s w, (Cᴴ*H*C) (a,w) (s,b)=0 := by
  classical
  have d : (Cᴴ*G*C) (a,b) (a,b)=0 := by
    rw [←eq]
    change (Cᴴ*H*C) (a,b) (a,b)=0
    simp only [Matrix.mul_apply,hz,mul_zero,Finset.sum_const_zero]
  have zero := psd_zero_diagonal_zero_column (Cᴴ*G*C) hG (a,b) d
  intro s w
  have t := zero (s,w)
  rwa [←eq] at t

end PPTRank

#print axioms PPTRank.psd_zero_diagonal_zero_column
#print axioms PPTRank.partial_first_supported_zero_column_cross

