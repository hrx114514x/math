import Suite.PPTV15EntryContract
import Suite.PPTV15LabelProjector
import Mathlib.Data.Matrix.Kronecker

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {L D Y : Type} [Fintype L] [Fintype D] [Fintype Y]
variable [DecidableEq L] [DecidableEq D] [DecidableEq Y]
local notation "J" => Matrix (L×D) (L×D) ℂ
local notation "R" => Matrix (D×Y) (D×Y) ℂ
local notation "K" => Matrix ((L×D)×(D×Y)) ((L×D)×(D×Y)) ℂ
local notation "E" => Matrix ((L×D)×(D×Y)) (L×Y) ℂ

theorem kronecker_conjTranspose_explicit {A B : Type} (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    (X ⊗ₖ Y)ᴴ=Xᴴ ⊗ₖ Yᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply,Matrix.kronecker_apply,star_mul',mul_comm]

theorem kronecker_psd_explicit {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (X : Matrix A A ℂ) (Y : Matrix B B ℂ) (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (X ⊗ₖ Y).PosSemidef := by
  let A₀ := hX.sqrt
  let B₀ := hY.sqrt
  have a : A₀ᴴ*A₀=X := by
    rw [(show A₀ᴴ=A₀ from hX.posSemidef_sqrt.isHermitian)]
    simpa [A₀,pow_two] using hX.sq_sqrt
  have b : B₀ᴴ*B₀=Y := by
    rw [(show B₀ᴴ=B₀ from hY.posSemidef_sqrt.isHermitian)]
    simpa [B₀,pow_two] using hY.sq_sqrt
  have e : (A₀ ⊗ₖ B₀)ᴴ * (A₀ ⊗ₖ B₀)=X ⊗ₖ Y := by
    rw [kronecker_conjTranspose_explicit,← Matrix.mul_kronecker_mul,a,b]
  rw [← e]
  exact Matrix.posSemidef_conjTranspose_mul_self _

def contractSlice (d : D) : E :=
  LeanSuite.GlueV10.coordinateSlice (fun p : L×Y => ((p.1,d),(d,p.2)))

theorem two_coordinateSlices (M : K) (d e : D) :
    (contractSlice d)ᴴ*M*contractSlice e =
      M.submatrix (fun p : L×Y => ((p.1,d),(d,p.2))) (fun p : L×Y => ((p.1,e),(e,p.2))) := by
  unfold contractSlice LeanSuite.GlueV10.coordinateSlice
  conv_rhs =>
    rw [(by simp : M=1*M*1),Matrix.submatrix_mul (he₂ := Function.bijective_id),
      Matrix.submatrix_mul (he₂ := Function.bijective_id),Matrix.submatrix_id_id]
  simp [Matrix.conjTranspose_submatrix]

theorem entryContract_congruence (X : J) (Y : R) :
    entryContract X Y =
      (∑ d, contractSlice d : E)ᴴ*(X ⊗ₖ Y)*(∑ d, contractSlice d) := by
  have e : (∑ d, contractSlice d : E)ᴴ*(X ⊗ₖ Y)*(∑ d, contractSlice d) =
      ∑ d, ∑ e, (contractSlice d)ᴴ*(X ⊗ₖ Y)*contractSlice e := by
    simp only [Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum]
    exact Finset.sum_comm
  rw [e]
  simp_rw [two_coordinateSlices]
  ext i j
  simp [entryContract,Matrix.submatrix_apply,Matrix.kronecker_apply,Matrix.sum_apply]

/-- Actual CP and output-PPT closure of the finite Choi contraction,
obtained by positive tensor product and an explicit contraction
congruence. -/
theorem entryContract_psd (X : J) (Y : R) (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (entryContract X Y).PosSemidef := by
  rw [entryContract_congruence]
  exact (kronecker_psd_explicit X Y hX hY).conjTranspose_mul_mul_same _

#print axioms entryContract_psd
end
end LeanSuite.PPTSlot
