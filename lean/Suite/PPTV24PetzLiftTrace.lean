import Suite.PPTV15RealTraceProducts
import Suite.PPTV22LinkMarginals
namespace LeanSuite.PPTSlot
open LeanSuite.GlueV10 (marginalL)
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
local notation "M" => Matrix R R ℂ
local notation "H" => Matrix (R×A) (R×A) ℂ

def liftReference (X : M) : H := X⊗ₖ(1:Matrix A A ℂ)

theorem liftReference_mul (X Y : M) : liftReference (A:=A) (X*Y)=liftReference X*liftReference Y := by
  unfold liftReference
  rw [←Matrix.mul_kronecker_mul,one_mul]
theorem liftReference_conjTranspose (X : M) : (liftReference (A:=A) X)ᴴ=liftReference Xᴴ := by
  unfold liftReference
  rw [kronecker_conjTranspose_explicit,Matrix.conjTranspose_one]
theorem liftReference_trace_marginal (X : M) (Z : H) :
    (liftReference X*Z).trace=(X*marginalL Z).trace := by
  unfold liftReference
  rw [trace_pair_identity_bobMarginal,bobMarginal_eq_marginalL]

def petzLiftMat (T : M) (S : H) (X : M) : H := liftReference (X*T)*S

theorem petz_lift_trace_isometry (ρ S : H) (N : M)
    (hs : S.IsHermitian) (ss : S*S=ρ) (hn : N.IsHermitian)
    (hnr : N*marginalL ρ*N=1) (X Y : M) :
    ((petzLiftMat N S X)ᴴ*petzLiftMat N S Y).trace=(Xᴴ*Y).trace := by
  let F := liftReference (A:=A) (N*Xᴴ*Y*N)
  have e : (petzLiftMat N S X)ᴴ*petzLiftMat N S Y=S*F*S := by
    simp only [petzLiftMat,Matrix.conjTranspose_mul,hs.eq,liftReference_conjTranspose,hn.eq,F,
      liftReference_mul]
    simp only [Matrix.mul_assoc]
  rw [e,Matrix.trace_mul_comm _ S,←Matrix.mul_assoc,ss,Matrix.trace_mul_comm ρ,
    liftReference_trace_marginal]
  change (N*Xᴴ*Y*N*marginalL ρ).trace=_
  calc
    _ = (N*((Xᴴ*Y)*(N*marginalL ρ))).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.trace_mul_comm N,Matrix.mul_assoc,hnr,Matrix.mul_one]

theorem petz_lift_modular_trace (ρ σ S : H) (N : M)
    (hs : S.IsHermitian) (hρ : S*ρ⁻¹*S=1) (hn : N.IsHermitian) (X Y : M) :
    ((petzLiftMat N S X)ᴴ*(σ*petzLiftMat N S Y*ρ⁻¹)).trace =
      (Xᴴ*(marginalL σ*Y*(N*N))).trace := by
  let U := liftReference (A:=A) (N*Xᴴ)
  let V := liftReference (A:=A) (Y*N)
  have e : (petzLiftMat N S X)ᴴ*(σ*petzLiftMat N S Y*ρ⁻¹)=
      S*(U*σ*V)*(S*ρ⁻¹) := by
    simp only [petzLiftMat,Matrix.conjTranspose_mul,hs.eq,liftReference_conjTranspose,hn.eq,U,V]
    simp only [Matrix.mul_assoc]
  rw [e,Matrix.mul_assoc S,Matrix.trace_mul_comm S,Matrix.mul_assoc (U*σ*V),hρ,Matrix.mul_one]
  rw [Matrix.trace_mul_comm (U*σ) V,←Matrix.mul_assoc V U σ]
  change ((liftReference (Y*N)*liftReference (N*Xᴴ))*σ).trace=_
  rw [←liftReference_mul,liftReference_trace_marginal]
  calc
    _ = (Y*(N*N)*Xᴴ*marginalL σ).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.mul_assoc (Y*(N*N)) Xᴴ,Matrix.trace_mul_comm (Y*(N*N)) (Xᴴ*marginalL σ)]
      simp only [Matrix.mul_assoc]

#print axioms petz_lift_trace_isometry
#print axioms petz_lift_modular_trace
end
end LeanSuite.PPTSlot
