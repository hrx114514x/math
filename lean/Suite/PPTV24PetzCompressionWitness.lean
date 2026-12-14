import Suite.PPTV24PetzMatrix
import Suite.PPTV24PetzRoot
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalL)
noncomputable section
variable {R A : Type} [Fintype R] [DecidableEq R] [Nonempty R] [Fintype A] [DecidableEq A] [Nonempty A]
local notation "H" => Matrix (R×A) (R×A) ℂ

theorem petz_compression_witness (ρ σ : H) (p : ρ.PosDef) (s : σ.PosDef) :
    let q := petz_marginal_strict ρ p
    ∃ K : Matrix ((R×A)×(R×A)) (R×R) ℂ,
      Kᴴ*K=1 ∧ Kᴴ*relativeModularMatrix ρ σ*K=relativeModularMatrix (marginalL ρ) (marginalL σ) ∧
      K*ᵥhsVector q.posSemidef.sqrt=hsVector p.posSemidef.sqrt := by
  dsimp only
  let q := petz_marginal_strict ρ p
  let S := p.posSemidef.sqrt
  let T := q.posSemidef.sqrt
  let N := T⁻¹
  obtain ⟨hs,ss,_,_,hρ⟩ := petz_root_inverse_lemmas ρ p
  obtain ⟨ht,tt,ku,inv,_⟩ := petz_root_inverse_lemmas (marginalL ρ) q
  change T.IsHermitian at ht
  change T*T=marginalL ρ at tt
  change IsUnit T.det at ku
  change (marginalL ρ)⁻¹=N*N at inv
  have hn : N.IsHermitian := ht.inv
  have l : T*N=1 := Matrix.mul_nonsing_inv T ku
  have r : N*T=1 := Matrix.nonsing_inv_mul T ku
  have hnr : N*marginalL ρ*N=1 := by
    rw [←tt,←Matrix.mul_assoc N T T,r,Matrix.one_mul,l]
  refine ⟨hsRectMatrix (petzLiftLinear N S), petz_isometry_matrix ρ S N hs ss hn hnr,
    petz_modular_matrix ρ σ S N hs hρ hn inv.symm,?_⟩
  change hsRectMatrix (petzLiftLinear N S)*ᵥhsVector T=hsVector S
  rw [hsRectMatrix_apply]
  apply congrArg hsVector
  change liftReference (T*N)*S=S
  rw [l,show liftReference (1:Matrix R R ℂ)=1 from Matrix.one_kronecker_one,Matrix.one_mul]

#print axioms petz_compression_witness
end
end LeanSuite.PPTSlot
