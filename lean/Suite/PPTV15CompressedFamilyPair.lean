import Suite.PPTV15CompressionPairTransfer
import Suite.PPTV15RationalCompressionCoordinates

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {A B D I : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype I]
variable [DecidableEq A] [DecidableEq B] [DecidableEq D]

theorem compressed_family_pair_bound (E : Matrix D A ℂ)
    (U : I→Submodule ℂ (D→ℂ)) (P : I→Matrix D D ℂ) (Q : I→Matrix A A ℂ) (V : I→Matrix B B ℂ)
    (hp : ∀ i,(P i).IsHermitian) (hi : ∀ i,P i*P i=P i)
    (hq : ∀ i,(Q i).IsHermitian) (hqi : ∀ i,Q i*Q i=Q i)
    (hf : ∀ i v,v∈U i → P i*ᵥv=v)
    (hc : ∀ i v,Q i*ᵥv=v → E*ᵥv∈U i) (hv : ∀ i,(V i).PosSemidef) :
    ∃ g : ℝ, 0≤g ∧ ∀ (X : Matrix (D×B) (D×B) ℂ) (K : ℝ), X.PosSemidef → 0≤K →
      (∀ i,(((P i ⊗ₖ V i)*X).trace).re≤K) →
      (∀ i,(((Q i ⊗ₖ V i)*firstCompression E X).trace).re≤g*K) := by
  classical
  let s (i : I) := entryMass (E*Q i*Eᴴ)
  have s0 (i : I) : 0≤s i := entryMass_nonneg _
  let g := ∑ i,s i
  refine ⟨g,Finset.sum_nonneg (fun i _ => s0 i),fun X K hX hK hXK i => ?_⟩
  have hh : P i*(E*Q i)=E*Q i := by
    ext d j
    have e : Q i*ᵥ(fun z => Q i z j)=fun z => Q i z j := by
      have f : Q i*ᵥPi.single j 1=(fun z => Q i z j) := Matrix.mulVec_single_one _ _
      rw [← f,Matrix.mulVec_mulVec,hqi]
    have h := congrFun (hf i _ (hc i _ e)) d
    exact (by simpa only [Matrix.mulVec_mulVec,Matrix.mul_apply,Matrix.mulVec,dotProduct] using h)
  have h := firstCompression_pair_bound E X (Q i) (V i) (P i) (hq i) (hv i) (hp i) (hi i) hh hX
  exact h.trans ((mul_le_mul_of_nonneg_left (hXK i) (s0 i)).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => s0 j) (Finset.mem_univ i)) hK))

#print axioms compressed_family_pair_bound
end
end LeanSuite.PPTSlot
