import Suite.PPTV15ChoiRealization

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- For the actual fixed input-first convention, a PSD Choi matrix
is realized by literal Kraus matrices, including the needed conjugate. -/
theorem mapFromChoi_kraus (X : Matrix (A×B) (A×B) ℂ) (hX : X.PosSemidef) :
    ∃ K : A×B→Matrix B A ℂ, ∀ M : Matrix A A ℂ,
      mapFromChoi X M=∑ k,K k*M*(K k)ᴴ := by
  let E := hX.sqrt
  have e : Eᴴ*E=X := by
    rw [(show Eᴴ=E from hX.posSemidef_sqrt.isHermitian)]
    exact hX.sqrt_mul_self
  let K (k : A×B) : Matrix B A ℂ := fun b a => star (E k (a,b))
  refine ⟨K,fun M => ?_⟩
  ext b b'
  simp only [mapFromChoi,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,Matrix.sum_apply]
  nth_rw 1 [← e]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,K,star_star,Finset.mul_sum,Finset.sum_mul]
  let f (i j : A) (k : A×B) := M i j * (star (E k (i,b)) * E k (j,b'))
  change (∑ i, ∑ j, ∑ k, f i j k)=_
  calc
    _ = ∑ i, ∑ k, ∑ j, f i j k := Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ k, ∑ i, ∑ j, f i j k := Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ i, f i j k := Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      dsimp [f]
      ring

theorem kraus_amplification_PSD (K : A×B→Matrix B A ℂ)
    (X : Matrix (E×A) (E×A) ℂ) (hX : X.PosSemidef) :
    (∑ k : A×B, ((1:Matrix E E ℂ) ⊗ₖ K k)*X*((1:Matrix E E ℂ) ⊗ₖ K k)ᴴ).PosSemidef := by
  classical
  let f (k : A×B) := ((1:Matrix E E ℂ) ⊗ₖ K k)*X*((1:Matrix E E ℂ) ⊗ₖ K k)ᴴ
  have hp (k : A×B) : (f k).PosSemidef := by
    simpa only [f,Matrix.conjTranspose_conjTranspose] using
      hX.conjTranspose_mul_mul_same (((1:Matrix E E ℂ) ⊗ₖ K k)ᴴ)
  suffices ∀ s : Finset (A×B), (∑ k∈s,f k).PosSemidef from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Matrix.PosSemidef.zero : (0 : Matrix (E×B) (E×B) ℂ).PosSemidef)
  | insert k s hk ih => rw [Finset.sum_insert hk]; exact (hp k).add ih

#print axioms mapFromChoi_kraus
#print axioms kraus_amplification_PSD
end
end LeanSuite.PPTSlot
