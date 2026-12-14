import Suite.PPTV15SeparablePostcompose

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

def swapParties (X : Matrix (A×B) (A×B) ℂ) : Matrix (B×A) (B×A) ℂ :=
  X.submatrix Prod.swap Prod.swap

theorem swapParties_involutive (X : Matrix (A×B) (A×B) ℂ) :
    swapParties (swapParties X)=X := by ext ⟨i,j⟩ ⟨a,b⟩; rfl

theorem swapParties_psd (X : Matrix (A×B) (A×B) ℂ) (hX : X.PosSemidef) :
    (swapParties X).PosSemidef := by
  exact hX.submatrix _

theorem swapParties_productSeparable (X : Matrix (A×B) (A×B) ℂ) (hX : productSeparable X) :
    productSeparable (swapParties X) := by
  obtain ⟨n,a,b,w,hw,rfl⟩ := hX
  have h := productSeparable_of_finite_sum (I:=Fin n) b a w hw
  have e : swapParties (∑ i,(w i:ℂ)•pairOuter (prodVec (a i) (b i)) (prodVec (a i) (b i)))=
      ∑ i,(w i:ℂ)•pairOuter (prodVec (b i) (a i)) (prodVec (b i) (a i)) := by
    ext i j
    simp only [swapParties,Matrix.submatrix_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,pairOuter,prodVec]
    apply Finset.sum_congr rfl
    intro x _
    simp only [star_mul',Prod.fst_swap,Prod.snd_swap]
    ring
  rw [e]
  exact h

theorem swapParties_entryContract (X : Matrix (A×B) (A×B) ℂ) (Y : Matrix (B×C) (B×C) ℂ) :
    swapParties (entryContract X Y)=entryContract (swapParties Y) (swapParties X) := by
  ext i j
  simp only [swapParties,entryContract,Matrix.of_apply,Matrix.submatrix_apply]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  exact mul_comm _ _

theorem productSeparable_entryContract_left (X : Matrix (A×B) (A×B) ℂ)
    (Y : Matrix (B×C) (B×C) ℂ) (hX : X.PosSemidef) (hY : productSeparable Y) :
    productSeparable (entryContract X Y) := by
  have e := productSeparable_entryContract_right (swapParties Y) (swapParties X)
    (swapParties_productSeparable Y hY) (swapParties_psd X hX)
  rw [← swapParties_entryContract] at e
  have h := swapParties_productSeparable _ e
  rw [swapParties_involutive] at h
  exact h

#print axioms productSeparable_entryContract_left
end
end LeanSuite.PPTSlot
