import Suite.PPTV24QuantSourceCompletion
import Suite.PPTV24QuantSourceNextProj
import Suite.PPTV15ChoiPT
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (tensorVec)
noncomputable section
set_option maxHeartbeats 2000000
variable {A B P : Type} {k s : ℕ} [Fintype A] [Fintype B] [Fintype P]
  [DecidableEq B] [DecidableEq P]
local notation "X" => QuantTestAssignment P k
local notation "L" => QuantNewLabel P k s
local notation "Y" => (QuantSlot k→B)

theorem quant_source_next_proj_hermitian_idempotent
    (Proj : P→Fin s→Matrix B B ℂ) (hp : ∀ p j,(Proj p j).IsHermitian)
    (idp : ∀ p j,Proj p j*Proj p j=Proj p j) (a : X) (l : QuantOrderedPair k s) :
    (quantSourceNextProj Proj a l).IsHermitian ∧
    quantSourceNextProj Proj a l*quantSourceNextProj Proj a l=quantSourceNextProj Proj a l := by
  unfold quantSourceNextProj
  dsimp only
  set r := quantChoiceSlot (quantFirstChoice l)
  set t := quantChoiceSlot (quantSecondChoice l)
  set U := Function.update (Function.update (fun _ : QuantSlot k=>(1:Matrix B B ℂ))
      r (Proj (a r) (quantFirstChoice l).2.2)) t (Proj (a t) (quantSecondChoice l).2.2)
  have hU (i : QuantSlot k) : (U i).IsHermitian ∧ U i*U i=U i := by
    by_cases it : i=t
    · subst i
      simpa only [U,Function.update_self] using ⟨hp (a t) (quantSecondChoice l).2.2,
        idp (a t) (quantSecondChoice l).2.2⟩
    · by_cases ir : i=r
      · subst i
        simpa only [U,Function.update_of_ne it,Function.update_self] using ⟨hp (a r) (quantFirstChoice l).2.2,
          idp (a r) (quantFirstChoice l).2.2⟩
      · simp [U,Function.update_of_ne it,Function.update_of_ne ir]
  constructor
  · change (tensorProductMatrix U)ᴴ=tensorProductMatrix U
    rw [tensorProductMatrix_conjTranspose]
    exact congrArg _ (funext (fun i=>(hU i).1))
  · rw [tensorProductMatrix_mul]
    exact congrArg _ (funext (fun i=>(hU i).2))

def quantSourceNextOperator (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (ord : X→ℕ) (a : ℕ) (t c : ℝ) (R : Matrix (A×B) (A×B) ℂ) :
    Matrix (L×Y) (L×Y) ℂ :=
  entryContract (quantSourceCompletion x u ord a t c) (partyTensorPower (fun _ : QuantSlot k=>R))

theorem quant_source_actual_next_operator
    (x : A→ℂ) (u : P→Fin s→A→ℂ) (ord : X→ℕ) (oi : Function.Injective ord)
    (xr : ∀ i,star (x i)=x i) (ur : ∀ p j i,star (u p j i)=u p j i)
    (a : ℕ) (t c : ℝ) (ht : 0<t) (hc : 0≤c) (large : quantSourceSOSConstant P k s^2≤4*c)
    (R : Matrix (A×B) (A×B) ℂ) (pR : R.PosSemidef) (ptR : quantBothPT R)
    (Proj : P→Fin s→Matrix B B ℂ) (hp : ∀ p j,(Proj p j).IsHermitian)
    (idp : ∀ p j,Proj p j*Proj p j=Proj p j)
    (ker : ∀ p j v,R*ᵥtensorVec (u p j) (Proj p j*ᵥv)=0)
    (q q' : ℕ) (mult : QuantitativeMultiplicity q s Proj) (mq : (1+4*k*s)*q'≤q) :
    let S := quantSourceNextOperator x u ord a t c R
    S.PosSemidef ∧ quantBothPT S ∧
    (∀ p j,(quantSourceNextTests (k:=k) Proj p j).IsHermitian ∧
      quantSourceNextTests Proj p j*quantSourceNextTests Proj p j=quantSourceNextTests Proj p j) ∧
    (∀ [DecidableEq L] (l : L) (y : Y→ℂ),
      S*ᵥtensorVec (Pi.single l (1:ℂ)) (quantSourceNextProj Proj l.1 l.2*ᵥy)=0) ∧
    QuantitativeMultiplicity q' (12*k^2*s^2) (quantSourceNextTests (k:=k) Proj) := by
  classical
  dsimp only
  obtain ⟨pJ,ptJ⟩ := quant_source_completion_pos_and_bothPT x u ord oi xr ur a t c ht hc large
  have pT := partyTensorPower_pos (fun _ : QuantSlot k=>R) (fun _=>pR)
  have ptT : ptWord (partyTensorPower (fun _ : QuantSlot k=>R))=
      partyTensorPower (fun _ : QuantSlot k=>R) := by rw [ptWord_partyTensorPower,ptR.2]
  refine ⟨entryContract_psd _ _ pJ pT,entryContract_both_pt_fixed _ _ ptJ.1 ptT,?_,?_,?_⟩
  · intro p j
    exact quant_source_next_proj_hermitian_idempotent Proj hp idp p _
  · intro inst l y
    rw [quant_source_next_projection_action]
    have H := quant_source_real_completion_exact_new_product_zero x u ord
      ((t^(18*a):ℝ):ℂ) ((c/t^(18*a):ℝ):ℂ) xr ur R Proj idp ker l y
    convert H using 2 <;> try rfl
    all_goals
      funext j
      simp only [tensorVec,Pi.single_apply]
      split_ifs <;> simp_all
  · exact quant_source_next_test_multiplicity (k:=k) q q' Proj mult mq

#print axioms quant_source_actual_next_operator
end
end LeanSuite.PPTSlot

