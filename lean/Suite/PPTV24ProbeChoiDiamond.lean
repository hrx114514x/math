import Suite.PPTV22DiamondBound
import Suite.PPTV22LinkMarginals
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (marginalL)
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B]

def probeChoiState (G : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ) :
    Matrix (A×B) (A×B) ℂ :=
  (((Fintype.card A : ℝ)⁻¹ : ℝ):ℂ) • PPTChoi.choi G

def probeChoiUnitVec : A×A→ℂ := fun p => if p.1=p.2 then 1 else 0

def probeChoiTestInput : Matrix (A×A) (A×A) ℂ :=
  pairOuter probeChoiUnitVec ((((Fintype.card A : ℝ)⁻¹ : ℝ):ℂ)•probeChoiUnitVec)

theorem probeChoiInput_upper : nuclearSize (probeChoiTestInput (A:=A))≤1 := by
  let D : OuterDecomposition (probeChoiTestInput (A:=A)) :=
    { I := Unit
      u := fun _ => probeChoiUnitVec
      v := fun _ => ((((Fintype.card A : ℝ)⁻¹ : ℝ):ℂ)•probeChoiUnitVec)
      eq := by simp [probeChoiTestInput] }
  apply (nuclearSize_le_cost D).trans
  have h : quadSize (probeChoiUnitVec (A:=A))=Fintype.card A := by
    simp only [quadSize,probeChoiUnitVec,Fintype.sum_prod_type,apply_ite Complex.normSq,
      Complex.normSq_one,Complex.normSq_zero]
    simp
  have hp : 0<(Fintype.card A:ℝ) := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card A)
  simp only [D,OuterDecomposition.cost,Fintype.sum_unique]
  rw [quadRoot_ofReal_scale,abs_of_nonneg (inv_nonneg.mpr hp.le)]
  calc
    _ = (Fintype.card A : ℝ)⁻¹*(quadRoot (probeChoiUnitVec (A:=A)))^2 := by ring
    _ = 1 := by rw [quadRoot_sq,h,inv_mul_cancel₀ hp.ne']
    _ ≤ _ := le_rfl

theorem probeChoiInput_amplify (G : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ) :
    amplifyChannel G (probeChoiTestInput (A:=A))=probeChoiState G := by
  ext i j
  have h : Matrix.of (fun a a' => probeChoiTestInput (i.1,a) (j.1,a')) =
      (((Fintype.card A : ℝ)⁻¹ : ℝ):ℂ) • Matrix.stdBasisMatrix i.1 j.1 (1:ℂ) := by
    ext a a'
    by_cases x : i.1=a <;> by_cases y : j.1=a' <;>
      simp [x,y,Ne.symm,probeChoiTestInput,probeChoiUnitVec,pairOuter,Matrix.stdBasisMatrix,
        Matrix.smul_apply,Pi.smul_apply]
  rw [amplifyChannel,h,map_smul]
  rfl

theorem probeChoi_state_trace (G : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ)
    (hg : ∀ X,(G X).trace=X.trace) : (probeChoiState G).trace.re=1 := by
  have h : (PPTChoi.choi G).trace=(Fintype.card A:ℂ) := by
    simp only [Matrix.trace,Matrix.diag_apply,PPTChoi.choi,Matrix.of_apply,Fintype.sum_prod_type]
    change (∑ i : A,(G (Matrix.stdBasisMatrix i i 1)).trace)=(Fintype.card A:ℂ)
    simp [hg]
  have hp : (Fintype.card A:ℝ)≠0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card A≠0)
  simp only [probeChoiState,Matrix.trace_smul,smul_eq_mul,h,Complex.mul_re,Complex.ofReal_re,
    Complex.natCast_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact inv_mul_cancel₀ hp

theorem diamond_lower_from_probeChoi (G F : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ)
    (ε : ℝ) (e0 : 0≤ε)
    (h : ε<nuclearSize (probeChoiState G-probeChoiState F)) :
    ¬ProjectiveDiamondLE (G-F) ε := by
  intro d
  have eq : probeChoiState (G-F)=probeChoiState G-probeChoiState F := by
    ext i j
    simp [probeChoiState,PPTChoi.choi,Matrix.smul_apply,mul_sub]
  have u := d A inferInstance inferInstance probeChoiTestInput
  rw [probeChoiInput_amplify,eq] at u
  have hh := mul_le_mul_of_nonneg_left (probeChoiInput_upper (A:=A)) e0
  linarith

#print axioms diamond_lower_from_probeChoi
end
end LeanSuite.PPTSlot
