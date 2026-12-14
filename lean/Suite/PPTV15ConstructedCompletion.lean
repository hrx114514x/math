import Suite.PPTV15C1Kernel
import Suite.PPTV15SupportedCompletion

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section

section herm
variable {D : Type} [Fintype D]
local notation "form" => LeanSuite.GlueV10.form

def symmetricPart (B : Matrix D D ℂ) : Matrix D D ℂ := (1/2:ℂ) • (B+Bᴴ)

theorem half_star : star (1/2:ℂ)=1/2 := by
  rw [star_div₀,star_one]
  have e : star (2:ℂ)=2 := by norm_num
  rw [e]

theorem symmetricPart_hermitian (B : Matrix D D ℂ) : (symmetricPart B).IsHermitian := by
  unfold Matrix.IsHermitian symmetricPart
  simp only [Matrix.conjTranspose_smul,half_star,Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose,add_comm]

theorem form_star_conjTranspose (X : Matrix D D ℂ) (v w : D→ℂ) :
    star (form X v w) = form Xᴴ w v := by
  simp only [LeanSuite.GlueV10.form,dotProduct,Matrix.mulVec,star_sum,star_mul',Pi.star_apply,
    star_star,Matrix.conjTranspose_apply]
  simp_rw [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem form_symmetricPart_nonneg (B : Matrix D D ℂ) (z : D→ℂ) (h : 0≤form B z z) :
    form (symmetricPart B) z z = form B z z := by
  unfold symmetricPart
  rw [LeanSuite.GlueV10.form_smulM]
  have e : form (B+Bᴴ) z z = form B z z+form Bᴴ z z := by
    simp [LeanSuite.GlueV10.form,Matrix.add_mulVec,dotProduct_add]
  rw [e,← form_star_conjTranspose]
  have em : (form B z z).im=0 := (Complex.nonneg_iff.mp h).2.symm
  have hc : star (form B z z)=form B z z := Complex.conj_eq_iff_im.mpr em
  rw [hc]
  ring
end herm

variable {Q R F A : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [DecidableEq A] [Nonempty F]
local notation "D" => (R→A)
local notation "L" => Q × R × R × F × F
local notation "M" => Matrix (L×D) (L×D) ℂ

/-- Concrete C0 and C1 give a positive completion once supplied their
designated support projector. Unlike a conditional Schur lemma, the
nontrivial positivity on ker C0 is discharged for the actual full
label spaces. Matrix support and partial-transpose symmetry are
separate obligations. -/
theorem constructed_psd_completion (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (U : Q→R→F→Submodule ℂ (A→ℂ)) (huU : ∀ q r i, u q r i∈U q r i)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q')
    (refs : Q→R) (hrefs : ∀ q, refs q∈S q) (k : F)
    (P : M) (hP : P.IsHermitian) (hPP : P*P=P)
    (s0 : P*(groupedGram (fun q p => fullTestSpace α S U (q,p)))*P =
        groupedGram (fun q p => fullTestSpace α S U (q,p)))
    (s1 : P*(symmetricPart (assembleC1 α S u pick))*P = symmetricPart (assembleC1 α S u pick)) :
    ∃ M₀ : ℕ, 0<M₀ ∧ ∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, 0<t → t≤ε →
      (symmetricPart (assembleC1 α S u pick) + ((t^3:ℝ):ℂ) • P +
        (((M₀:ℝ)/t^3:ℝ):ℂ) • groupedGram (fun q p => fullTestSpace α S U (q,p))).PosSemidef := by
  apply supported_positive_completion P _ _ hP hPP (groupedGram_pos _)
    (symmetricPart_hermitian _) s0 s1
  intro z hz
  have he := assembleC1_positive_on_full_kernel α S u U huU four hu pick refs hrefs k z hz
  rwa [form_symmetricPart_nonneg _ _ he]

#print axioms constructed_psd_completion
end
end LeanSuite.PPTSlot
