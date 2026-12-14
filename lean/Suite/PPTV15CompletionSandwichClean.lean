import Suite.PPTV15VariableSupportClosure

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {Q R F A B Y : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A] [Fintype B]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [DecidableEq A] [Nonempty F]
local notation "D" => (R→A)
local notation "L₀" => R×R×F×F
local notation "L" => Q×L₀
local notation "M" => Matrix (L×D) (L×D) ℂ

/-- Global projector sandwich for the same fixed completion. -/
theorem actual_completion_restricted_sandwich_clean (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (U : Q→R→F→Submodule ℂ (A→ℂ)) (hu : ∀ q r i, u q r i∈U q r i)
    (J : Q→R→Finset F) (hz : ∀ q r i, i∉J q r → u q r i=0)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q')
    (P : L→Matrix D D ℂ) (hP : ∀ p, (P p).IsHermitian) (hPi : ∀ p, P p*P p=P p)
    (hPf : ∀ p v, v∈fullTestSpace α S U p → P p*ᵥv=v)
    (b : Q→L₀→L₀→B→D→ℂ)
    (hb : ∀ q a a' i, b q a a' i∈restrictLabelSpaces J (fullTestSpace α S U) (q,a) ⊓
      restrictLabelSpaces J (fullTestSpace α S U) (q,a'))
    (x y : ℂ) :
    let C := symmetricPart (assembleC1 α S u pick)+x•labelProjector (restrictLocalProjectors J P)+y•realGroupedC0 b
    let E := labelProjector (restrictLocalProjectors J P)
    E*C*E=C := by
  classical
  dsimp only
  let P1 := restrictLocalProjectors J P
  let K := restrictLabelSpaces J (fullTestSpace α S U)
  let E := labelProjector P1
  have h1 (a : L) : (P1 a).IsHermitian := by
    by_cases he : allowedMarkLabel J a <;> simp [P1,restrictLocalProjectors,he,hP]
  have h2 (a : L) : P1 a*P1 a=P1 a := by
    by_cases he : allowedMarkLabel J a <;> simp [P1,restrictLocalProjectors,he,hPi]
  have f1 (a : L) (v : D→ℂ) (hv : v∈K a) : P1 a*ᵥv=v := by
    by_cases he : allowedMarkLabel J a
    · rw [show P1 a=P a by simp [P1,restrictLocalProjectors,he]]
      exact hPf a v (by simpa [K,restrictLabelSpaces,he] using hv)
    · have eq : v=0 := by simpa [K,restrictLabelSpaces,he] using hv
      subst v
      simp
  let C0 := realGroupedC0 b
  let C1 := symmetricPart (assembleC1 α S u pick)
  let C := C1+x•E+y•C0
  have s0 : E*C0*E=C0 := realGroupedC0_supported (fun q p => K (q,p)) b hb P1 h1
    (fun q p v h => f1 (q,p) v h)
  have s1 : E*C1*E=C1 := actualC1_variable_label_support_projector α S u U hu J hz pick P hP hPf
  have idem : E*E=E := labelProjector_idempotent P1 h2
  have s2 : E*E*E=E := by rw [idem,idem]
  simp only [C,Matrix.mul_add,Matrix.add_mul]
  rw [s1,support_smul E E s2,support_smul E C0 s0]

#print axioms actual_completion_restricted_sandwich_clean
end
end LeanSuite.PPTSlot
