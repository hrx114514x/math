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

def validTestLabel (S : Q→Finset R) (J : Q→R→Finset F) (p : L) : Prop :=
  (p.2.1∈S p.1 ∧ p.2.2.1∈S p.1 ∧ p.2.1≠p.2.2.1) ∧ allowedMarkLabel J p

/-- A genuinely omitted row/column, either because the coordinate is not
a selected mark or because its slots are equal/outside the test. -/
theorem actual_completion_exact_valid_support (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (U : Q→R→F→Submodule ℂ (A→ℂ)) (hu : ∀ q r i, u q r i∈U q r i)
    (J : Q→R→Finset F) (hz : ∀ q r i, i∉J q r → u q r i=0)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q')
    (P : L→Matrix D D ℂ) (hP : ∀ p, (P p).IsHermitian) (hPi : ∀ p, P p*P p=P p)
    (hPf : ∀ p v, v∈fullTestSpace α S U p → P p*ᵥv=v)
    (hc : ∀ p d, (fun j => P p j d)∈fullTestSpace α S U p)
    (b : Q→L₀→L₀→B→D→ℂ)
    (hb : ∀ q a a' i, b q a a' i∈restrictLabelSpaces J (fullTestSpace α S U) (q,a) ⊓
      restrictLabelSpaces J (fullTestSpace α S U) (q,a'))
    (x y : ℂ) :
    let C := symmetricPart (assembleC1 α S u pick)+x•labelProjector (restrictLocalProjectors J P)+y•realGroupedC0 b
    ∀ a a' : L×D, (¬validTestLabel S J a.1 ∨ ¬validTestLabel S J a'.1) → C a a'=0 := by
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
  have eq : E*C*E=C := by
    simp only [C,Matrix.mul_add,Matrix.add_mul]
    rw [s1,support_smul E E s2,support_smul E C0 s0]
  have er (p : L) (h : ¬validTestLabel S J p) : P1 p=0 := by
    by_cases hm : allowedMarkLabel J p
    · have hs : ¬(p.2.1∈S p.1 ∧ p.2.2.1∈S p.1 ∧ p.2.1≠p.2.2.1) :=
        fun e => h ⟨e,hm⟩
      rw [show P1 p=P p by simp [P1,restrictLocalProjectors,hm]]
      ext i j
      have hh := hc p j
      rw [fullTestSpace,if_neg hs] at hh
      exact congrFun (show (fun j' => P p j' j)=0 from hh) i
    · simp [P1,restrictLocalProjectors,hm]
  change ∀ a a', _ → C a a'=0
  intro a a' h
  rw [← eq]
  rcases h with h|h
  · have e (v : L×D) : E a v=0 := by simp [E,labelProjector,er a.1 h]
    simp [Matrix.mul_apply,e]
  · have e (v : L×D) : E v a'=0 := by
      by_cases t : v.1=a'.1
      · simp [E,labelProjector,t,er a'.1 h]
      · simp [E,labelProjector,t]
    simp [Matrix.mul_apply,e]

theorem entryContract_preserves_exact_valid_support (S : Q→Finset R) (J : Q→R→Finset F) (C : M)
    (hC : ∀ a b : L×D, (¬validTestLabel S J a.1 ∨ ¬validTestLabel S J b.1) → C a b=0)
    (X : Matrix (D×Y) (D×Y) ℂ) (a b : L×Y)
    (h : ¬validTestLabel S J a.1 ∨ ¬validTestLabel S J b.1) : entryContract C X a b=0 := by
  simp only [entryContract,Matrix.of_apply]
  exact Finset.sum_eq_zero (fun d _ => Finset.sum_eq_zero (fun e _ => by rw [hC (a.1,d) (b.1,e) h,zero_mul]))

#print axioms actual_completion_exact_valid_support
#print axioms entryContract_preserves_exact_valid_support
end
end LeanSuite.PPTSlot
