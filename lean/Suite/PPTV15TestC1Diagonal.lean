import Suite.PPTV15TestDiag

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [Nonempty F]
local notation "D" => (R → A)
local notation "L" => Q × R × R × F × F
local notation "Z" => L × D → ℂ
local notation "M" => Matrix (L×D) (L×D) ℂ
local notation "form" => LeanSuite.GlueV10.form

def actualC1Diag (α : A → ℂ) (S : Q → Finset R) (u : Q → R → F → A → ℂ) (q : Q) : M :=
  ∑ r ∈ S q, ∑ s ∈ (S q).erase r, (1/12:ℂ) •
    (∑ i, ∑ j, actualSymBlock (q,r,s,i,j) (q,r,s,i,j)
      (wordReplace α r (u q r i)) (wordReplace α s (u q s j)))

theorem actualC1Diag_energy
    (α : A → ℂ) (S : Q → Finset R) (u : Q → R → F → A → ℂ)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (z : Z) (hz : WithinTestAgreement (actualTestSpace α S u) z)
    (k : F) (q : Q) (r₀ : R) (hr₀ : r₀∈S q) :
    form (actualC1Diag α S u q) z z =
      (testMass α S u four z k q r₀) * star (testMass α S u four z k q r₀) := by
  classical
  let c : ℂ := (testMass α S u four z k q r₀) * star (testMass α S u four z k q r₀)
  unfold actualC1Diag
  rw [form_finite_sum]
  have e (r : R) (hr : r∈S q) : form
      (∑ s ∈ (S q).erase r, (1/12:ℂ) •
        (∑ i, ∑ j, actualSymBlock (q,r,s,i,j) (q,r,s,i,j)
          (wordReplace α r (u q r i)) (wordReplace α s (u q s j)))) z z = (3:ℂ)*((1/12:ℂ)*c) := by
    rw [form_finite_sum]
    calc
      _ = ∑ s ∈ (S q).erase r, (1/12:ℂ)*c := by
        apply Finset.sum_congr rfl
        intro s hs
        have hss := Finset.mem_erase.mp hs
        simp only [LeanSuite.GlueV10.form_smulM,form_finite_sum]
        rw [test_diagonal_pair_energy α S u four hu z hz k q r s r₀ hr hss.2 hss.1.symm hr₀]
      _ = _ := by
        rw [Finset.sum_const,Finset.card_erase_of_mem hr,four]
        norm_num [nsmul_eq_mul]
  change (∑ r∈S q, _) = c
  calc
    _ = ∑ r∈S q, (3:ℂ)*((1/12:ℂ)*c) := Finset.sum_congr rfl e
    _ = _ := by
      rw [Finset.sum_const,four]
      simp only [nsmul_eq_mul]
      ring

#print axioms actualC1Diag_energy
end
end LeanSuite.PPTSlot
