import Suite.PPTV15TestC1Cross
import Suite.PPTV15TestC1Diagonal
import Suite.PPTV15GroupedPos
import Suite.PPTV15FullLabelSpaces

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [Nonempty F]
local notation "D" => (R→A)
local notation "L" => Q × R × R × F × F
local notation "Z" => L×D→ℂ
local notation "M" => Matrix (L×D) (L×D) ℂ
local notation "form" => LeanSuite.GlueV10.form

structure ChosenSlots (S : Q→Finset R) (q q' : Q) where
  r : R
  s : R
  r' : R
  s' : R
  hr : r∈S q
  hs : s∈S q
  hn : r≠s
  hr' : r'∈S q'
  hs' : s'∈S q'
  hn' : r'≠s'
  hrr : r≠r'
  hss : s≠s'

def assembleC1 (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q') : M :=
  ∑ q, ∑ q', if h : q=q' then actualC1Diag α S u q else
    let s := pick q q' h
    actualC1Cross α u q q' s.r s.s s.r' s.s'

/-- Exact C1 energy formula on the actual C0 kernel, including all
diagonal, both symmetric off-diagonal products, and both orderings of
each test pair. Choosing mirrored slots gives the manuscript's
particular symmetric assembly; the energy computation does not need
that extra choice restriction. -/
theorem assembleC1_kernel_energy
    (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q')
    (refs : Q→R) (hrefs : ∀ q, refs q∈S q) (k : F) (z : Z)
    (ha : WithinTestAgreement (actualTestSpace α S u) z) :
    form (assembleC1 α S u pick) z z =
      (∑ q, testMass α S u four z k q (refs q)) *
        star (∑ q, testMass α S u four z k q (refs q)) := by
  let c (q : Q) := testMass α S u four z k q (refs q)
  simp only [assembleC1,form_finite_sum]
  have e (q q' : Q) :
      form (if h : q=q' then actualC1Diag α S u q else
        let s := pick q q' h
        actualC1Cross α u q q' s.r s.s s.r' s.s') z z = c q * star (c q') := by
    by_cases hn : q=q'
    · subst q'
      rw [dif_pos rfl]
      exact actualC1Diag_energy α S u four hu z ha k q (refs q) (hrefs q)
    · rw [dif_neg hn]
      let s := pick q q' hn
      exact actualC1Cross_energy α S u four hu z ha k q q' s.r s.s s.r' s.s'
        (refs q) (refs q') s.hr s.hs s.hn s.hr' s.hs' s.hn' s.hrr s.hss (hrefs q) (hrefs q')
  simp_rw [e,← Finset.mul_sum,← Finset.sum_mul,← star_sum]
  rfl

theorem assembleC1_positive_on_kernel
    (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q')
    (refs : Q→R) (hrefs : ∀ q, refs q∈S q) (k : F) (z : Z)
    (ha : WithinTestAgreement (actualTestSpace α S u) z) :
    0 ≤ form (assembleC1 α S u pick) z z := by
  rw [assembleC1_kernel_energy α S u four hu pick refs hrefs k z ha,mul_comm]
  exact star_mul_self_nonneg _

theorem assembleC1_positive_on_full_kernel
    (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (U : Q→R→F→Submodule ℂ (A→ℂ)) (huU : ∀ q r i, u q r i∈U q r i)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q')
    (refs : Q→R) (hrefs : ∀ q, refs q∈S q) (k : F) (z : Z)
    (hz : groupedGram (fun q p => fullTestSpace α S U (q,p)) *ᵥ z=0) :
    0 ≤ form (assembleC1 α S u pick) z z :=
  assembleC1_positive_on_kernel α S u four hu pick refs hrefs k z
    (fullTest_kernel_agreement α S u U huU z hz)

#print axioms assembleC1_positive_on_full_kernel
#print axioms assembleC1_kernel_energy
end
end LeanSuite.PPTSlot
