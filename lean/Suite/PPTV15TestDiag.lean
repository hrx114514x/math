import Suite.PPTV15TestPolarization
import Suite.PPTV15BlockForm

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [Nonempty F]
local notation "D" => (R → A)
local notation "L" => Q × R × R × F × F
local notation "Z" => L × D → ℂ
local notation "form" => LeanSuite.GlueV10.form

theorem test_diagonal_pair_energy
    (α : A → ℂ) (S : Q → Finset R) (u : Q → R → F → A → ℂ)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (z : Z) (hz : WithinTestAgreement (actualTestSpace α S u) z)
    (k : F) (q : Q) (r s r₀ : R) (hr : r∈S q) (hs : s∈S q) (hn : r≠s) (hr₀ : r₀∈S q) :
    (∑ i, ∑ j, form (actualSymBlock (q,r,s,i,j) (q,r,s,i,j)
      (wordReplace α r (u q r i)) (wordReplace α s (u q s j))) z z) =
      (testMass α S u four z k q r₀) * star (testMass α S u four z k q r₀) := by
  let zz : (F×F) × D → ℂ := fun p => z ((q,r,s,p.1.1,p.1.2),p.2)
  have hsmall : overlapGram (pairWords α r s (u q r) (u q s)) *ᵥ zz=0 := by
    apply (overlapGram_kernel_iff _ _).mpr
    rintro ⟨i,j⟩ ⟨i',j'⟩ v ⟨h1,h2⟩
    have ee := hz (q,r,s,i,j) (q,r,s,i',j') v rfl
      (pairWords_le_testSpace α S u q r s hr hs hn i j h1)
      (pairWords_le_testSpace α S u q r s hr hs hn i' j' h2)
    change star (fun d => z ((q,r,s,i,j),d)) ⬝ᵥ v =
      star (fun d => z ((q,r,s,i',j'),d)) ⬝ᵥ v at ee
    have flip (a b : D→ℂ) : star (star a ⬝ᵥ b) = star b ⬝ᵥ a :=
      (Matrix.star_dotProduct (v := b) (w := a)).symm
    simpa only [flip] using congrArg star ee
  simp_rw [symBlock_diagonal_energy]
  change (∑ i, ∑ j, form (symmetricOuter (wordReplace α r (u q r i))
      (wordReplace α s (u q s j))) (fun d => zz ((i,j),d)) (fun d => zz ((i,j),d))) = _
  rw [diagonal_pair_energy α r s hn (u q r) (u q s) (hu q r hr) (hu q s hs) zz hsmall k k]
  have es : (∑ i, labelDot zz (i,k) (wordReplace α r (u q r i))) =
      testMass α S u four z k q r := by
    unfold testMass
    apply Finset.sum_congr rfl
    intro i _
    change testEval z (q,r,s,i,k) _ = testEval z (q,r,repSlot S four q r,i,k) _
    have hh := repSlot_mem S four q r hr
    apply hz (q,r,s,i,k) (q,r,repSlot S four q r,i,k) _ rfl
    · rw [actualTestSpace,if_pos ⟨hr,hs,hn⟩]
      exact Submodule.mem_sup_left (markedLine_word _ _ _)
    · rw [actualTestSpace,if_pos ⟨hr,hh.1,hh.2⟩]
      exact Submodule.mem_sup_left (markedLine_word _ _ _)
  rw [es,testMass_slot_independent α S u four hu z hz k q r r₀ hr hr₀]

#print axioms test_diagonal_pair_energy
end
end LeanSuite.PPTSlot
