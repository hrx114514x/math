import Suite.PPTV15CrossEnergy
import Suite.PPTV15DiagEnergy
import Suite.PPTV15GroupedGram

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 600000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
noncomputable section
variable {Q R F A : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [Nonempty F]
local notation "D" => (R → A)
local notation "W" => D → ℂ
local notation "L" => Q × R × R × F × F

def actualTestSpace (α : A → ℂ) (S : Q → Finset R) (u : Q → R → F → A → ℂ) (p : L) :
    Submodule ℂ W :=
  if p.2.1∈S p.1 ∧ p.2.2.1∈S p.1 ∧ p.2.1≠p.2.2.1 then
    markedLine α p.2.1 (u p.1 p.2.1 p.2.2.2.1) ⊔
      markedLine α p.2.2.1 (u p.1 p.2.2.1 p.2.2.2.2)
  else ⊥

def testEval (z : L × D → ℂ) (p : L) : W →ₗ[ℂ] ℂ where
  toFun v := star (fun i => z (p,i)) ⬝ᵥ v
  map_add' := fun a b => dotProduct_add _ _ _
  map_smul' := by intro c v; rw [dotProduct_smul]; rfl

def testGroup (p : L) : Q := p.1

def WithinTestAgreement (K : L → Submodule ℂ W) (z : L × D → ℂ) : Prop :=
  ∀ (p q : L) (v : W), testGroup p=testGroup q → v∈K p → v∈K q →
    testEval z p v = testEval z q v

theorem test_agreement_on_grouped_kernel (K : L → Submodule ℂ W) (z : L×D → ℂ)
    (hz : groupedGram (fun q p => K (q,p)) *ᵥ z=0) : WithinTestAgreement K z := by
  rintro ⟨q,p⟩ ⟨q',p'⟩ w eq hp hq
  change q=q' at eq
  subst q'
  have he := groupedGram_overlap (fun q p => K (q,p)) z hz q p p' w ⟨hp,hq⟩
  have flip (a b : W) : star (star a ⬝ᵥ b) = star b ⬝ᵥ a :=
    (Matrix.star_dotProduct (v := b) (w := a)).symm
  simpa only [testEval,LinearMap.coe_mk,AddHom.coe_mk,flip] using congrArg star he

theorem markedLine_word (α : A → ℂ) (r : R) (v : A → ℂ) :
    wordReplace α r v ∈ markedLine α r v :=
  Submodule.subset_span (Or.inl rfl)

theorem pairWords_le_testSpace (α : A → ℂ) (S : Q → Finset R) (u : Q → R → F → A → ℂ)
    (q : Q) (r s : R) (hr : r∈S q) (hs : s∈S q) (hn : r≠s) (i j : F) :
    pairWords α r s (u q r) (u q s) (i,j) ≤ actualTestSpace α S u (q,r,s,i,j) := by
  rw [actualTestSpace,if_pos ⟨hr,hs,hn⟩]
  apply Submodule.span_le.mpr
  rintro v (hv|hv)
  · rcases hv with (rfl|rfl)
    · exact Submodule.mem_sup_left (markedLine_word _ _ _)
    · exact Submodule.mem_sup_right (markedLine_word _ _ _)
  · rcases hv with ⟨j,rfl⟩|⟨i,rfl⟩
    · exact Submodule.mem_sup_left (markedLine_double_fst _ _ _ hn _ _)
    · exact Submodule.mem_sup_right (markedLine_double_snd _ _ _ hn _ _)

theorem other_slot (S : Finset R) (hS : S.card=4) {r : R} (hr : r∈S) :
    ∃ s, s∈S ∧ r≠s := by
  have ht := Finset.card_erase_of_mem hr
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase r).card)
  obtain ⟨ne,h⟩ := Finset.mem_erase.mp hs
  exact ⟨s,h,ne.symm⟩

def repSlot (S : Q → Finset R) (four : ∀ q, (S q).card=4) (q : Q) (r : R) : R :=
  if h : r∈S q then Classical.choose (other_slot (S q) (four q) h) else r

theorem repSlot_mem (S : Q → Finset R) (four : ∀ q, (S q).card=4) (q : Q) (r : R)
    (hr : r∈S q) : repSlot S four q r∈S q ∧ r≠repSlot S four q r := by
  unfold repSlot
  rw [dif_pos hr]
  exact Classical.choose_spec (other_slot (S q) (four q) hr)

def testMass (α : A → ℂ) (S : Q → Finset R) (u : Q → R → F → A → ℂ)
    (four : ∀ q, (S q).card=4) (z : L × D → ℂ) (k : F) (q : Q) (r : R) : ℂ :=
  ∑ i, testEval z (q,r,repSlot S four q r,i,k) (wordReplace α r (u q r i))

/-- Exact slot-independent anchor mass on the actual overlapping-label
Gram kernel for arbitrary fixed test families and slot combinations. -/
theorem testMass_slot_independent (α : A → ℂ) (S : Q → Finset R) (u : Q → R → F → A → ℂ)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (z : L × D → ℂ) (hz : WithinTestAgreement (actualTestSpace α S u) z)
    (k : F) (q : Q) (r s : R) (hr : r∈S q) (hs : s∈S q) :
    testMass α S u four z k q r = testMass α S u four z k q s := by
  classical
  by_cases h : r=s
  · subst s; rfl
  let zz : (F×F) × D → ℂ := fun p => z ((q,r,s,p.1.1,p.1.2),p.2)
  have hsmall : overlapGram (pairWords α r s (u q r) (u q s)) *ᵥ zz=0 := by
    apply (overlapGram_kernel_iff _ _).mpr
    rintro ⟨i,j⟩ ⟨i',j'⟩ v ⟨h1,h2⟩
    have ee := hz (q,r,s,i,j) (q,r,s,i',j') v rfl
      (pairWords_le_testSpace α S u q r s hr hs h i j h1)
      (pairWords_le_testSpace α S u q r s hr hs h i' j' h2)
    change star (fun d => z ((q,r,s,i,j),d)) ⬝ᵥ v =
      star (fun d => z ((q,r,s,i',j'),d)) ⬝ᵥ v at ee
    have flip (a b : W) : star (star a ⬝ᵥ b) = star b ⬝ᵥ a :=
      (Matrix.star_dotProduct (v := b) (w := a)).symm
    simpa only [flip] using congrArg star ee
  have eq := pair_kernel_anchor_agreement α r s h (u q r) (u q s)
    (hu q r hr) (hu q s hs) zz hsmall k k
  have e_first (i : F) :
      testEval z (q,r,repSlot S four q r,i,k) (wordReplace α r (u q r i)) =
        labelDot zz (i,k) (wordReplace α r (u q r i)) := by
    change star (fun x => z ((q,r,repSlot S four q r,i,k),x)) ⬝ᵥ _ =
      star (fun x => z ((q,r,s,i,k),x)) ⬝ᵥ _
    have hrr := repSlot_mem S four q r hr
    apply hz (q,r,repSlot S four q r,i,k) (q,r,s,i,k) _ rfl
    · rw [actualTestSpace,if_pos ⟨hr,hrr.1,hrr.2⟩]
      exact Submodule.mem_sup_left (markedLine_word _ _ _)
    · rw [actualTestSpace,if_pos ⟨hr,hs,h⟩]
      exact Submodule.mem_sup_left (markedLine_word _ _ _)
  have e_second (j : F) :
      testEval z (q,s,repSlot S four q s,j,k) (wordReplace α s (u q s j)) =
        labelDot zz (k,j) (wordReplace α s (u q s j)) := by
    change star (fun x => z ((q,s,repSlot S four q s,j,k),x)) ⬝ᵥ _ =
      star (fun x => z ((q,r,s,k,j),x)) ⬝ᵥ _
    have hss := repSlot_mem S four q s hs
    apply hz (q,s,repSlot S four q s,j,k) (q,r,s,k,j) _ rfl
    · rw [actualTestSpace,if_pos ⟨hs,hss.1,hss.2⟩]
      exact Submodule.mem_sup_left (markedLine_word _ _ _)
    · rw [actualTestSpace,if_pos ⟨hr,hs,h⟩]
      exact Submodule.mem_sup_right (markedLine_word _ _ _)
  unfold testMass
  rw [show (∑ i, testEval z (q,r,repSlot S four q r,i,k) (wordReplace α r (u q r i))) =
      ∑ i, labelDot zz (i,k) (wordReplace α r (u q r i)) from Finset.sum_congr rfl (fun i _ => e_first i)]
  rw [show (∑ j, testEval z (q,s,repSlot S four q s,j,k) (wordReplace α s (u q s j))) =
      ∑ j, labelDot zz (k,j) (wordReplace α s (u q s j)) from Finset.sum_congr rfl (fun j _ => e_second j)]
  exact eq

#print axioms testMass_slot_independent
end
end LeanSuite.PPTSlot
