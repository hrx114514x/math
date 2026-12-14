import Suite.PPTV15TestPolarization

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [Nonempty F]
local notation "D" => (R→A)
local notation "L" => Q × R × R × F × F
local notation "Z" => L × D → ℂ

/-- Factorization of one cross-summand in the actual global label
matrix, with both scalar factors independent of the slots chosen for
the cross-block, hence the common test masses. -/
theorem test_cross_orientation_energy
    (α : A → ℂ) (S : Q → Finset R) (u : Q → R → F → A → ℂ)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (z : Z) (hz : WithinTestAgreement (actualTestSpace α S u) z)
    (k : F) (q q' : Q) (r s r' s' r₀ r₁ : R)
    (hr : r∈S q) (hs : s∈S q) (hn : r≠s)
    (hr' : r'∈S q') (hs' : s'∈S q') (hn' : r'≠s')
    (hrr : r≠r') (hss : s≠s') (h0 : r₀∈S q) (h1 : r₁∈S q') :
    (∑ i, ∑ i', ∑ j, ∑ j',
      testEval z (q,r,s,i,j) (wordDouble α r r' (u q r i) (u q' r' i')) *
      star (testEval z (q',r',s',i',j') (wordDouble α s s' (u q s j) (u q' s' j')))) =
      (testMass α S u four z k q r₀) * star (testMass α S u four z k q' r₁) := by
  let zz : (Bool×(F×F))×D → ℂ := fun p => if p.1.1=false then
    z ((q,r,s,p.1.2.1,p.1.2.2),p.2) else z ((q',r',s',p.1.2.1,p.1.2.2),p.2)
  have ff (i j : F) (v : D→ℂ) : crossEval zz (false,(i,j)) v = testEval z (q,r,s,i,j) v := by
    simp [crossEval,testEval,zz]
  have tt (i j : F) (v : D→ℂ) : crossEval zz (true,(i,j)) v = testEval z (q',r',s',i,j) v := by
    simp [crossEval,testEval,zz]
  have hz' : ∀ side (p p' : F×F) (v : D→ℂ),
      v∈crossSpaces α r s r' s' (u q r) (u q s) (u q' r') (u q' s') (side,p) →
      v∈crossSpaces α r s r' s' (u q r) (u q s) (u q' r') (u q' s') (side,p') →
      crossEval zz (side,p) v = crossEval zz (side,p') v := by
    rintro side ⟨i,j⟩ ⟨i',j'⟩ v e f
    cases side
    · simp only [ff]
      apply hz (q,r,s,i,j) (q,r,s,i',j') _ rfl
      · simpa [crossSpaces,actualTestSpace,hr,hs,hn] using e
      · simpa [crossSpaces,actualTestSpace,hr,hs,hn] using f
    · simp only [tt]
      apply hz (q',r',s',i,j) (q',r',s',i',j') _ rfl
      · simpa [crossSpaces,actualTestSpace,hr',hs',hn'] using e
      · simpa [crossSpaces,actualTestSpace,hr',hs',hn'] using f
  have theEq := cross_block_kernel_energy α r s r' s' hrr hss
    (u q r) (u q s) (u q' r') (u q' s') (hu q' r' hr') (hu q s hs) zz hz' k k
  simp only [ff,tt] at theEq
  rw [theEq]
  have es : (∑ i, testEval z (q,r,s,i,k) (wordReplace α r (u q r i))) =
      testMass α S u four z k q r := by
    unfold testMass
    apply Finset.sum_congr rfl
    intro i _
    have hh := repSlot_mem S four q r hr
    apply hz (q,r,s,i,k) (q,r,repSlot S four q r,i,k) _ rfl
    · rw [actualTestSpace,if_pos ⟨hr,hs,hn⟩]
      exact Submodule.mem_sup_left (markedLine_word _ _ _)
    · rw [actualTestSpace,if_pos ⟨hr,hh.1,hh.2⟩]
      exact Submodule.mem_sup_left (markedLine_word _ _ _)
  have ets : (∑ j, testEval z (q',r',s',k,j) (wordReplace α s' (u q' s' j))) =
      testMass α S u four z k q' s' := by
    unfold testMass
    apply Finset.sum_congr rfl
    intro j _
    have hh := repSlot_mem S four q' s' hs'
    apply hz (q',r',s',k,j) (q',s',repSlot S four q' s',j,k) _ rfl
    · rw [actualTestSpace,if_pos ⟨hr',hs',hn'⟩]
      exact Submodule.mem_sup_right (markedLine_word _ _ _)
    · rw [actualTestSpace,if_pos ⟨hs',hh.1,hh.2⟩]
      exact Submodule.mem_sup_left (markedLine_word _ _ _)
  rw [es,ets,testMass_slot_independent α S u four hu z hz k q r r₀ hr h0,
    testMass_slot_independent α S u four hu z hz k q' s' r₁ hs' h1]

#print axioms test_cross_orientation_energy
end
end LeanSuite.PPTSlot
