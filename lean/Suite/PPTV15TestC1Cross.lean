import Suite.PPTV15TestCross
import Suite.PPTV15BlockForm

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

def actualC1Cross (α : A → ℂ) (u : Q → R → F → A → ℂ)
    (q q' : Q) (r s r' s' : R) : M :=
  ∑ i, ∑ i', ∑ j, ∑ j', actualSymBlock (q,r,s,i,j) (q',r',s',i',j')
    (wordDouble α r r' (u q r i) (u q' r' i'))
    (wordDouble α s s' (u q s j) (u q' s' j'))

theorem sum_swap_quartet (f : F→F→F→F→ℂ) :
    (∑ i, ∑ i', ∑ j, ∑ j', f i i' j j') = ∑ j, ∑ j', ∑ i, ∑ i', f i i' j j' := by
  calc
    _ = ∑ i, ∑ j, ∑ i', ∑ j', f i i' j j' := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ i', ∑ j', f i i' j j' := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ j', ∑ i', f i i' j j' := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm

theorem testEval_swap_slots
    (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (z : Z) (hz : WithinTestAgreement (actualTestSpace α S u) z)
    (q : Q) (r s : R) (i j : F) (hr : r∈S q) (hs : s∈S q) (hn : r≠s)
    (w : D→ℂ) (hw : w∈actualTestSpace α S u (q,r,s,i,j)) :
    testEval z (q,r,s,i,j) w = testEval z (q,s,r,j,i) w := by
  apply hz (q,r,s,i,j) (q,s,r,j,i) w rfl hw
  rw [actualTestSpace,if_pos ⟨hr,hs,hn⟩] at hw
  rw [actualTestSpace,if_pos ⟨hs,hr,hn.symm⟩,sup_comm]
  exact hw

theorem actualC1Cross_energy
    (α : A → ℂ) (S : Q → Finset R) (u : Q → R → F → A → ℂ)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (z : Z) (hz : WithinTestAgreement (actualTestSpace α S u) z)
    (k : F) (q q' : Q) (r s r' s' r₀ r₁ : R)
    (hr : r∈S q) (hs : s∈S q) (hn : r≠s)
    (hr' : r'∈S q') (hs' : s'∈S q') (hn' : r'≠s')
    (hrr : r≠r') (hss : s≠s') (h0 : r₀∈S q) (h1 : r₁∈S q') :
    form (actualC1Cross α u q q' r s r' s') z z =
      (testMass α S u four z k q r₀) * star (testMass α S u four z k q' r₁) := by
  let U (i i' : F) := wordDouble α r r' (u q r i) (u q' r' i')
  let V (j j' : F) := wordDouble α s s' (u q s j) (u q' s' j')
  let f (i i' j j' : F) :=
    testEval z (q,r,s,i,j) (U i i') * star (testEval z (q',r',s',i',j') (V j j'))
  let g (i i' j j' : F) :=
    testEval z (q,r,s,i,j) (V j j') * star (testEval z (q',r',s',i',j') (U i i'))
  let c : ℂ := (testMass α S u four z k q r₀) * star (testMass α S u four z k q' r₁)
  have fsum : (∑ i, ∑ i', ∑ j, ∑ j', f i i' j j') = c :=
    test_cross_orientation_energy α S u four hu z hz k q q' r s r' s' r₀ r₁
      hr hs hn hr' hs' hn' hrr hss h0 h1
  have gsum : (∑ i, ∑ i', ∑ j, ∑ j', g i i' j j') = c := by
    rw [sum_swap_quartet g]
    have e1 (i j j' : F) :
        testEval z (q,r,s,i,j) (V j j') = testEval z (q,s,r,j,i) (V j j') := by
      apply testEval_swap_slots α S u z hz q r s i j hr hs hn
      rw [actualTestSpace,if_pos ⟨hr,hs,hn⟩]
      exact Submodule.mem_sup_right (markedLine_double_fst _ _ _ hss _ _)
    have e2 (i i' j' : F) :
        testEval z (q',r',s',i',j') (U i i') = testEval z (q',s',r',j',i') (U i i') := by
      apply testEval_swap_slots α S u z hz q' r' s' i' j' hr' hs' hn'
      rw [actualTestSpace,if_pos ⟨hr',hs',hn'⟩]
      exact Submodule.mem_sup_left (markedLine_double_snd _ _ _ hrr _ _)
    simp only [g,e1,e2]
    exact test_cross_orientation_energy α S u four hu z hz k q q' s r s' r' r₀ r₁
      hs hr hn.symm hs' hr' hn'.symm hss hrr h0 h1
  simp only [actualC1Cross,form_finite_sum,symBlock_energy]
  change (∑ i, ∑ i', ∑ j, ∑ j', (1/2:ℂ)*(f i i' j j' + g i i' j j')) = c
  simp_rw [← Finset.mul_sum,Finset.sum_add_distrib]
  rw [fsum,gsum]
  ring

#print axioms actualC1Cross_energy
end
end LeanSuite.PPTSlot
