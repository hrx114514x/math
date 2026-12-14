import Suite.PPTV15C1Kernel

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R : Type} [Fintype R] [DecidableEq R]

theorem actual_slot_selection (S : Q→Finset R) (four : ∀ q, (S q).card=4) :
    ∃ pick : ∀ q q', q≠q' → ChosenSlots S q q',
      ∀ q q' h, (pick q q' h).r ≠ (pick q q' h).s' ∧ (pick q q' h).s ≠ (pick q q' h).r' := by
  classical
  have H (q q' : Q) : ∃ s : ChosenSlots S q q', s.r≠s.s' ∧ s.s≠s.r' := by
    obtain ⟨r,hr,s,hs,r',hr',s',hs',hn,hn',hrr,hrs,hsr,hss⟩ :=
      available_pair_slots (four q) (four q')
    exact ⟨⟨r,s,r',s',hr,hs,hn,hr',hs',hn',hrr,hss⟩,hrs,hsr⟩
  exact ⟨fun q q' _ => Classical.choose (H q q'), fun q q' _ => Classical.choose_spec (H q q')⟩

theorem actual_references (S : Q→Finset R) (four : ∀ q, (S q).card=4) :
    ∃ r : Q→R, ∀ q, r q∈S q := by
  classical
  have e (q : Q) : ∃ r, r ∈ S q := Finset.card_pos.mp (by rw [four]; decide)
  exact ⟨fun q => Classical.choose (e q),fun q => Classical.choose_spec (e q)⟩

#print axioms actual_slot_selection
end
end LeanSuite.PPTSlot
