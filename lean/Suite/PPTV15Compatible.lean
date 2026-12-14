import Suite.PPTV15Marks

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
noncomputable section
variable {R B F A : Type}
variable [Fintype R] [Fintype B] [Fintype F] [Nonempty F]
variable [DecidableEq R] [DecidableEq F]
variable [AddCommGroup A] [Module ℂ A]

def Compatible (P : F → Matrix B B ℂ) (U : F → Submodule ℂ A)
    (α : A) (v : Tensor R B) (T : Finset R) : Prop :=
  ∃ S : Finset R, S ⊆ T ∧ S.card=4 ∧ ∃ J : R → Finset F,
    (∀ r ∈ S, α ∈ ⨆ i ∈ J r, U i) ∧
    (∀ r ∈ S, ∀ s ∈ S, r ≠ s → ∀ i ∈ J r, ∀ j ∈ J s,
      slotAct s (P j) (slotAct r (P i) v) ≠ 0)

theorem compatible_of_independent (P : F → Matrix B B ℂ) (U : F → Submodule ℂ A)
    (α : A) (v : Tensor R B) (hv : v ≠ 0)
    (cover : ∀ z : B → ℂ, z ≠ 0 → α ∈ ⨆ i, ⨆ (_ : P i *ᵥ z ≠ 0), U i)
    (T S : Finset R) (hST : S ⊆ T) (hS : S.card=4)
    (hn : ∀ r ∈ S, ∀ s ∈ S, r ≠ s → ¬ conflict P v r s) :
    Compatible P U α v T := by
  classical
  let J (r : R) : Finset F := Finset.univ.filter (active P v r)
  refine ⟨S,hST,hS,J,?_,?_⟩
  · intro r hr
    obtain ⟨x,hx⟩ := exists_nonzero_slice r v hv
    have C := cover (slice r x v) hx
    have hle : (⨆ i, ⨆ (_ : P i *ᵥ slice r x v ≠ 0), U i) ≤ ⨆ i ∈ J r, U i := by
      apply iSup_le
      intro i
      apply iSup_le
      intro hi
      exact le_iSup_of_le i (le_iSup_of_le
        (show i ∈ J r from Finset.mem_filter.mpr ⟨Finset.mem_univ _,active_of_slice r x _ v hi⟩) le_rfl)
    exact hle C
  · intro r hr s hs ne i hi j hj hz
    exact hn r hr s hs ne ⟨ne,i,j,(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2,hz⟩

theorem compatible_backstep (P : F → Matrix B B ℂ) (U : F → Submodule ℂ A)
    (α : A) (v : Tensor R B) (T : Finset R) (r : R) (i : F)
    (h : Compatible P U α (slotAct r (P i) v) (T.erase r)) :
    Compatible P U α v T := by
  classical
  obtain ⟨S,hS,h4,J,hc,hj⟩ := h
  refine ⟨S,hS.trans (Finset.erase_subset _ _),h4,J,hc,?_⟩
  intro s hs t ht ne p hp q hq
  have sn : s ≠ r := Finset.ne_of_mem_erase (hS hs)
  have tn : t ≠ r := Finset.ne_of_mem_erase (hS ht)
  exact slotAct_pair_backward tn.symm sn.symm _ _ _ _ (hj s hs t ht ne p hp q hq)

/-- The original compatible four-slots lemma for exact finite tensor
coordinate arrays. The one-slot action can in particular be any family
of orthogonal projections; only their support test is used here.
The proof permits fully entangled tensors across all Bob slots. -/
theorem exact_four_compatible_slots (P : F → Matrix B B ℂ) (U : F → Submodule ℂ A)
    (α : A) (v : Tensor R B) (hv : v ≠ 0)
    (cover : ∀ z : B → ℂ, z ≠ 0 → α ∈ ⨆ i, ⨆ (_ : P i *ᵥ z ≠ 0), U i)
    (count : Fintype.card R = 64*(Fintype.card F*Fintype.card F)) :
    Compatible P U α v Finset.univ := by
  classical
  let s := Fintype.card F
  let N := Fintype.card R
  let d := 8*s
  have sp : 0 < s := Fintype.card_pos
  have dp : 0 < d := Nat.mul_pos (by decide) sp
  have hN : N=64*(s*s) := count
  have ds : s*d=8*(s*s) := by dsimp only [d]; ring
  have solve (m : ℕ) : ∀ (w : Tensor R B) (T : Finset R),
      w ≠ 0 → (markSet P w T).card=m →
      (markSet P w T).card+d*(N-T.card)≤N*s → Compatible P U α w T := by
    induction m using Nat.strong_induction_on with
    | h m IH =>
      intro w T hw hm budget
      have tN : T.card≤N := Finset.card_le_univ _
      have le0 : d*(N-T.card) ≤ N*s := by omega
      have le1 : (8*(N-T.card))*s ≤ N*s := by
        convert le0 using 1
        dsimp only [d]
        ring
      have le2 : 8*(N-T.card)≤N := Nat.le_of_mul_le_mul_right le1 sp
      have half : 32*(s*s)≤T.card := by omega
      obtain h | h := four_or_high_degree (conflict P w) (conflict_symmetric P w) s sp T half
      · obtain ⟨S,hST,hS,hI⟩ := h
        exact compatible_of_independent P U α w hw cover T S hST hS hI
      · obtain ⟨r,hr,hh⟩ := h
        have degree : Fintype.card F*d ≤ (T.filter (conflict P w r)).card := by
          rw [show Fintype.card F=s from rfl,ds]
          exact hh
        obtain ⟨i,hi⟩ := marked_choice_of_high_degree P w T r d degree
        let w' := slotAct r (P i) w
        let T' := T.erase r
        obtain ⟨dec,nonzero⟩ := deletion_budget P w T r i
        have used : d+(markSet P w' T').card≤(markSet P w T).card :=
          (Nat.add_le_add_right hi _).trans dec
        have w'ne : w' ≠ 0 := nonzero (dp.trans_le hi)
        have mm : (markSet P w' T').card < m := by omega
        have tt : T'.card=T.card-1 := Finset.card_erase_of_mem hr
        have tpos : 0 < T.card := Finset.card_pos.mpr ⟨r,hr⟩
        have cz : N-T'.card=(N-T.card)+1 := by omega
        have cost : d*(N-T'.card)=d*(N-T.card)+d := by rw [cz,Nat.mul_add,Nat.mul_one]
        have budget' : (markSet P w' T').card+d*(N-T'.card)≤N*s := by omega
        exact compatible_backstep P U α w T r i (IH _ mm w' T' w'ne rfl budget')
  apply solve _ v Finset.univ hv rfl
  change (markSet P v Finset.univ).card+d*(N-Fintype.card R)≤N*s
  have zz : N-Fintype.card R=0 := Nat.sub_self _
  rw [zz,mul_zero,add_zero]
  simpa only [Finset.card_univ] using markSet_bound P v (Finset.univ : Finset R)

#print axioms exact_four_compatible_slots
end
end LeanSuite.PPTSlot
