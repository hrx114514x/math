import Suite.PPTV23RationalizeChain
import Suite.PPTV22RawRationalCompletion
import Mathlib.Topology.MetricSpace.Pseudo.Pi

namespace LeanSuite.PPTSlot
open Set Filter
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
local notation "J" => PPTChoi.choi

variable {I : Type} [Fintype I] [DecidableEq I]
variable (H : I→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]

theorem quant_forward_power_corner_continuous (n : ℕ) (i j : I) :
    Continuous (fun X : ForwardChoi H =>
      J (dependentBlockPow H (fun a b=>mapFromChoi (X a b)) n i j)) := by
  induction n generalizing i j with
  | zero=>
    simp only [dependentBlockPow,choi_mapFromChoi]
    exact (continuous_apply j).comp (continuous_apply i)
  | succ n ih=>
    simp_rw [dependentBlockPow_choi_succ,choi_mapFromChoi]
    refine continuous_finset_sum _ (fun l _=>?_ )
    let L (X : ForwardChoi H) : Matrix (H i×H l) (H i×H l) ℂ :=
      J (dependentBlockPow H (fun a b=>mapFromChoi (X a b)) n i l)
    let R (X : ForwardChoi H) : Matrix (H l×H j) (H l×H j) ℂ := X l j
    have cL : Continuous L := ih i l
    have cR : Continuous R :=
      (continuous_apply j).comp (continuous_apply l)
    change Continuous (fun X : ForwardChoi H=>fun a b : H i×H j=>
      ∑ u : H l,∑ v : H l,L X (a.1,u) (b.1,v)*R X (u,a.2) (v,b.2))
    refine continuous_pi (fun a=>continuous_pi (fun b=>?_))
    refine continuous_finset_sum _ (fun u _=>continuous_finset_sum _ (fun v _=>?_))
    have left : Continuous (fun X : ForwardChoi H=>L X (a.1,u) (b.1,v)) :=
      (continuous_apply (b.1,v)).comp ((continuous_apply (a.1,u)).comp cL)
    have right : Continuous (fun X : ForwardChoi H=>R X (u,a.2) (v,b.2)) :=
      (continuous_apply (v,b.2)).comp ((continuous_apply (u,a.2)).comp cR)
    exact left.mul right

/-- Rationalization of a fixed dimension-tagged forward chain. It
keeps the exact original stage types, the forward zero pattern and
nonseparability of the terminal corner. -/
theorem quant_rationalize_fixed_real_forward {m : ℕ} (H : Fin (m+2)→Type)
    [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
    (X : ForwardChoi H) (hc : ∀ i,0<Fintype.card (H i))
    (hp : ∀ i j,RealPPTLink (X i j))
    (hz : ∀ i j : Fin (m+2),j.val≠i.val+1→X i j=0)
    (hnz : ∀ i j : Fin (m+2),j.val=i.val+1→X i j≠0)
    (hn : ¬productSeparable
      (J (dependentBlockPow H (fun a b=>mapFromChoi (X a b)) m 0 (Fin.last (m+1))))) :
    ∃ Y : ForwardChoi H, (∀ i j,RationalPPTLink (Y i j)) ∧
      (∀ i j : Fin (m+2),j.val≠i.val+1→Y i j=0) ∧
      (∀ i j : Fin (m+2),j.val=i.val+1→Y i j≠0) ∧
      ¬productSeparable
        (J (dependentBlockPow H (fun a b=>mapFromChoi (Y a b)) m 0 (Fin.last (m+1)))) := by
  classical
  let V : Set (ForwardChoi H) := {Y | ¬productSeparable
    (J (dependentBlockPow H (fun a b=>mapFromChoi (Y a b)) m 0 (Fin.last (m+1))))}
  have vO : IsOpen V := productSeparable_closed.isOpen_compl.preimage
    (quant_forward_power_corner_continuous H m 0 (Fin.last (m+1)))
  obtain ⟨U,hU,UV⟩:=(isOpen_pi_iff'.mp vO) X (show X∈V from hn)
  have boxes (i : Fin (m+2)) : ∃ W : ∀ j,Set (Matrix (H i×H j) (H i×H j) ℂ),
      (∀ j,IsOpen (W j) ∧ X i j∈W j) ∧ Set.univ.pi W⊆U i :=
    (isOpen_pi_iff'.mp (hU i).1) (X i) (hU i).2
  choose W hW WU using boxes
  have one (i j : Fin (m+2)) : ∃ Y : Matrix (H i×H j) (H i×H j) ℂ,
      Y∈W i j ∧ RationalPPTLink Y ∧
      (j.val≠i.val+1→Y=0) ∧ (j.val=i.val+1→Y≠0) := by
    by_cases c : j.val=i.val+1
    · letI : Nonempty (H i) := Fintype.card_pos_iff.mp (hc i)
      letI : Nonempty (H j) := Fintype.card_pos_iff.mp (hc j)
      let Ui : Set (Matrix (H i×H j) (H i×H j) ℂ) := W i j ∩ {0}ᶜ
      have o : IsOpen Ui := (hW i j).1.inter isClosed_singleton.isOpen_compl
      have C : X i j∈Ui := ⟨(hW i j).2,by simpa using hnz i j c⟩
      obtain ⟨Y,hY,_,rr⟩ := rationalize_real_PPT_link_in_neighborhood (X i j)
        (hp i j).1 (hp i j).2.1 (hp i j).2.2.1 (hp i j).2.2.2 Ui o C
      exact ⟨Y,hY.1,rr,fun e=>(e c).elim,fun _=>by simpa using hY.2⟩
    · exact ⟨0,by simpa only [hz i j c] using (hW i j).2,rationalPPTLink_zeros _ _,
        fun _=>rfl,fun e=>(c e).elim⟩
  choose Y memY ratY y0 yn using one
  refine ⟨Y,ratY,y0,yn,?_⟩
  apply UV
  intro i _
  apply WU i
  intro j _
  exact memY i j

theorem quant_directed_channel_from_fixed_real_forward {m : ℕ} (H : Fin (m+2)→Type)
    [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
    (X : ForwardChoi H) (hc : ∀ i,0<Fintype.card (H i))
    (hp : ∀ i j,RealPPTLink (X i j))
    (hz : ∀ i j : Fin (m+2),j.val≠i.val+1→X i j=0)
    (hnz : ∀ i j : Fin (m+2),j.val=i.val+1→X i j≠0)
    (hn : ¬productSeparable
      (J (dependentBlockPow H (fun a b=>mapFromChoi (X a b)) m 0 (Fin.last (m+1))))) :
    ∃ G : Matrix (Σ i,H i) (Σ i,H i) ℂ→ₗ[ℂ]Matrix (Σ i,H i) (Σ i,H i) ℂ,
    G 1=1 ∧ (∀ Z,(G Z).trace=Z.trace) ∧ (J G).PosSemidef ∧
    ptWord (J G)=J G ∧ ptLabel (J G)=J G ∧ EntryRat (J G) ∧
    ¬productSeparable (J (iterPositive G m)) ∧ productSeparable (J (iterPositive G (m+1))) := by
  obtain ⟨Y,hy,yz,yn,ye⟩:=quant_rationalize_fixed_real_forward H X hc hp hz hnz hn
  exact rational_directed_completion_from_raw_links H Y hc hy yz yn ye

#print axioms quant_rationalize_fixed_real_forward
#print axioms quant_directed_channel_from_fixed_real_forward
end
end LeanSuite.PPTSlot
