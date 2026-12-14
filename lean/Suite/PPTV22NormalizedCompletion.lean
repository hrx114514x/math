import Suite.PPTV22FillCertificate
import Suite.PPTV22DeficitPSD
import Suite.PPTV22PreserveForward
import Suite.PPTV22DirectedIndex

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {m : ℕ}
variable (H : Fin (m+2)→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
local notation "J" => PPTChoi.choi

/-- The manuscript's actual directed channel, with its exact endpoint,
from equalized rational links with a nonseparable forward corner. -/
theorem normalized_directed_completion_exact (X : ForwardChoi H) (g : ℚ)
    (hg0 : (0:ℚ)≤g) (hg1 : (g:ℝ)<1) (hcard : ∀ i, 0<Fintype.card (H i))
    (hp : ∀ i j, RationalPPTLink (X i j))
    (hz : ∀ i j : Fin (m+2), j.val≠i.val+1 → X i j=0)
    (ht : ∀ i j : Fin (m+2), (X i j).trace=if j.val=i.val+1 then (g:ℂ) else 0)
    (hn : ¬productSeparable
      (J (dependentBlockPow H (fun i j => mapFromChoi (X i j)) m 0 (Fin.last (m+1))))) :
    let G := assembledBlockLinearMap H (directedCompletion H X g)
    G 1=1 ∧ (∀ Z, (G Z).trace=Z.trace) ∧ (J G).PosSemidef ∧
    ptWord (J G)=J G ∧ ptLabel (J G)=J G ∧
    ¬productSeparable (J (iterPositive G m)) ∧ productSeparable (J (iterPositive G (m+1))) := by
  let P := directedCompletion H X g
  obtain ⟨d,e⟩ := source_deficits_psd_real H X g hg1.le hp ht hz
  have mg0 : (0:ℝ)≤g := by exact_mod_cast hg0
  have mc (i : Fin (m+2)) : (g:ℝ)≤Fintype.card (H i) := by
    have z : (1:ℝ)≤Fintype.card (H i) := by exact_mod_cast hcard i
    linarith
  let s := sourceDeficitMass (m+1) (fun i => Fintype.card (H i)) (g:ℝ)
  let F := fillTransitionMap H (outgoingDeficit H X) (incomingDeficit H X)
    (fun i j => (s i j:ℂ))
  have fc (i j) := fillTransitionMap_certificate H (outgoingDeficit H X) (incomingDeficit H X)
    s (sourceDeficit_nonneg (m+1) (fun i => Fintype.card (H i)) (g:ℝ) mg0 mc)
    (fun i => (d i).1) (fun i => (e i).1) (fun i => (d i).2) (fun i => (e i).2) i j
  have cj (i j) : J (P i j)=X i j+J (F i j) := by
    change J (mapFromChoi (X i j)+F i j)=_
    rw [choi_add_linear,choi_mapFromChoi]
  have pc (i j) : (J (P i j)).PosSemidef ∧
      ptWord (J (P i j))=J (P i j) ∧ ptLabel (J (P i j))=J (P i j) := by
    rw [cj]
    refine ⟨(hp i j).1.add (fc i j).1, ?_, ?_⟩
    · have addW : ptWord (X i j+J (F i j))=ptWord (X i j)+ptWord (J (F i j)) := rfl
      rw [addW,(hp i j).2.1,(fc i j).2.1]
    · rw [ptLabel_add_explicit,(hp i j).2.2.1,(fc i j).2.2.1]
  obtain ⟨u,t⟩ := directedCompletion_bistochastic H X g hg1 hcard ht
  obtain ⟨p,w,l⟩ := assembled_choi_both_pt H P (fun i j => (pc i j).1)
    (fun i j => (pc i j).2.1) (fun i j => (pc i j).2.2)
  obtain ⟨no,yes⟩ := directed_block_EB_endpoint H P (fun i j => (pc i j).1)
    (fun i j far => by rw [cj,hz i j far,zero_add]; exact (fc i j).2.2.2)
    (by rw [actual_completion_corner_unchanged H X g (fun i j h => hz i j (by omega))]; exact hn)
  exact ⟨u,t,p,w,l,no,yes⟩

#print axioms normalized_directed_completion_exact
end
end LeanSuite.PPTSlot
