import Suite.PPTV22RationalFill
import Suite.PPTV22ScaledForward
import Suite.PPTV22NormalizedCompletion

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {m : ℕ}
variable (H : Fin (m+2)→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
local notation "J" => PPTChoi.choi

theorem rational_directed_completion_from_raw_links (X : ForwardChoi H)
    (hcard : ∀ i, 0<Fintype.card (H i))
    (hp : ∀ i j, RationalPPTLink (X i j))
    (hz : ∀ i j : Fin (m+2), j.val≠i.val+1 → X i j=0)
    (hnz : ∀ i j : Fin (m+2), j.val=i.val+1 → X i j≠0)
    (hn : ¬productSeparable
      (J (dependentBlockPow H (fun i j => mapFromChoi (X i j)) m 0 (Fin.last (m+1))))) :
    ∃ G : Matrix (Σ i,H i) (Σ i,H i) ℂ→ₗ[ℂ]Matrix (Σ i,H i) (Σ i,H i) ℂ,
    G 1=1 ∧ (∀ Z, (G Z).trace=Z.trace) ∧ (J G).PosSemidef ∧
      ptWord (J G)=J G ∧ ptLabel (J G)=J G ∧ EntryRat (J G) ∧
      ¬productSeparable (J (iterPositive G m)) ∧ productSeparable (J (iterPositive G (m+1))) := by
  classical
  let g : ℚ := 1/4
  have h (i j : Fin (m+2)) : ∃ c : ℝ, 0<c ∧
      RationalPPTLink ((c:ℂ)•X i j) ∧
      (((c:ℂ)•X i j):Matrix _ _ ℂ).trace = if j.val=i.val+1 then (g:ℂ) else 0 := by
    by_cases eq : j.val=i.val+1
    · obtain ⟨c,hc,hp0,ht,_,_⟩ := actual_normalized_link _ (hp i j) (hnz i j eq) g (by norm_num [g])
      exact ⟨c,hc,hp0,by simpa only [if_pos eq] using ht⟩
    · have z := hz i j eq
      refine ⟨1,one_pos,?_⟩
      simp only [Complex.ofReal_one,one_smul,z,if_neg eq,Matrix.trace_zero]
      exact ⟨z ▸ hp i j,trivial⟩
  choose c cp ct crt using h
  let Y : ForwardChoi H := fun i j => (c i j:ℂ) • X i j
  have y0 (i j : Fin (m+2)) (f : j.val≠i.val+1) : Y i j=0 := by simp [Y,hz i j f]
  have zero_map (i j : Fin (m+2)) (f : i.val+1<j.val) : mapFromChoi (X i j)=0 := by
    apply choi_injective_actual
    rw [choi_mapFromChoi,hz i j (by omega)]
    rfl
  obtain ⟨d,dp,de⟩ := positively_scaled_forward_power H (fun i j => mapFromChoi (X i j))
    zero_map c cp m 0 (Fin.last (m+1)) (by simp)
  have Eq : (fun i j => mapFromChoi (Y i j)) =
      fun i j => (c i j:ℂ)•mapFromChoi (X i j) := by
    funext i j
    exact mapFromChoi_smul_actual _ _
  have hnY : ¬productSeparable (J (dependentBlockPow H (fun i j => mapFromChoi (Y i j))
      m 0 (Fin.last (m+1)))) := by
    rw [Eq,de,choi_smul_linear,productSeparable_positive_scale_iff _ d dp]
    exact hn
  obtain ⟨u,t,p,w,l,no,yes⟩ := normalized_directed_completion_exact H Y g
    (by norm_num [g]) (by norm_num [g]) hcard ct y0 crt hnY
  let P := directedCompletion H Y g
  have rat := assembled_directedChoirat H P (rational_filledDirected_link H Y (fun i j => (ct i j).2.2.2) g)
  exact ⟨_,u,t,p,w,l,rat,no,yes⟩

#print axioms rational_directed_completion_from_raw_links
end
end LeanSuite.PPTSlot
