import Suite.PPTV23QuantitativeCounts

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section

/-- From the source's general-position bound on vanishing overlaps,
the claimed common active triple exists for any q target vectors. -/
theorem redundant_seed_active_triple (q : ℕ) (M : Type) [Fintype M] [DecidableEq M]
    (hm : Fintype.card M=(2*q+3)*(2*q+4)/2)
    (Conf : Fin q→Finset M) (hc : ∀ j,(Conf j).card≤2*q+2) :
    ∃ T : Finset M, T.card=3 ∧ ∀ x∈T,∀ j,x∉Conf j := by
  let U : Finset M := Finset.univ.biUnion Conf
  have cu : U.card≤q*(2*q+2) := by
    calc
      _ ≤ ∑ j : Fin q,(Conf j).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin q,(2*q+2) := Finset.sum_le_sum (fun j _ => hc j)
      _ = _ := by simp
  let A : Finset M := Finset.univ \ U
  have hA : 3≤A.card := by
    dsimp [A]
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,hm]
    have H : q*(2*q+2)+3≤(2*q+3)*(2*q+4)/2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0<(2:ℕ))).2
      nlinarith
    omega
  obtain ⟨T,hT,hn⟩ := Finset.exists_subset_card_eq hA
  refine ⟨T,hn,fun x hx j hj => ?_⟩
  have xA : x∈Finset.univ \ U := hT hx
  have xU : x∈U := Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hj⟩
  exact (Finset.mem_sdiff.mp xA).2 xU

/-- Exact threshold count used in the redundancy update: a current
tensor plus one projected tensor per past occurrence and target. -/
theorem slice_budget_bound (s q n : ℕ) (I : Type) [Fintype I]
    (h : Fintype.card I≤n*s) :
    Fintype.card (Fin q × Option I)≤(1+n*s)*q := by
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_option]
  rw [Nat.mul_comm q]
  apply Nat.mul_le_mul_right
  omega

#print axioms redundant_seed_active_triple
#print axioms slice_budget_bound
end
end LeanSuite.PPTSlot
