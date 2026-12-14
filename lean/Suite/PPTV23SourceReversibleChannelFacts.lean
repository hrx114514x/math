import Suite.PPTV23SourceReversibleGraph
import Suite.PPTV23ResetChannel

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "D" => (depolarizeMap : L)
local notation "J" => PPTChoi.choi

theorem hs_identity_choi : hsAdjointChoi (J (LinearMap.id:L))=J (LinearMap.id:L) := by
  ext p q
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp [hsAdjointChoi,swapParties,PPTChoi.choi,Matrix.stdBasisMatrix,and_comm,eq_comm]

theorem hs_depolarizing_choi : hsAdjointChoi (J D)=J D := by
  rw [depolarizeMap_choi]
  ext p q
  by_cases h : p=q
  all_goals simp [hsAdjointChoi,swapParties,Matrix.one_apply,Matrix.smul_apply,star_mul',
    Complex.star_def,← Complex.ofReal_natCast,Prod.swap_inj,h]

theorem sourceWalk_hs_reverse {n leaves : ℕ} (K : ℕ) (F R : L)
    (rev : hsAdjointChoi (J F)=J R) (i j : sourceWalkVertex n leaves) :
    hsAdjointChoi (J (sourceWalkChannel K F R i j))=J (sourceWalkChannel K F R j i) := by
  have back : hsAdjointChoi (J R)=J F := by rw [←rev,hsAdjointChoi_involutive]
  cases i with
  | inr i => cases j <;> simp [sourceWalkChannel,hs_depolarizing_choi]
  | inl i =>
    cases j with
    | inr j => simp [sourceWalkChannel,hs_depolarizing_choi]
    | inl j =>
      by_cases l : i.val+1=j.val ∧ K∣j.val
      · have h : ¬(j.val+1=i.val ∧ K∣i.val) := by
          rintro ⟨h,_⟩
          have e := l.1
          omega
        simp [sourceWalkChannel,l,h,rev]
      · by_cases h : j.val+1=i.val ∧ K∣i.val
        · simp [sourceWalkChannel,l,h,back]
        · simp [sourceWalkChannel,l,h,hs_identity_choi]

theorem sourceWalk_channel_properties {n leaves : ℕ} (K : ℕ) (F R : L)
    (fu : F 1=1) (ru : R 1=1)
    (ft : ∀ X,(F X).trace=X.trace) (rt : ∀ X,(R X).trace=X.trace)
    (fp : (J F).PosSemidef) (rp : (J R).PosSemidef)
    (i j : sourceWalkVertex n leaves) :
    let G := sourceWalkChannel K F R i j
    G 1=1 ∧ (∀ X,(G X).trace=X.trace) ∧ (J G).PosSemidef := by
  have ident : (LinearMap.id:L) 1=1 ∧ (∀ X : M,((LinearMap.id:L) X).trace=X.trace) ∧
      (J (LinearMap.id:L)).PosSemidef := by
    exact ⟨rfl,fun _ => rfl,mapPower0_choi_psd F fp 0⟩
  have depol : D 1=1 ∧ (∀ X : M,(D X).trace=X.trace) ∧ (J D).PosSemidef := by
    have h := depolarize_bistock_actual (A:=A)
    refine ⟨h.1,h.2,?_⟩
    rw [depolarizeMap_choi,← Complex.ofReal_natCast,← Complex.ofReal_inv]
    exact LeanSuite.GlueV10.real_smul_psd _ (by positivity) Matrix.PosSemidef.one
  cases i <;> cases j <;> simp only [sourceWalkChannel]
  · split_ifs <;> first | exact ⟨fu,ft,fp⟩ | exact ⟨ru,rt,rp⟩ | exact ident
  · exact depol
  · exact depol
  · exact depol

#print axioms sourceWalk_hs_reverse
#print axioms sourceWalk_channel_properties
end
end LeanSuite.PPTSlot
