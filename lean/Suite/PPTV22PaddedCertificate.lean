import Suite.PPTV22PaddedCorner
import Suite.PPTV22IndexedCertificate

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section

variable {K : Type} [Fintype K] [DecidableEq K]
local notation "M" => Matrix K K ℂ
local notation "J" => PPTChoi.choi

theorem ptWord_one (A B : Type) [DecidableEq A] [DecidableEq B] :
    ptWord (1:Matrix (A×B) (A×B) ℂ)=1 := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  simp [ptWord,Matrix.one_apply,Prod.mk.injEq,eq_comm]

theorem ptLabel_one (A B : Type) [DecidableEq A] [DecidableEq B] :
    ptLabel (1:Matrix (A×B) (A×B) ℂ)=1 := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  simp [ptLabel,Matrix.one_apply,Prod.mk.injEq,eq_comm]

theorem one_entryRat (A : Type) [DecidableEq A] : EntryRat (1:Matrix A A ℂ) := by
  intro i j
  rw [Matrix.one_apply]
  split <;> first | exact coeffRat_one | exact coeffRat_zero

theorem depolarize_choi_rational_ppt :
    RationalPPTLink (J (depolarizeMap : M→ₗ[ℂ]M)) := by
  rw [depolarizeMap_choi]
  have hc : ((Fintype.card K:ℂ)⁻¹) = (((Fintype.card K:ℝ)⁻¹):ℂ) := by simp
  refine ⟨?_,?_,?_,entryRat_smul (one_entryRat (K×K)) ⟨(Fintype.card K:ℚ)⁻¹,by simp⟩⟩
  · rw [hc]
    have h : 0≤((Fintype.card K:ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card K))
    simpa only [Complex.ofReal_inv] using LeanSuite.GlueV10.real_smul_psd _ h (Matrix.PosSemidef.one : (1:Matrix (K×K) (K×K) ℂ).PosSemidef)
  · rw [ptWord_smul,ptWord_one]
  · change ((Fintype.card K:ℂ)⁻¹)•ptLabel (1:Matrix (K×K) (K×K) ℂ)=_
    rw [ptLabel_one]

theorem padded_choi_rational_ppt (G : M→ₗ[ℂ]M) (cg : RationalPPTLink (J G)) (r : ℕ) :
    RationalPPTLink (J (assembledBlockLinearMap (padTypes K r) (padMaps G r))) := by
  have links : ∀ i j, RationalPPTLink (J (padMaps G r i j)) := by
    intro i j
    cases i <;> cases j
    · exact cg
    · exact rationalPPTLink_zeros _ _
    · exact rationalPPTLink_zeros _ _
    · exact depolarize_choi_rational_ppt
  obtain ⟨p,w,l⟩ := assembled_choi_both_pt (padTypes K r) (padMaps G r)
    (fun i j => (links i j).1) (fun i j => (links i j).2.1) (fun i j => (links i j).2.2.1)
  exact ⟨p,w,l,assembled_directedChoirat _ _ (fun i j => (links i j).2.2.2)⟩

theorem noise_channel_cert (G : M→ₗ[ℂ]M) (cg : RationalPPTLink (J G))
    (hU : G 1=1) (hT : ∀ X, (G X).trace=X.trace) [Nonempty K]
    (t : ℚ) (t0 : 0≤t) (t1 : t<1) :
    let Theta := (t:ℂ)•G+(1-(t:ℂ))•depolarizeMap
    Theta 1=1 ∧ (∀ X, (Theta X).trace=X.trace) ∧ (J Theta).PosDef ∧ RationalPPTLink (J Theta) := by
  dsimp only
  have tR0 : 0≤(t:ℝ) := by exact_mod_cast t0
  have tR1 : (t:ℝ)<1 := by exact_mod_cast t1
  have eq : ((t:ℂ)•G+(1-(t:ℂ))•depolarizeMap) =
      ((t:ℝ):ℂ)•G+((1-(t:ℝ):ℝ):ℂ)•depolarizeMap := by push_cast; rfl
  have p := eq ▸ positive_choi_noise (A:=K) G cg.1 (t:ℝ) tR0 tR1
  have dd := (depolarize_choi_rational_ppt : RationalPPTLink (J (depolarizeMap : M→ₗ[ℂ]M)))
  have cardNZ : (Fintype.card K:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have dU : depolarizeMap (1:M)=1 := by simp [depolarizeMap_apply,Matrix.trace_one,cardNZ]
  have dT (X : M) : (depolarizeMap X).trace=X.trace := by
    simp [depolarizeMap_apply,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one,mul_assoc,mul_left_comm,cardNZ]
  refine ⟨?_,?_,p,?_,?_,?_,?_⟩
  · simp only [LinearMap.add_apply,LinearMap.smul_apply,hU,dU,← add_smul,add_sub_cancel,one_smul]
  · intro X
    simp only [LinearMap.add_apply,LinearMap.smul_apply,Matrix.trace_add,Matrix.trace_smul,hT,dT,← add_smul,add_sub_cancel,one_smul]
  · exact p.posSemidef
  · rw [choi_add_linear,choi_smul_linear,choi_smul_linear]
    have e : ptWord ((t:ℂ)•J G+(1-(t:ℂ))•J (depolarizeMap : M→ₗ[ℂ]M))=
      (t:ℂ)•ptWord (J G)+(1-(t:ℂ))•ptWord (J (depolarizeMap : M→ₗ[ℂ]M)) := rfl
    rw [e,cg.2.1,dd.2.1]
  · rw [choi_add_linear,choi_smul_linear,choi_smul_linear]
    have e : ptLabel ((t:ℂ)•J G+(1-(t:ℂ))•J (depolarizeMap : M→ₗ[ℂ]M))=
      (t:ℂ)•ptLabel (J G)+(1-(t:ℂ))•ptLabel (J (depolarizeMap : M→ₗ[ℂ]M)) := rfl
    rw [e,cg.2.2.1,dd.2.2.1]
  · rw [choi_add_linear,choi_smul_linear,choi_smul_linear]
    intro i j
    exact coeffRat_add (coeffRat_mul ⟨t,rfl⟩ (cg.2.2.2 i j))
      (coeffRat_mul (coeffRat_sub coeffRat_one ⟨t,rfl⟩) (dd.2.2.2 i j))

#print axioms padded_choi_rational_ppt
#print axioms noise_channel_cert
end
end LeanSuite.PPTSlot
