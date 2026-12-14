import Suite.PPTActivationActualChoiTransfer
import Suite.PPTActivationForwardSeedGame
namespace PPTActivationRepresented
open LeanSuite.PPTSlot
open scoped Matrix ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {A B C I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq I]

def PPTChoiPositive {U V : Type} [Fintype U] [Fintype V] (F : Matrix (U×V) (U×V) ℂ) : Prop :=
    F.PosSemidef ∧ (ptWord F).PosSemidef

theorem rectangular_tensor_local_PPT_representation
    (F : Matrix (A×B) (A×B) ℂ) (G : Matrix (B×C) (B×C) ℂ)
    (f : PPTChoiPositive F) (g : PPTChoiPositive G) :
    ∃ L : Matrix ((I→B)×(I→A)) ((I→B)×(I→A)) ℂ,
      ∃ R : Matrix ((I→B)×(I→C)) ((I→B)×(I→C)) ℂ,
      PPTChoiPositive L ∧ PPTChoiPositive R ∧
      mapFromChoi (jointLocalChoi L R) (omegaProjector (B:=I→B)) =
        partyTensorPower (fun _ : I=>entryContract F G) := by
  let TT := partyTensorPower (fun _ : I=>F)
  let RR := partyTensorPower (fun _ : I=>G)
  have tP : TT.PosSemidef := partyTensorPower_pos _ (fun _=>f.1)
  have tPT : (ptWord TT).PosSemidef := by
    change (ptWord (partyTensorPower (fun _ : I=>F))).PosSemidef
    rw [ptWord_partyTensorPower]
    exact partyTensorPower_pos _ (fun _=>f.2)
  have rP : RR.PosSemidef := partyTensorPower_pos _ (fun _=>g.1)
  have rPT : (ptWord RR).PosSemidef := by
    change (ptWord (partyTensorPower (fun _ : I=>G))).PosSemidef
    rw [ptWord_partyTensorPower]
    exact partyTensorPower_pos _ (fun _=>g.2)
  refine ⟨swapParties TT,RR,⟨swapParties_psd TT tP,swapParties_outputPT_psd TT tPT⟩,⟨rP,rPT⟩,?_⟩
  rw [actual_choi_transfer_of_rectangular_links,choi_prepend_actual,tensor_entryContract]

theorem actual_seed_scaled_two_PPT_links :
    ∃ F : Matrix (PPTLinks.A×PPTLinks.B) (PPTLinks.A×PPTLinks.B) ℂ,
    ∃ G : Matrix (PPTLinks.B×PPTLinks.B) (PPTLinks.B×PPTLinks.B) ℂ,
    PPTChoiPositive F ∧ PPTChoiPositive G ∧ PPTActivationSeed.normalizedSeed=entryContract F G := by
  let c : ℝ := (26351799309769088016:ℝ)⁻¹
  let F := (c:ℂ)•PPTLinks.FC
  let G := PPTLinks.GC
  have c0 : 0≤c := by dsimp [c]; positivity
  refine ⟨F,G,⟨PPTActivationEffects.nonneg_smul PPTLinks.link1_ppt.1 c0,?_⟩,PPTLinks.link2_ppt,?_⟩
  · change ((c:ℂ)•PPTLinks.pt PPTLinks.FC).PosSemidef
    exact PPTActivationEffects.nonneg_smul PPTLinks.link1_ppt.2 c0
  have h := PPTLinks.verified_two_links.2.2.2.2
  rw [entryContract_from_Choi] at h
  rw [PPTLinks.choi_ofChoi,PPTLinks.choi_ofChoi] at h
  have same (i : PPTLinks.A×PPTLinks.B) : PPTLinks.pack i = PPTPencilKernel.bp i := by
    apply Fin.ext
    change i.1.val*10+i.2.val=i.2.val+10*i.1.val
    omega
  have eq : entryContract PPTLinks.FC PPTLinks.GC=PPTPencilEntangled.statePaired := by
    rw [h]
    ext i j
    change PPTStateCertificate.stateC (PPTLinks.pack i) (PPTLinks.pack j)=
      PPTStateCertificate.stateC (PPTPencilKernel.bp i) (PPTPencilKernel.bp j)
    rw [same,same]
  have E : entryContract F G=(c:ℂ)•entryContract PPTLinks.FC PPTLinks.GC := by
    ext i j
    simp only [F,G,entryContract,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul, mul_assoc,Finset.mul_sum]
  rw [E,eq]
  simp only [PPTActivationSeed.normalizedSeed,c,Complex.ofReal_inv,Complex.ofReal_ofNat]

/-- The exact 6×10 state realizing perfect play and every actual tensor
power belong to the local-PPT image of a pure resource as required by the
operational zero-key theorem. No operational theorem is asserted here. -/
theorem actual_seed_every_copy_has_local_PPT_representation (n : ℕ) :
    ∃ L : Matrix ((Fin n→PPTLinks.B)×(Fin n→PPTLinks.A)) ((Fin n→PPTLinks.B)×(Fin n→PPTLinks.A)) ℂ,
      ∃ R : Matrix ((Fin n→PPTLinks.B)×(Fin n→PPTLinks.B)) ((Fin n→PPTLinks.B)×(Fin n→PPTLinks.B)) ℂ,
      PPTChoiPositive L ∧ PPTChoiPositive R ∧
      mapFromChoi (jointLocalChoi L R) (omegaProjector (B:=Fin n→PPTLinks.B)) =
        partyTensorPower (fun _ : Fin n=>PPTActivationSeed.normalizedSeed) := by
  obtain ⟨F,G,f,g,eq⟩ := actual_seed_scaled_two_PPT_links
  rw [eq]
  exact rectangular_tensor_local_PPT_representation (I:=Fin n) F G f g

#print axioms rectangular_tensor_local_PPT_representation
#print axioms actual_seed_every_copy_has_local_PPT_representation
end
end PPTActivationRepresented
