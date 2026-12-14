import Suite.PPTV24SiteProductResetApply
import Suite.PPTV24SiteTowerTransport
import Suite.PPTV24FastResetCompleteUmegaki
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A R : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype R] [DecidableEq R] [Nonempty R]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "H" => fun n : ℕ => Matrix (R×(Fin n→A)) (R×(Fin n→A)) ℂ

theorem siteResetChannel_comp (G : L) (gt : ∀ X,(G X).trace=X.trace) (u : ℝ) :
    (siteResetChannel u).comp G=mixDepolarize G u := by
  simp only [siteResetChannel,mixDepolarize,LinearMap.add_comp,LinearMap.smul_comp,LinearMap.id_comp,
    depolarize_absorbs G gt]

theorem siteTensorRate_mixDepolarize (G : L) (cp : (PPTChoi.choi G).PosSemidef)
    (gu : G 1=1) (gt : ∀ X,(G X).trace=X.trace) (u : ℝ) (u0 : 0≤u) (u1 : u≤1)
    (n : ℕ) (X : H n) (px : X.PosSemidef) (tx : X.trace.re=1)
    (py : (amplifiedEndo (siteProductMap (I:=Fin n) (fun _=>mixDepolarize G u)) X).PosSemidef) :
    referenceEntropyDeficit (amplifiedEndo (siteProductMap (fun _=>mixDepolarize G u)) X) py ≤
      u*referenceEntropyDeficit X px := by
  let E := siteProductMap (I:=Fin n) (fun _=>G)
  let F := siteProductMap (I:=Fin n) (fun _=>(siteResetChannel u : L))
  let Y := amplifiedEndo E X
  let pY := amplifiedEndo_pos E (siteProductMap_fin_choi_psd G cp n) X px
  have gT := siteProductMap_fin_TP G gt n
  have gU := siteProductMap_fin_unital G gu n
  have ty : Y.trace.re=1 := by
    change (amplifiedEndo E X).trace.re=1
    rw [amplifiedEndo_trace _ gT,tx]
  have oldS := complete_reference_entropy_unital E (siteProductMap_fin_choi_psd G cp n)
    gU gT X px
  have old : referenceEntropyDeficit Y pY≤referenceEntropyDeficit X px := by
    unfold referenceEntropyDeficit
    rw [vonNeumannSpectral_congr _ _ (amplifiedEndo_marginal E gT X)]
    exact sub_le_sub_left oldS _
  have rate := siteResetMixture_exact_rate u u0 u1 Y pY ty
  have comp : F.comp E=siteProductMap (I:=Fin n) (fun _=>mixDepolarize G u) := by
    dsimp [F,E]
    rw [siteProductMap_fin_comp,siteResetChannel_comp G gt]
  have e : amplifiedEndo (siteProductMap (I:=Fin n) (fun _=>mixDepolarize G u)) X =
      siteResetMixture u Y := by
    rw [←comp]
    change amplifyChannel (F.comp E) X=_
    rw [probe_amplify_comp]
    exact siteProductReset_apply u Y
  have eq (Y Z : H n) (e : Y=Z) (hY : Y.PosSemidef) (hZ : Z.PosSemidef) :
      referenceEntropyDeficit Y hY=referenceEntropyDeficit Z hZ := by
    subst Z
    rfl
  rw [eq _ _ e py (siteResetMixture_psd u u0 u1 Y pY)]
  exact rate.trans (mul_le_mul_of_nonneg_left old u0)

#print axioms siteTensorRate_mixDepolarize
end
end LeanSuite.PPTSlot
