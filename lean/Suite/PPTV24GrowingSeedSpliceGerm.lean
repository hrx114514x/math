import Suite.PPTV24GrowingSeedFamilyGermTools
import Mathlib.Topology.Connected.PathConnected
namespace LeanSuite.PPTSlot
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
variable {B L : Type} [Fintype B] [DecidableEq B] [Fintype L]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "P" => (B→ℂ) × ℂ

theorem seed_regular_germ_splice_exchange
    (d : B→ℂ) (i : L→B) (σ : Equiv.Perm L) (ip : ∀ k,i (σ k)=i k)
    (qA qB : unitInterval→P) (zA zB : unitInterval→L→E)
    (qcA : Continuous qA) (qcB : Continuous qB)
    (zcA : ∀ k,Continuous (fun t=>zA t k)) (zcB : ∀ k,Continuous (fun t=>zB t k))
    (zhA : ∀ t k,(zA t k).1=(qA t).2) (zhB : ∀ t k,(zB t k).1=(qB t).2)
    (rgA : ∀ t k,seedHRegularAt d (i k) (qA t).1 (zA t k))
    (rgB : ∀ t k,seedHRegularAt d (i k) (qB t).1 (zB t k))
    (pMeet : qB 0=qA 1) (pClose : qB 1=qA 1)
    (zMeet : zB 0=zA 1) (zClose : zB 1=zA 1∘σ)
    (F : P→L→E) (fG : seedHFamilyGerm d i (qA 0) (zA 0) F)
    (D : (L→E)→ℂ) (Da : ∀ b,AnalyticAt ℂ D b) :
    (D∘F =ᶠ[𝓝 (qA 0)] 0) ↔ (D∘(fun x k=>F x (σ k)) =ᶠ[𝓝 (qA 0)] 0) := by
  obtain ⟨C,cG⟩ := seed_choose_family_germ d i (qA 1) (zA 1) (zhA 1) (rgA 1)
  let CP (x : P) (k : L) := C x (σ k)
  let FP (x : P) (k : L) := F x (σ k)
  have CGP : seedHFamilyGerm d i (qA 1) (zA 1∘σ) CP :=
    seed_family_germ_relabel d i _ _ σ ip C cG
  have FGP : seedHFamilyGerm d i (qA 0) (zA 0∘σ) FP :=
    seed_family_germ_relabel d i _ _ σ ip F fG
  have b0 : seedHFamilyGerm d i (qB 0) (zB 0) C := by rw [pMeet,zMeet]; exact cG
  have b1 : seedHFamilyGerm d i (qB 1) (zB 1) CP := by rw [pClose,zClose]; exact CGP
  let zAP (t : unitInterval) (k : L) := zA t (σ k)
  have zCP (k : L) : Continuous (fun t=>zAP t k) := zcA (σ k)
  have zHP (t : unitInterval) (k : L) : (zAP t k).1=(qA t).2 := zhA t (σ k)
  have rP (t : unitInterval) (k : L) : seedHRegularAt d (i k) (qA t).1 (zAP t k) := by
    rw [←ip k]
    exact rgA t (σ k)
  have A := seed_regular_family_path_germ_transport d i qA zA qcA zcA zhA rgA D Da 0 1 F C fG cG
  have B := seed_regular_family_path_germ_transport d i qB zB qcB zcB zhB rgB D Da 0 1 C CP b0 b1
  have K := seed_regular_family_path_germ_transport d i qA zAP qcA zCP zHP rP D Da 0 1 FP CP FGP CGP
  rw [pMeet,pClose] at B
  exact A.trans (B.trans K.symm)

#print axioms seed_regular_germ_splice_exchange
end
end LeanSuite.PPTSlot
