import Suite.PPTV24SiteProductChoi
import Suite.PPTV24EntropyReindex
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalL)
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M

def siteTowerBuild : ∀ n,(Fin n→A)→trialTower A n
  | 0, _ => ()
  | n+1, f => (f 0,siteTowerBuild n (fun i=>f i.succ))

theorem siteTowerBuild_left (n : ℕ) (p : trialTower A n) :
    siteTowerBuild n (trialRead n p)=p := by
  induction n with
  | zero => change ()=p; cases p; rfl
  | succ n ih =>
    change (p.1,siteTowerBuild n (fun i=>trialRead n p.2 i))=(p.1,p.2)
    rw [ih]

theorem siteTowerBuild_right (n : ℕ) (f : Fin n→A) :
    trialRead n (siteTowerBuild n f)=f := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact congrFun (ih (fun j=>f j.succ)) i

def siteTowerEquiv (n : ℕ) : trialTower A n≃(Fin n→A) :=
  ⟨trialRead n, siteTowerBuild n,siteTowerBuild_left n,siteTowerBuild_right n⟩

theorem siteTower_read (n : ℕ) (p : trialTower A n) (i : Fin n) :
    siteTowerEquiv n p i=trialRead n p i := rfl

theorem siteProductChoi_trial (G : L) (n : ℕ) :
    siteProductChoi (I:=Fin n) (fun _=>G)=
      entropySquareReindex (Equiv.prodCongr (siteTowerEquiv n) (siteTowerEquiv n))
        (trialPower (PPTChoi.choi G) n) := by
  ext p q
  unfold entropySquareReindex
  rw [Matrix.submatrix_apply,trialPower_read]
  simp only [siteProductChoi,Equiv.prodCongr_symm,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,←siteTower_read,Equiv.apply_symm_apply]

theorem siteProductMap_fin_choi_psd (G : L) (c : (PPTChoi.choi G).PosSemidef) (n : ℕ) :
    (PPTChoi.choi (siteProductMap (I:=Fin n) (fun _=>G))).PosSemidef := by
  rw [siteProductMap,choi_mapFromChoi,siteProductChoi_trial]
  exact (trialPower_pos _ c n).submatrix _

#print axioms siteProductMap_fin_choi_psd
end
end LeanSuite.PPTSlot
