import Suite.PPTV24SiteTower
import Suite.PPTV24ProbeTensorComposition
import Suite.PPTV24ProbeTensorSeparable
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "P" => fun n : ℕ => Matrix (Fin n→A) (Fin n→A) ℂ

theorem mapFromChoi_reindex_same {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I≃J) (C : Matrix (I×I) (I×I) ℂ) (X : Matrix I I ℂ) :
    mapFromChoi (entropySquareReindex (Equiv.prodCongr e e) C) (entropySquareReindex e X)=
      entropySquareReindex e (mapFromChoi C X) := by
  ext p q
  let F (a b : I) := X a b*C (a,e.symm p) (b,e.symm q)
  change (∑ a,∑ b,F (e.symm a) (e.symm b))=∑ a,∑ b,F a b
  simp_rw [Equiv.sum_comp e.symm]
  exact Equiv.sum_comp e.symm (fun a=>∑ b,F a b)

theorem siteProductMap_trial (G : L) (n : ℕ) (X : P n) :
    siteProductMap (I:=Fin n) (fun _=>G) X=
      entropySquareReindex (siteTowerEquiv n)
        (probeTensorChannel G n (entropySquareReindex (siteTowerEquiv n).symm X)) := by
  rw [siteProductMap,siteProductChoi_trial,probeTensorChannel]
  have e : entropySquareReindex (siteTowerEquiv n) (entropySquareReindex (siteTowerEquiv n).symm X)=X := by
    ext i j
    simp [entropySquareReindex,Matrix.submatrix_apply]
  exact (congrArg _ e.symm).trans (mapFromChoi_reindex_same _ _ _)

theorem siteProductMap_fin_comp (G F : L) (n : ℕ) :
    (siteProductMap (I:=Fin n) (fun _=>G)).comp (siteProductMap (fun _=>F))=
      siteProductMap (fun _=>G.comp F) := by
  ext X p q
  change siteProductMap (I:=Fin n) (fun _=>G) (siteProductMap (fun _=>F) X) p q=_
  rw [siteProductMap_trial,siteProductMap_trial F,siteProductMap_trial (G.comp F)]
  have e (Y : Matrix (trialTower A n) (trialTower A n) ℂ) :
      entropySquareReindex (siteTowerEquiv n).symm (entropySquareReindex (siteTowerEquiv n) Y)=Y := by
    ext i j
    simp [entropySquareReindex,Matrix.submatrix_apply]
  rw [e,←LinearMap.comp_apply,probeTensorChannel_comp]

theorem siteProductMap_fin_unital (G : L) (g : G 1=1) (n : ℕ) :
    siteProductMap (I:=Fin n) (fun _=>G) 1=1 := by
  rw [siteProductMap_trial,entropySquareReindex_one,probeTensorChannel_unital G g,entropySquareReindex_one]

theorem siteProductMap_fin_TP (G : L) (g : ∀ X,(G X).trace=X.trace) (n : ℕ) (X : P n) :
    (siteProductMap (I:=Fin n) (fun _=>G) X).trace=X.trace := by
  rw [siteProductMap_trial,entropySquareReindex_trace,probeTensorChannel_tp G g,entropySquareReindex_trace]

#print axioms siteProductMap_fin_comp
#print axioms siteProductMap_fin_unital
end
end LeanSuite.PPTSlot
