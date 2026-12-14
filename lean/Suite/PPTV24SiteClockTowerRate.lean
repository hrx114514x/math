import Suite.PPTV24SiteClockRate
import Suite.PPTV24FastResetAmplifiedFar
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (marginalL)
noncomputable section
variable {A R : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype R] [DecidableEq R] [Nonempty R]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "H" => fun n : ℕ => Matrix (R×trialTower A n) (R×trialTower A n) ℂ

theorem marginalL_siteTower_reindex (n : ℕ) (X : H n) :
    marginalL (entropySquareReindex (Equiv.prodCongr (Equiv.refl R) (siteTowerEquiv n)) X)=marginalL X := by
  ext r s
  exact Equiv.sum_comp (siteTowerEquiv n).symm (fun a=>X (r,a) (s,a))

theorem siteTower_referenceDeficit (n : ℕ) (X : H n) (p : X.PosSemidef) :
    let e := Equiv.prodCongr (Equiv.refl R) (siteTowerEquiv n)
    referenceEntropyDeficit (entropySquareReindex e X) (p.submatrix _) = referenceEntropyDeficit X p := by
  dsimp only
  unfold referenceEntropyDeficit
  rw [vonNeumannSpectral_congr _ _ (marginalL_siteTower_reindex n X),
    entropySquareReindex_entropy _ X p.1]
  congr 2
  exact congrArg (fun k : ℕ=>Real.log k) (Fintype.card_congr (siteTowerEquiv (A:=A) n)).symm

theorem siteTower_amplified_agree (G : L) (n : ℕ) (X : H n) :
    let e := Equiv.prodCongr (Equiv.refl R) (siteTowerEquiv n)
    amplifiedEndo (siteProductMap (I:=Fin n) (fun _=>G)) (entropySquareReindex e X)=
      entropySquareReindex e (amplifiedEndo (probeTensorChannel G n) X) := by
  dsimp only
  ext p q
  let e := siteTowerEquiv (A:=A) n
  let B0 := Matrix.of (fun a b : trialTower A n=>X (p.1,a) (q.1,b))
  change siteProductMap (I:=Fin n) (fun _=>G) (entropySquareReindex e B0) p.2 q.2 =
    (probeTensorChannel G n B0) (e.symm p.2) (e.symm q.2)
  rw [siteProductMap_trial]
  have eq : entropySquareReindex e.symm (entropySquareReindex e B0)=B0 := by
    ext a b
    simp [entropySquareReindex,Matrix.submatrix_apply]
  rw [eq]
  rfl

theorem probeTensorClock_rate_mixDepolarize (G : L) (cp : (PPTChoi.choi G).PosSemidef)
    (gu : G 1=1) (gt : ∀ X,(G X).trace=X.trace) (u : ℝ) (u0 : 0≤u) (u1 : u≤1)
    (n : ℕ) (X : H n) (px : X.PosSemidef) (tx : X.trace.re=1)
    (py : (amplifiedEndo (probeTensorChannel (mixDepolarize G u) n) X).PosSemidef) :
    referenceEntropyDeficit (amplifiedEndo (probeTensorChannel (mixDepolarize G u) n) X) py ≤
      u*referenceEntropyDeficit X px := by
  let e := Equiv.prodCongr (Equiv.refl R) (siteTowerEquiv (A:=A) n)
  have t' : (entropySquareReindex e X).trace.re=1 := by
    rw [entropySquareReindex_trace,tx]
  let Y := amplifiedEndo (probeTensorChannel (mixDepolarize G u) n) X
  let Z := amplifiedEndo (siteProductMap (I:=Fin n) (fun _=>mixDepolarize G u)) (entropySquareReindex e X)
  have eq : Z=entropySquareReindex e Y := siteTower_amplified_agree _ _ _
  have pz : Z.PosSemidef := by
    rw [eq]
    exact py.submatrix _
  have rate := siteTensorRate_mixDepolarize G cp gu gt u u0 u1 n (entropySquareReindex e X) (px.submatrix _) t' pz
  change referenceEntropyDeficit Z pz ≤ _ at rate
  have eqD (P Q : Matrix (R×(Fin n→A)) (R×(Fin n→A)) ℂ) (e : P=Q)
      (hp : P.PosSemidef) (hq : Q.PosSemidef) :
      referenceEntropyDeficit P hp=referenceEntropyDeficit Q hq := by
    subst Q
    rfl
  rwa [eqD _ _ eq pz (py.submatrix _),siteTower_referenceDeficit n Y py,siteTower_referenceDeficit n X px] at rate

#print axioms probeTensorClock_rate_mixDepolarize
end
end LeanSuite.PPTSlot
