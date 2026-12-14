import Suite.PPTV24ProbeTensorInvariants
import Suite.PPTV23ReversibleReadoutReverse
namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators ComplexOrder Kronecker Topology
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi

theorem trialPower_hsAdjoint (X : C) (n : ℕ) :
    hsAdjointChoi (trialPower X n)=trialPower (hsAdjointChoi X) n := by
  induction n with
  | zero => ext i j; simp [trialPower,hsAdjointChoi,swapParties]
  | succ n ih =>
    ext i j
    change star (X (i.2.1,i.1.1) (j.2.1,j.1.1)*trialPower X n (i.2.2,i.1.2) (j.2.2,j.1.2))=_
    rw [star_mul']
    exact congrArg (fun z => hsAdjointChoi X (i.1.1,i.2.1) (j.1.1,j.2.1)*z) (congrFun (congrFun ih (i.1.2,i.2.2)) (j.1.2,j.2.2))

theorem probeTensorChannel_selfAdjoint (G : L) (h : HSSelfAdjoint G) (n : ℕ) :
    HSSelfAdjoint (probeTensorChannel G n) := by
  apply choi_hsSymmetric_selfAdjoint
  rw [probeTensorChannel,choi_mapFromChoi,trialPower_hsAdjoint,hs_choi_symmetric_full _ h]

theorem trialPower_continuous (n : ℕ) :
    Continuous (trialPower (A:=A) (B:=A) · n) := by
  induction n with
  | zero =>
    change Continuous (fun _ : C => (fun _ _ => (1:ℂ)) : C→trialMatrix A A 0)
    exact continuous_const
  | succ n ih =>
    change Continuous (fun X : C =>
      fun (i j : trialTower A (n+1)×trialTower A (n+1)) =>
        X (i.1.1,i.2.1) (j.1.1,j.2.1)*trialPower X n (i.1.2,i.2.2) (j.1.2,j.2.2))
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have a : Continuous (fun X : C => X (i.1.1,i.2.1) (j.1.1,j.2.1)) :=
      (continuous_apply (j.1.1,j.2.1)).comp (continuous_apply (i.1.1,i.2.1))
    have b : Continuous (fun X : trialMatrix A A n => X (i.1.2,i.2.2) (j.1.2,j.2.2)) :=
      (continuous_apply (j.1.2,j.2.2)).comp (continuous_apply (i.1.2,i.2.2))
    exact a.mul (b.comp ih)

theorem trialPower_identity_matrix (n : ℕ) : trialPower (1:C) n=1 := by
  induction n with
  | zero =>
    ext p q
    have e : p=q := Subsingleton.elim (α:=Unit×Unit) _ _
    subst q
    simp [trialPower]
  | succ n ih =>
    ext p q
    let c := Equiv.prodProdProdComm A (trialTower A n) A (trialTower A n)
    change (1:C) (c p).1 (c q).1*trialPower (1:C) n (c p).2 (c q).2=_
    rw [ih]
    change ((1:C)⊗ₖ(1:trialMatrix A A n)) (c p) (c q)=_
    rw [Matrix.one_kronecker_one]
    simp [Matrix.one_apply]

theorem probeTensorChannel_depolarizing_choi (n : ℕ) :
    J (probeTensorChannel (depolarizeMap:L) n)=
      J (depolarizeMap : Matrix (trialTower A n) (trialTower A n) ℂ→ₗ[ℂ]
        Matrix (trialTower A n) (trialTower A n) ℂ) := by
  rw [probeTensorChannel,choi_mapFromChoi,depolarizeMap_choi,trialPower_complex_smul,trialPower_identity_matrix,
    depolarizeMap_choi,trialTower_card]
  push_cast
  rw [inv_pow]

#print axioms probeTensorChannel_selfAdjoint
#print axioms probeTensorChannel_depolarizing_choi
end
end LeanSuite.PPTSlot
