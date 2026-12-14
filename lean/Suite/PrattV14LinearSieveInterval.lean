import Suite.PrattV14ResidueIntervalCount
import Suite.PrattV14CosetCRTCoordinates

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

def forbiddenLinearResidues {I : Type*} (D : ℕ) (hD : Squarefree D)
    (a b : (p : ↥D.primeFactors)→I→ZMod p.val) (x : ZMod D) : Prop :=
  ∀ p : ↥D.primeFactors, ∃ i, a p i*(squarefreeCRT D hD x p)+b p i=0

def baseClassForbiddenResidues {I : Type*} (D B : ℕ) [NeZero B] (hD : Squarefree D)
    (a b : (p : ↥D.primeFactors)→I→ZMod p.val) (r₀ : ZMod B) : Finset (ZMod (D*B)) := by
  classical
  letI : NeZero D := ⟨hD.ne_zero⟩
  exact Finset.univ.filter (fun x => residueReductionRight D B x=r₀ ∧
    forbiddenLinearResidues D hD a b (residueReductionLeft D B x))

theorem baseClassForbiddenResidues_card {I : Type*} [Fintype I] (D B : ℕ) [NeZero B]
    (hD : Squarefree D) (hDB : D.Coprime B)
    (a b : (p : ↥D.primeFactors)→I→ZMod p.val) (r₀ : ZMod B)
    (ha : ∀ p i,a p i≠0)
    (hd : ∀ p i j,i≠j → a p i*b p j-a p j*b p i≠0) :
    (baseClassForbiddenResidues D B hD a b r₀).card=(Fintype.card I)^D.primeFactors.card := by
  classical
  letI : NeZero D := ⟨hD.ne_zero⟩
  let E := {y : ZMod D // forbiddenLinearResidues D hD a b y}
  let P := {x : ZMod (D*B) // residueReductionRight D B x=r₀ ∧
      forbiddenLinearResidues D hD a b (residueReductionLeft D B x)}
  let G := fixedComplementCRTFiber D B hDB r₀
  let e : P ≃ E :=
    {
      toFun := fun x=>⟨G ⟨x.val,x.prop.1⟩,x.prop.2⟩
      invFun := fun y=>⟨(G.symm y.val).val,(G.symm y.val).prop,
        show forbiddenLinearResidues D hD a b (G (G.symm y.val)) from
          (G.apply_symm_apply y.val).symm ▸ y.prop⟩
      left_inv := by
        intro x
        exact Subtype.ext (congrArg (fun a : {z : ZMod (D*B) // residueReductionRight D B z=r₀}=>a.val)
          (G.symm_apply_apply ⟨x.val,x.prop.1⟩))
      right_inv := by
        intro x
        exact Subtype.ext (G.apply_symm_apply x.val)
    }
  have Hcard : Fintype.card P = (baseClassForbiddenResidues D B hD a b r₀).card :=
    Fintype.card_of_subtype _ (fun x => by simp [baseClassForbiddenResidues,P])
  rw [← Hcard,← Nat.card_eq_fintype_card, Nat.card_congr e]
  exact squarefree_linear_forbidden_card D hD a b ha hd

/-- The manuscript's actual sieve count for a prescribed base residue:
    the main term is interval length times k^ω(D)/(B·D), with explicit
    absolute error at most k^ω(D). No asymptotic inference is used. -/
theorem base_class_linear_sieve_interval {I : Type*} [Fintype I] (D B N q : ℕ) [NeZero B]
    (hD : Squarefree D) (hDB : D.Coprime B)
    (a b : (p : ↥D.primeFactors)→I→ZMod p.val) (r₀ : ZMod B)
    (ha : ∀ p i,a p i≠0)
    (hd : ∀ p i j,i≠j → a p i*b p j-a p j*b p i≠0) :
    |(((Finset.range N).filter (fun i=>((q+i:ℕ):ZMod (D*B)) ∈
        baseClassForbiddenResidues D B hD a b r₀)).card:ℝ) -
     (N:ℝ)*((Fintype.card I)^D.primeFactors.card:ℕ)/(D*B:ℕ)| ≤
        ((Fintype.card I)^D.primeFactors.card:ℕ) := by
  letI : NeZero D := ⟨hD.ne_zero⟩
  simpa only [baseClassForbiddenResidues_card D B hD hDB a b r₀ ha hd,Nat.cast_mul] using
    residue_set_interval_endpoint_bound (D*B) q N (baseClassForbiddenResidues D B hD a b r₀)

#print axioms baseClassForbiddenResidues_card
#print axioms base_class_linear_sieve_interval
end
end Pratt
