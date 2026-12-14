import Suite.PPTV24ProbeTensorChannel
import Suite.PPTV24BernoulliEntropyAverage
import Suite.PPTV23MixSemigroupReset
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
local notation "C" => Matrix (A×B) (A×B) ℂ

def trialRead {D : Type} : (n : ℕ) → trialTower D n → Fin n → D
  | 0,_,i => Fin.elim0 i
  | n+1,x,i => Fin.cases x.1 (trialRead n x.2) i

def trialChosenMatrix (X Y : C) (n : ℕ) (bits : Fin n→Bool) : trialMatrix A B n :=
  fun p q => ∏ i : Fin n,
    (if bits i then X else Y) (trialRead n p.1 i,trialRead n p.2 i)
      (trialRead n q.1 i,trialRead n q.2 i)

theorem trialPower_read (X : C) (n : ℕ) (p q : trialTower A n×trialTower B n) :
    trialPower X n p q=∏ i : Fin n,
      X (trialRead n p.1 i,trialRead n p.2 i) (trialRead n q.1 i,trialRead n q.2 i) := by
  induction n with
  | zero =>
    rw [trialPower]
    exact (Finset.prod_of_isEmpty _).symm
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    change X (p.1.1,p.2.1) (q.1.1,q.2.1)*trialPower X n (p.1.2,p.2.2) (q.1.2,q.2.2)=_
    rw [ih]
    rfl

theorem trialPower_independent_mixture (X Y : C) (u : ℝ) (n : ℕ) :
    trialPower ((u:ℂ)•X+((1-u:ℝ):ℂ)•Y) n =
      ∑ bits : Fin n→Bool, ((retainProb u bits:ℝ):ℂ)•trialChosenMatrix X Y n bits := by
  ext p q
  rw [trialPower_read,Matrix.sum_apply]
  let K (i : Fin n) (b : Bool) : ℂ :=
    ((if b then u else 1-u:ℝ):ℂ)*
      (if b then X else Y) (trialRead n p.1 i,trialRead n p.2 i)
        (trialRead n q.1 i,trialRead n q.2 i)
  have a (i : Fin n) : (((u:ℂ)•X+((1-u:ℝ):ℂ)•Y) (trialRead n p.1 i,trialRead n p.2 i)
      (trialRead n q.1 i,trialRead n q.2 i)) =∑ b,K i b := by
    simp [K,Fintype.sum_bool,Matrix.smul_apply,smul_eq_mul,add_comm]
  simp_rw [a,Fintype.prod_sum K]
  apply Finset.sum_congr rfl
  intro bits _
  simp only [K,Finset.prod_mul_distrib,Matrix.smul_apply,smul_eq_mul,retainProb,trialChosenMatrix,
    Complex.ofReal_prod]

#print axioms trialPower_independent_mixture
end
end LeanSuite.PPTSlot
