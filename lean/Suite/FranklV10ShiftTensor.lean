import Suite.FranklV10ShiftMarkerEntropy
import Suite.FranklV10MaskedInfoMixture

namespace FranklV10ShiftTensor
open Finset FranklV10Coupling FranklV10MaskedInfoMixture
noncomputable section
variable {A : Type*} [Fintype A]

def tensorMass (p : A→ℝ) (k : ℕ) (x : Fin k→A) := ∏ i,p (x i)
def categoricalEntropy (p : A→ℝ) := ∑ a,entropyTerm (p a)

theorem tensor_normalized (p : A→ℝ) (hp : ∑ a,p a=1) (k : ℕ) :
    ∑ x : Fin k→A,tensorMass p k x=1 := by
  unfold tensorMass
  rw [← Fintype.prod_sum (fun (_ : Fin k) a => p a)]
  simp [hp]

def splitFinWord (A : Type*) (k : ℕ) : (Fin (k+1)→A)≃A×(Fin k→A) :=
  ⟨fun x => (x 0,fun i => x i.succ),fun q => Fin.cons q.1 q.2,
    fun x => by funext i; exact Fin.cases (by simp) (fun j => by simp) i,
    fun q => by rcases q with ⟨a,x⟩; simp⟩

/-- Exact entropy of k independent rows, with zero atoms allowed. -/
theorem tensor_entropy_additive (p : A→ℝ) (hp : ∑ a,p a=1) (k : ℕ) :
    categoricalEntropy (tensorMass p k)=(k:ℝ)*categoricalEntropy p := by
  induction k with
  | zero => simp [categoricalEntropy,tensorMass,entropyTerm,Real.log_one]
  | succ k ih =>
    have he : categoricalEntropy (tensorMass p (k+1))=
        ∑ q : A×(Fin k→A),entropyTerm (p q.1*tensorMass p k q.2) := by
      unfold categoricalEntropy
      apply Fintype.sum_equiv (splitFinWord A k)
      intro x
      unfold tensorMass splitFinWord
      congr 1
      exact Fin.prod_univ_succ (fun i => p (x i))
    rw [he,Fintype.sum_prod_type]
    simp_rw [entropy_mass_mul,sum_add_distrib,← mul_sum,tensor_normalized p hp,mul_one]
    rw [← sum_mul,hp,one_mul]
    change categoricalEntropy p+categoricalEntropy (tensorMass p k)=_
    rw [ih]
    push_cast
    ring

end
end FranklV10ShiftTensor
#print axioms FranklV10ShiftTensor.tensor_entropy_additive
