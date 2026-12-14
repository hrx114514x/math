import Suite.FranklV10MaskedInfoLocal
import Suite.FranklV10MaskedInfoDigit
import Suite.FranklV10MaskedWorldMaskEntropy

namespace FranklV10MaskedInfoCost
open Finset Real FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedCoarsen
open FranklV10MaskedInfoLocal FranklV10MaskedInfoDigit FranklV10MaskedWorld FranklV10MaskedWorldMaskEntropy
noncomputable section
variable {U V : Type*}
local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

def bitCost (X : Words U) (Y : Words V) (n : ℕ) (u : U) :=
  ∑ i : Fin n,if X.bit u i=true then bitEntropy (siteRate Y.support Y.mass Y.bit i) else 0

def localReadCost (X : Words U) (Y : Words V) {n : ℕ} (R : Reading X.bit n) (k : ℕ) :=
  ∑ a : History k, fiberMass (X.support.filter (fun u => R.answer u k=true)) X.mass (trace R.answer k) a*
    bitEntropy (siteRate Y.support Y.mass Y.bit (R.chooseSite k a))

/-- Summing the exact local conditional-information costs queries each
real coordinate once, even when the order depends on the answers. -/
theorem read_cost_permutation (X : Words U) (Y : Words V) {n : ℕ} (R : Reading X.bit n) :
    (∑ k∈range n,localReadCost X Y R k)=∑ u∈X.support,X.mass u*bitCost X Y n u := by
  rw [← Fin.sum_univ_eq_sum_range]
  unfold bitCost
  have he (k : Fin n) :
      localReadCost X Y R k=∑ u∈X.support,X.mass u*
        (if X.bit u (R.order u k)=true then bitEntropy (siteRate Y.support Y.mass Y.bit (R.order u k)) else 0) := by
    let A := X.support.filter (fun u => R.answer u k=true)
    let f := trace R.answer k
    let h := fun a => bitEntropy (siteRate Y.support Y.mass Y.bit (R.chooseSite k a))
    have hloc : localReadCost X Y R k=∑ u∈A,X.mass u*h (f u) := by
      unfold localReadCost fiberMass
      rw [← sum_fiberwise_of_maps_to
        (show A.toSet.MapsTo f (univ : Finset (History k)) by intro _ _; simp)
        (fun u => X.mass u*h (f u))]
      apply sum_congr rfl
      intro a _
      change (∑ u∈A.filter (fun u => f u=a),X.mass u)*h a=_
      rw [sum_mul]
      apply sum_congr rfl
      intro u hu
      rw [(mem_filter.mp hu).2]
    rw [hloc]
    unfold A
    rw [sum_filter]
    apply sum_congr rfl
    intro u _
    unfold h f
    rw [R.choose_eq u k, R.answer_eq u k]
    split <;> simp
  simp_rw [he,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← mul_sum,← mul_sum]
  congr 1
  exact Fintype.sum_equiv (R.order u)
    (fun k : Fin n => if X.bit u (R.order u k)=true then bitEntropy (siteRate Y.support Y.mass Y.bit (R.order u k)) else 0)
    (fun i : Fin n => if X.bit u i=true then bitEntropy (siteRate Y.support Y.mass Y.bit i) else 0)
    (fun _ => rfl)

end
end FranklV10MaskedInfoCost
#print axioms FranklV10MaskedInfoCost.read_cost_permutation
