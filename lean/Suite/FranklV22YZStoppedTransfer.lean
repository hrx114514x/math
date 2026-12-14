import Suite.FranklV10MaskedKLSum
import Suite.FranklV22ThreeCopyKLGroup

namespace FranklV22YZStoppedTransfer
open Finset Real FranklV10MaskedKLSum FranklV10MaskedKLDefect FranklV10MaskedConstants
open FranklV22ThreeCopyKLGroup
noncomputable section

def stoppedActual (θ p : ℝ) : Fin 3→ℝ :=
  ![1-θ,θ*p,θ*(1-p)]
def stoppedRef (θ m d ξ : ℝ) : Fin 3→ℝ :=
  let t := (1-θ)*d
  let a := θ*m/(m-t)
  let b := θ*(1-m)/(1-m+t)
  ![1-a*ξ-b*(1-ξ),a*ξ,b*(1-ξ)]
def stoppedKL (θ m d p ξ : ℝ) :=
  ∑ i : Fin 3,term (stoppedActual θ p i) (stoppedRef θ m d ξ i)

/-- Explicit source interface: the source stopped comparison is
uniform in the reference omission parameter ξ. Given that inequality,
its averaged form therefore works for each finite record with its own
reference law, and the right side is the actual forecast entropy gap. -/
theorem arbitrary_reference_stopped_average
    {J : Type*} [Fintype J] (w p ξ : J→ℝ) (θ L m d : ℝ)
    (hL : 0<L) (hw : ∀ i,0≤w i) (hm : ∑ i,w i=1)
    (hmean : ∑ i,w i*p i=m) (hp : ∀ i,p i∈Set.Icc 0 1)
    (hξ : ∀ i,ξ i∈Set.Icc 0 1)
    (hSupport : ∀ i j,0<stoppedActual θ (p i) j → 0<stoppedRef θ m d (ξ i) j)
    (h813 : ∀ x∈Set.Icc (0:ℝ) 1,∀ y∈Set.Icc (0:ℝ) 1,
      (∀ j,0<stoppedActual θ x j → 0<stoppedRef θ m d y j) →
      (0.018*θ/L)*bernKL m x≤stoppedKL θ m d x y) :
    0.018*θ*(bitEntropy m-∑ i,w i*bitEntropy (p i))≤
      L*(∑ i,w i*stoppedKL θ m d (p i) (ξ i)) := by
  have h := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (h813 (p i) (hp i) (ξ i) (hξ i) (hSupport i)) (hw i))
  have he (i) : w i*((0.018*θ/L)*bernKL m (p i)) =
      (0.018*θ/L)*(w i*bernKL m (p i)) := by ring
  simp_rw [he,←mul_sum,mean_kl_entropy_gap _ _ _ hm hmean] at h
  convert mul_le_mul_of_nonneg_left h hL.le using 1
  field_simp [hL.ne']

end
end FranklV22YZStoppedTransfer
#print axioms FranklV22YZStoppedTransfer.arbitrary_reference_stopped_average
