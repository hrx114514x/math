import Suite.FranklV22YZExteriorHistoricalEntropyChain

namespace FranklV22YZExteriorHistoricalSeed
open Finset Real FranklV22YZEndpointGibbs
open scoped BigOperators
open Classical
variable {A : Type*} [Fintype A]

noncomputable def heldOrientationExponent (k : ℕ) : ℝ := k*binEntropy (1/(k:ℝ))/log k

noncomputable def heldOrientationPhi (q t : ℝ) :=
  (q-1)*t*log t-(1-t)*log (1-t)

/-- Exact one-site deficit from 87d9: the sharp held orientation contraction
is equivalent to a single simplex inequality, not individual KL contraction
of a deterministic binary projection. The identity includes boundary zeros. -/
theorem held_orientation_simplex_deficit (hk : 1<Fintype.card A)
    (x : A→ℝ) (x1 : ∑ i,x i=1) :
    let k := Fintype.card A
    let u := fun _ : A=>1/(k:ℝ)
    let q := heldOrientationExponent k
    q*KL x u-(∑ i,FranklV22YZEarlyCountCurvature.KL (x i) (1/(k:ℝ)))=
      ∑ i,heldOrientationPhi q (x i) := by
  dsimp only
  let k : ℝ := Fintype.card A
  let t := 1/k
  let q := heldOrientationExponent (Fintype.card A)
  have K : 1<k := by dsimp [k]; exact_mod_cast hk
  have K0 : k≠0 := by linarith
  have L0 : log k≠0 := (log_pos K).ne'
  have Mul : k*t=1 := by dsimp [t]; field_simp
  have Q : q*log k=k*binEntropy t := by
    unfold q heldOrientationExponent
    change k*binEntropy t/log k*log k=_
    rw [div_mul_cancel₀ _ L0]
  have CF : (∑ i : A,(1-x i))=k-1 := by rw [sum_sub_distrib,x1]; simp [k]
  have C : log t = -log k := by unfold t; rw [one_div,log_inv]
  have B : k*binEntropy t=log k-(k-1)*log (1-t) := by
    unfold binEntropy
    simp only [log_inv,C,neg_neg]
    calc
      _ = k*t*log k-(k-k*t)*log (1-t) := by ring
      _ = _ := by simp [Mul]
  change q*KL x (fun _=>t)-(∑ i,FranklV22YZEarlyCountCurvature.KL (x i) t)=(∑ i,heldOrientationPhi q (x i))
  unfold KL FranklV22YZEarlyCountCurvature.KL heldOrientationPhi
  have M (i : A) : (q-1)*x i*log (x i)=(q-1)*(x i*log (x i)) := by ring
  simp only [M,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum]
  rw [x1,C]
  have C' : (∑ _ : A,(1:ℝ))=k := by simp [k]
  rw [C']
  linarith only [Q,B]

end FranklV22YZExteriorHistoricalSeed
#print axioms FranklV22YZExteriorHistoricalSeed.held_orientation_simplex_deficit
