import Suite.PrattResumePlaneCompress
import Suite.PrattResumeRunForestWeight

namespace Pratt
open scoped BigOperators
noncomputable section

variable {α : Type*} [DecidableEq α]

def prattSingleEdgePath (S : Finset α) (W : α → α → ℝ) : ℕ → α → α → ℝ
  | 0,q,p => if q=p then 1 else 0
  | n+1,q,p => ∑ r∈S,W q r * prattSingleEdgePath S W n r p

def prattUncompressedMass (S : Finset α) (W : α → α → ℝ) :
    PlaneForest → α → ℝ
  | .empty,_ => 1
  | .branch a b,q =>
    (∑ r∈S,W q r * prattUncompressedMass S W a r)*prattUncompressedMass S W b q

def prattCompressedMass (S : Finset α) (K : ℕ → α → α → ℝ) :
    RunForest → α → ℝ
  | .empty,_ => 1
  | .branch d a b,q =>
    (∑ r∈S,K d q r * prattCompressedMass S K a r)*prattCompressedMass S K b q

private theorem one_edge_label (S : Finset α) (W : α → α → ℝ) (q p : α)
    (hp : p∈S) : prattSingleEdgePath S W 1 q p=W q p := by
  simp only [prattSingleEdgePath,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq' S p (fun r=> W q r)]
  simp [hp]

private theorem compress_join (S : Finset α) (W : α → α → ℝ) (A B : RunForest) (q : α) :
    prattCompressedMass S (prattSingleEdgePath S W) (growRun A B) q =
      (∑ r∈S,W q r*prattCompressedMass S (prattSingleEdgePath S W) A r) *
      prattCompressedMass S (prattSingleEdgePath S W) B q := by
  classical
  let K := prattSingleEdgePath S W
  change prattCompressedMass S K (growRun A B) q = _
  have ordinary (A : RunForest) :
      prattCompressedMass S K (.branch 1 A B) q =
      (∑ r∈S,W q r*prattCompressedMass S K A r)*prattCompressedMass S K B q := by
    simp only [prattCompressedMass]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    rw [show K 1 q r=W q r from one_edge_label S W q r hr]
  cases A with
  | empty => exact ordinary _
  | branch d c e =>
    cases e with
    | branch j f g => exact ordinary _
    | empty =>
      simp only [growRun,prattCompressedMass,mul_one]
      congr 1
      have h (r : α) : K (1+d) q r=∑ p∈S,W q p*K d p r := by
        rw [Nat.add_comm]
        rfl
      simp only [h,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]

/-- Compression preserves the exact dependent local multiplier mass:
    a run of d edges uses the genuine d-step convolution, not a product
    of marginal endpoint probabilities. -/
theorem pratt_plane_compression_preserves_weights (S : Finset α) (W : α → α → ℝ)
    (f : PlaneForest) (q : α) :
    prattCompressedMass S (prattSingleEdgePath S W) f.compress q =
      prattUncompressedMass S W f q := by
  classical
  induction f generalizing q with
  | empty => rfl
  | branch a b ha hb =>
    rw [PlaneForest.compress,compress_join,hb]
    simp only [prattUncompressedMass,ha]

#print axioms pratt_plane_compression_preserves_weights
end
end Pratt
