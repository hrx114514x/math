import Suite.FranklV22ThreeCopyRepairKernel

namespace FranklV22ThreeCopyIidRepair
open Finset FranklV22ThreeCopyRepairKernel FranklV22ThreeCopyMaxRepair
noncomputable section
variable {A T : Type*} [Fintype A] [Fintype T] [DecidableEq A]

def transported (K : A→A→ℝ) (p : A→ℝ) (y : A) := ∑ x,p x*K x y

theorem transported_distributes (w : T→ℝ) (r : T→A→ℝ) (K : A→A→ℝ) (y : A) :
    (∑ t,w t*transported K (r t) y) =
      transported K (fun x => ∑ t,w t*r t x) y := by
  unfold transported
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro t _
  ring

/-- Reuse the same kernel at every latent value: the repaired arms
remain iid conditional on that latent value, and the unconditional
barycenter is the exact requested law q. -/
theorem repaired_latent_barycenter (p q : A→ℝ) (r : T→A→ℝ) (w : T→ℝ)
    (hp : ∀ x,0≤p x) (hq : ∀ x,0≤q x) (hpT : ∑ x,p x=1) (hqT : ∑ x,q x=1)
    (hm : ∀ x,∑ t,w t*r t x=p x) (y : A) :
    ∑ t,w t*transported (kernel p q) (r t) y=q y := by
  rw [transported_distributes]
  unfold transported
  simp_rw [hm]
  exact transported_repair p q hp hq hpT hqT y

/-- In the same lifted experiment, the unconditional single-arm
disagreement is exactly the overlap loss. -/
theorem repaired_latent_error (p q : A→ℝ) (r : T→A→ℝ) (w : T→ℝ)
    (hp : ∀ x,0≤p x) (hq : ∀ x,0≤q x) (hpT : ∑ x,p x=1) (hqT : ∑ x,q x=1)
    (hm : ∀ x,∑ t,w t*r t x=p x) :
    (∑ t,w t*(∑ x,∑ y,if x≠y then r t x*kernel p q x y else 0))=loss p q := by
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s:=(univ:Finset T)) (t:=(univ:Finset A))]
  have h (x y : A) : (∑ t,w t*(if x≠y then r t x*kernel p q x y else 0)) =
      if x≠y then maximal p q x y else 0 := by
    by_cases hne : x≠y
    · rw [if_pos hne]
      simp_rw [if_pos hne,←mul_assoc]
      rw [←sum_mul,hm]
      exact weighted_kernel p q hp hq hpT hqT x y
    · simp [hne]
  simp_rw [h]
  exact disagreement_exact p q hpT hqT

end
end FranklV22ThreeCopyIidRepair
#print axioms FranklV22ThreeCopyIidRepair.repaired_latent_barycenter
#print axioms FranklV22ThreeCopyIidRepair.repaired_latent_error
