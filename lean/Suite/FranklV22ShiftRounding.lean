import Suite.FranklV22ShiftActualMinorant
import Mathlib.Analysis.Convex.Jensen

namespace FranklV22ShiftRounding
open Set Finset FranklV22ShiftActualMinorant FranklV22ShiftKernelJensen
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]

/-- Exactly preserves the original conditional mean on any finite mesh. -/
def RoundsTo (x : ℝ) (z : A→ℝ) (w : A→ℝ) : Prop :=
  (∀ a,0≤w a) ∧ (∑ a,w a)=1 ∧ (∑ a,w a*z a)=x

theorem rounded_jensen {x : ℝ} {z w : A→ℝ} (S : Set ℝ) (f : ℝ→ℝ)
    (hf : ConcaveOn ℝ S f) (hz : ∀ a,z a∈S) (hw : RoundsTo x z w) :
    (∑ a,w a*f (z a))≤f x := by
  have hh := hf.le_map_sum (t:=univ) (w:=w) (p:=z) (fun a _ => hw.1 a) hw.2.1 (fun a _ => hz a)
  change (∑ a,w a*f (z a))≤f (∑ a,w a*z a) at hh
  rwa [hw.2.2] at hh

/-- Independent mean-preserving rounding of both inputs cannot raise the
separately concave product kernel. -/
theorem rounded_pair {x y : ℝ} {z w : A→ℝ} {u v : B→ℝ} (f : ℝ→ℝ→ℝ)
    (S T : Set ℝ) (hx : x∈S) (hz : ∀ a,z a∈S) (hu : ∀ b,u b∈T)
    (hw : RoundsTo x z w) (hv : RoundsTo y u v)
    (hleft : ∀ t∈T, ConcaveOn ℝ S (fun s => f s t))
    (hright : ConcaveOn ℝ T (f x)) :
    (∑ a,∑ b,w a*v b*f (z a) (u b))≤f x y := by
  have h₁ (b : B) : (∑ a,w a*f (z a) (u b))≤f x (u b) :=
    rounded_jensen S _ (hleft _ (hu b)) hz hw
  have h₂ : (∑ b,v b*f x (u b))≤f x y := rounded_jensen T _ hright hu hv
  apply le_trans _ h₂
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  calc
    _ = v b*(∑ a,w a*f (z a) (u b)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h₁ b) (hv.1 b)

/-- Affine mass and mean identities for the averaged rounded law. -/
theorem rounded_mass_mean (p x : I→ℝ) (z : A→ℝ) (w : I→A→ℝ)
    (hw : ∀ i,RoundsTo (x i) z (w i)) :
    (∑ a,∑ i,p i*w i a) = (∑ i,p i) ∧
    (∑ a,(∑ i,p i*w i a)*z a) = (∑ i,p i*x i) := by
  constructor
  · rw [sum_comm]; simp only [←mul_sum,fun i => (hw i).2.1,mul_one]
  · simp only [sum_mul]
    rw [sum_comm]
    simp only [mul_assoc,←mul_sum,fun i => (hw i).2.2]

end FranklV22ShiftRounding
#print axioms FranklV22ShiftRounding.rounded_pair
#print axioms FranklV22ShiftRounding.rounded_mass_mean
