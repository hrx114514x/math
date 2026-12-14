import Suite.FranklV22ShiftMeshTransition
import Suite.FranklV22ShiftRounding
namespace FranklV22ShiftMeshTransport
open Real Finset Set FranklV22ShiftRounding
variable {I A : Type*} [Fintype I] [Fintype A]

def mix (p : I→ℝ) (w : I→A→ℝ) (a : A) : ℝ := ∑ i,p i*w i a

theorem linear_transport (p : I→ℝ) (w : I→A→ℝ) (f : A→ℝ) :
    (∑ a,mix p w a*f a)=∑ i,p i*(∑ a,w i a*f a) := by
  simp only [mix,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun a _ => by ring))

theorem quad_transport (p : I→ℝ) (w : I→A→ℝ) (f : A→A→ℝ) :
    (∑ a,∑ b,mix p w a*mix p w b*f a b)=
    ∑ i,∑ j,p i*p j*(∑ a,∑ b,w i a*w j b*f a b) := by
  calc
    _ = ∑ i,∑ a,∑ b,p i*w i a*mix p w b*f a b := by
      simp only [mix,sum_mul]
      simp_rw [sum_comm (s:=(univ : Finset A)) (t:=(univ : Finset I))]
    _ = ∑ i,∑ a,∑ j,∑ b,p i*w i a*(p j*w j b)*f a b := by
      simp only [mix,mul_sum,sum_mul]
      simp_rw [sum_comm (s:=(univ : Finset A)) (t:=(univ : Finset I))]
    _ = _ := by
      simp_rw [sum_comm (s:=(univ : Finset A)) (t:=(univ : Finset I))]
      simp only [mul_sum]
      exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => sum_congr rfl
        (fun a _ => sum_congr rfl (fun b _ => by ring))))

theorem averaged_rounding (x p : I→ℝ) (z : A→ℝ) (w : I→A→ℝ)
    (L : ℝ→ℝ) (hL : ConcaveOn ℝ (Set.Icc 0 1) L)
    (hx : ∀ i,x i∈Set.Icc 0 1) (hz : ∀ a,z a∈Set.Icc 0 1)
    (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (hw : ∀ i,RoundsTo (x i) z (w i))
    (hε : ∀ i,binEntropy (x i)≤(∑ a,w i a*binEntropy (z a))+0.00045) :
    (∑ a,mix p w a*L (z a))≤(∑ i,p i*L (x i)) ∧
    (∑ a,∑ b,mix p w a*mix p w b*binEntropy (z a*z b))≤
      (∑ i,∑ j,p i*p j*binEntropy (x i*x j)) ∧
    (∑ i,p i*binEntropy (x i))≤(∑ a,mix p w a*binEntropy (z a))+0.00045 := by
  constructor
  · rw [linear_transport]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (rounded_jensen _ _ hL hz (hw i)) (hp i))
  constructor
  · rw [quad_transport]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp i) (hp j))
    have hh (t : ℝ) (ht : t∈Set.Icc 0 1) : ConcaveOn ℝ (Set.Icc 0 1) (fun s => binEntropy (s*t)) := by
      refine ⟨convex_Icc _ _,?_⟩
      intro a ha b hb r s hr hs hrs
      have hm' (q : ℝ) (hq : q∈Set.Icc 0 1) : q*t∈Set.Icc (0:ℝ) 1 :=
        ⟨mul_nonneg hq.1 ht.1,(mul_le_mul_of_nonneg_left ht.2 hq.1).trans (by simpa using hq.2)⟩
      have h := strictConcave_binEntropy.concaveOn.2 (hm' a ha) (hm' b hb) hr hs hrs
      simpa only [smul_eq_mul,add_mul,mul_assoc] using h
    exact rounded_pair (fun a b => binEntropy (a*b)) (Set.Icc 0 1) (Set.Icc 0 1) (hx i) hz hz
      (hw i) (hw j) hh (by simpa only [mul_comm (x i)] using hh (x i) (hx i))
  · rw [linear_transport,←one_mul (0.00045:ℝ),←hm,sum_mul,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by simpa only [mul_add] using mul_le_mul_of_nonneg_left (hε i) (hp i))

end FranklV22ShiftMeshTransport
#print axioms FranklV22ShiftMeshTransport.averaged_rounding
