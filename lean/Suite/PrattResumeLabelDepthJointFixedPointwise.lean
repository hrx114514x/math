import Suite.PrattResumeLabelDepthLocalSource
import Suite.PrattResumeLabelDepthJointFiber
import Suite.PrattResumeLabelDepthJointTailInequality
import Suite.PrattResumeLabelDepthPoissonWindow
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 2200000

def prattLabelProbe (q p : ℕ) : ℝ := if p=q then 1 else 0

theorem pratt_label_probe_le (q p : ℕ) : |prattLabelProbe q p|≤1 := by
  unfold prattLabelProbe
  split <;> norm_num

theorem pratt_label_probe_tsum (q : ℕ) (c : ℕ→ℝ) : (∑' p,prattLabelProbe q p*c p)=c q := by
  rw [tsum_eq_single q]
  · simp [prattLabelProbe]
  · intro p hp
    simp [prattLabelProbe,hp]

theorem pratt_label_probe_marginal (p q : ℕ) :
    labelCost (prattLabelProbe q) p/Real.log (p:ℝ)=prattLabelRelativeOccurrence p q := by
  rw [←pratt_down_words_label_sum]
  unfold prattLabelProbe
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem pratt_label_depth_joint_fixed_pointwise (p q : ℕ) (T R c : ℝ)
    (hT : 1≤T) (hR : 0<R) (hc : 0≤c) :
    (∑' j,|prattLabelDepthRelativeOccurrence p q j-c*prattLabelPoisson T j|)≤
      (2*(2*R+1))*(Real.sqrt T*prattLabelDepthLocalError (prattLabelProbe q) c T p)+
      |prattLabelRelativeOccurrence p q-c|+2*c/R^2 := by
  let a := prattLabelDepthRelativeOccurrence p q
  let b (j : ℕ) := c*prattLabelPoisson T j
  let J := prattLabelDepthWindow T R
  let G := prattLabelProbe q
  let E := prattLabelDepthLocalError G c T p
  have hT₀ : 0<T := by linarith
  have hb (j : ℕ) : 0≤b j :=
    mul_nonneg hc ((pratt_label_depth_poisson_mass T hT₀.le).1 j)
  have ha (j : ℕ) : 0≤a j := by
    unfold a prattLabelDepthRelativeOccurrence
    exact div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨hA,hA'⟩:=pratt_label_depth_joint_fiber p q
  have hB : Summable b := (pratt_label_depth_poisson_hasSum T).summable.mul_left c
  have hB' : (∑' j,b j)=c := by
    unfold b
    rw [tsum_mul_left,(pratt_label_depth_poisson_hasSum T).tsum_eq,mul_one]
  have hPt (j : ℕ) : |a j-b j|≤E := by
    let f (j : ℕ) := |(∑ w∈(prattDownWords p).filter (fun w=>w.length=j),G (w.getLastD p))/
      Real.log (p:ℝ)-c*prattLabelPoisson T j|
    have hBdd : BddAbove (Set.range f) := by
      refine ⟨(∫ t in -Real.pi..Real.pi,‖prattLabelDepthFourierError T c G p t‖)/(2*Real.pi),?_⟩
      rintro _ ⟨j,rfl⟩
      exact pratt_label_depth_fourier_error_bound T c hT₀.le G p j
    have h : f j≤E := le_ciSup hBdd j
    unfold f at h
    have hId := pratt_label_depth_joint_fiber_indicator p q j
    change (∑ w∈(prattDownWords p).filter (fun w=>w.length=j),G (w.getLastD p))/
      Real.log (p:ℝ)=a j at hId
    rw [hId] at h
    exact h
  have hE : 0≤E := (abs_nonneg _).trans (hPt 0)
  have h := pratt_label_joint_tail_inequality a b ha hb hA hB J E (fun j _=>hPt j)
  rw [hA',hB'] at h
  have hC : (J.card:ℝ)≤(2*R+1)*Real.sqrt T := by
    refine (pratt_label_depth_window_card T R hT₀.le hR.le).trans ?_
    have hS : 1≤Real.sqrt T := by simpa using Real.sqrt_le_sqrt hT
    linarith
  have hWin : 2*(J.card:ℝ)*E≤(2*(2*R+1))*(Real.sqrt T*E) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by norm_num)) hE).trans_eq ?_
    ring
  have hTail : 2*(c-∑ j∈J,b j)≤2*c/R^2 := by
    unfold b
    rw [←Finset.mul_sum]
    rw [show c-c*(∑ j∈J,prattLabelPoisson T j)=c*(1-(∑ j∈J,prattLabelPoisson T j)) by ring]
    have hPr := pratt_label_depth_window_poisson_tail T R hT₀ hR
    change 1-(∑ j∈J,prattLabelPoisson T j)≤_ at hPr
    have H := mul_le_mul_of_nonneg_left hPr (show 0≤2*c by positivity)
    simpa only [mul_assoc] using H.trans_eq (show 2*c*(1/R^2)=2*c/R^2 by ring)
  exact h.trans (add_le_add (add_le_add_right hWin _) hTail)

#print axioms pratt_label_probe_tsum
#print axioms pratt_label_probe_marginal
#print axioms pratt_label_depth_joint_fixed_pointwise
end
end Pratt
