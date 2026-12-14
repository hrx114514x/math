import Suite.PrattResumeLabelDepthActualGaussian
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1900000

def prattLabelDepthLocalError (g : ℕ→ℝ) (c T : ℝ) (p : ℕ) : ℝ :=
    ⨆ j : ℕ, |(∑ w∈(prattDownWords p).filter (fun w=>w.length=j),g (w.getLastD p))/
      Real.log (p:ℝ)-c*prattLabelPoisson T j|

theorem pratt_labels_depth_local_source (H : PrattLabelsExternalH) (c : ℕ→ℝ)
    (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)))
    (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1) :
    Tendsto (fun x : ℝ=>let T := Real.log (Real.log x)
      Real.sqrt T*((∑ p∈((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime),
        prattLabelDepthLocalError g (∑' q,g q*c q) T p)/
        (((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card:ℝ))) atTop (𝓝 0) := by
  let C := ∑' q,g q*c q
  let E (T : ℝ) := prattLabelExpPrimeCut (Real.exp T)
  let Y (T : ℝ) := Real.sqrt T*((∑ p∈E T,prattLabelDepthLocalError g C T p)/((E T).card:ℝ))
  have hZ := pratt_labels_depth_actual_gaussian H c hTc g hg
  have ht : Tendsto Y atTop (𝓝 0) := by
    have HT := hZ.mul_const (1/(2*Real.pi))
    simp only [zero_mul] at HT
    apply squeeze_zero' ?_ ?_ HT
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
      have hh (p : ℕ) : 0≤prattLabelDepthLocalError g C T p := by
        unfold prattLabelDepthLocalError
        have h := pratt_label_depth_fourier_error_bound T C hT g p
        have HB : BddAbove (range (fun j : ℕ=>|(∑ w∈(prattDownWords p).filter (fun w=>w.length=j),
          g (w.getLastD p))/Real.log (p:ℝ)-C*prattLabelPoisson T j|)) :=
          ⟨_,by rintro _ ⟨j,rfl⟩; exact h j⟩
        exact (abs_nonneg _).trans (le_ciSup HB 0)
      exact mul_nonneg (Real.sqrt_nonneg _)
        (div_nonneg (Finset.sum_nonneg (fun p _=>hh p)) (Nat.cast_nonneg _))
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
      let f (p : ℕ) (t : ℝ) := ‖prattLabelDepthFourierError T C g p t‖
      have hh (p : ℕ) : prattLabelDepthLocalError g C T p≤(∫ t in -Real.pi..Real.pi,f p t)/(2*Real.pi) := by
        unfold prattLabelDepthLocalError
        exact ciSup_le (pratt_label_depth_fourier_error_bound T C hT g p)
      have hI (p : ℕ) : IntervalIntegrable (f p) volume (-Real.pi) Real.pi := by
        have hC : Continuous prattLabelDepthCircle := by
          unfold prattLabelDepthCircle
          exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
        unfold f prattLabelDepthFourierError
        exact ((((pratt_label_depth_poly_continuous g p).comp hC).div_const _).sub
          (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (hC.sub continuous_const))))).norm.intervalIntegrable _ _
      have hSum := Finset.sum_le_sum (fun p (_:p∈E T)=>hh p)
      rw [←Finset.sum_div,←intervalIntegral.integral_finset_sum (fun p _=>hI p)] at hSum
      have he : (∫ t in -Real.pi..Real.pi,prattLabelDepthMeanFourierError g C T t)=
        (∫ t in -Real.pi..Real.pi,∑ p∈E T,f p t)/((E T).card:ℝ) := by
        unfold prattLabelDepthMeanFourierError E f
        rw [intervalIntegral.integral_div]
      rw [he]
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hSum (Nat.cast_nonneg _))
        (Real.sqrt_nonneg T)).trans_eq ?_
      ring
  have hTime : Tendsto (fun x : ℝ=>Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  refine (ht.comp hTime).congr' ?_
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (1:ℝ)] with x hx hX
  have hx₀ : 0<Real.log x := by linarith
  have hX₀ : 0<x := by linarith
  simp only [Function.comp_def,Y,E,prattLabelExpPrimeCut,Real.exp_log hx₀,Real.exp_log hX₀,C]

#print axioms pratt_labels_depth_local_source
end
end Pratt
