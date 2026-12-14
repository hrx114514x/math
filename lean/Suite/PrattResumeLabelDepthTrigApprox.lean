import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

def prattTrigTest (R : ℝ) (a : ℤ→₀ℂ) (x : ℝ) : ℂ :=
  a.sum (fun n c=>c*Complex.exp (((((n:ℝ)/(2*R/Real.pi))*x:ℝ):ℂ)*Complex.I))

theorem pratt_label_depth_bounded_trig_approx (R N ε : ℝ) (hR : 0<R)
    (hε : 0<ε) (f : ℝ→ℂ) (hf : Continuous f) (hN : ∀ x,‖f x‖≤N) :
    ∃ a : ℤ→₀ℂ,(∀ x,|x|≤R→‖f x-prattTrigTest R a x‖≤ε) ∧
       ∀ x,‖prattTrigTest R a x‖≤N+ε := by
  let T := 2*Real.pi
  have hT : 0<T := by unfold T; positivity
  letI : Fact (0<T) := ⟨hT⟩
  let W (n : ℤ) := fourier (T:=T) n
  let Q : C(AddCircle T,ℂ) :=
    ⟨fun v=>f ((2*R/Real.pi)*Real.arcsin ((W 1 v).im)),hf.comp (continuous_const.mul
      (Real.continuous_arcsin.comp (Complex.continuous_im.comp (W 1).continuous)))⟩
  have H : Q∈closure (↑(Submodule.span ℂ (Set.range W)):Set C(AddCircle T,ℂ)) := by
    change Q∈(Submodule.span ℂ (Set.range W)).topologicalClosure
    rw [span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨A,hA,hNear⟩:=Metric.mem_closure_iff.mp H ε hε
  obtain ⟨a,ha⟩:=Finsupp.mem_span_range_iff_exists_finsupp.mp hA
  have hClose (x : AddCircle T) : ‖Q x-A x‖≤ε := by
    have HH := ContinuousMap.norm_coe_le_norm (Q-A) x
    rw [dist_eq_norm] at hNear
    exact HH.trans hNear.le
  have hW (n : ℤ) (x : ℝ) : W n ((x/(2*R/Real.pi):ℝ):AddCircle T)=
      Complex.exp (((((n:ℝ)/(2*R/Real.pi))*x:ℝ):ℂ)*Complex.I) := by
    unfold W
    rw [fourier_coe_apply]
    congr 1
    unfold T
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne',Complex.ofReal_ne_zero.mpr hR.ne']
    ring
  have hId (x : ℝ) : A ((x/(2*R/Real.pi):ℝ):AddCircle T)=prattTrigTest R a x := by
    rw [←ha]
    unfold Finsupp.sum prattTrigTest
    simp only [Finsupp.sum,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,hW]
  refine ⟨a,?_ ,?_⟩
  · intro x hx
    have hQ : Q ((x/(2*R/Real.pi):ℝ):AddCircle T)=f x := by
      change f ((2*R/Real.pi)*Real.arcsin ((W 1 ((x/(2*R/Real.pi):ℝ):AddCircle T)).im))=f x
      rw [hW]
      have hExp : (Complex.exp ((((((1:ℤ):ℝ)/(2*R/Real.pi))*x:ℝ):ℂ)*Complex.I)).im=
          Real.sin (x/(2*R/Real.pi)) := by
        rw [show ((((1:ℤ):ℝ)/(2*R/Real.pi))*x:ℝ)=x/(2*R/Real.pi) by push_cast; ring]
        simp only [Complex.exp_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
          Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,zero_add,add_zero,Real.exp_zero,one_mul,mul_one]
      rw [hExp]
      have hScale : 0<2*R/Real.pi := by positivity
      have hLoc : |x/(2*R/Real.pi)|≤Real.pi/2 := by
        rw [abs_div,abs_of_pos hScale]
        exact (div_le_div_of_nonneg_right hx hScale.le).trans_eq (by
          field_simp [hR.ne',Real.pi_pos.ne']
          <;> ring)
      rw [Real.arcsin_sin (abs_le.mp hLoc).1 (abs_le.mp hLoc).2,
        show (2*R/Real.pi)*(x/(2*R/Real.pi))=x by field_simp [hScale.ne'] <;> ring
      ]
    rw [←hId,←hQ]
    exact hClose _
  · intro x
    let v := ((x/(2*R/Real.pi):ℝ):AddCircle T)
    rw [←hId]
    have he : A v=Q v-(Q v-A v) := by ring
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (hN _) (hClose _))

#print axioms pratt_label_depth_bounded_trig_approx
end
end Pratt
