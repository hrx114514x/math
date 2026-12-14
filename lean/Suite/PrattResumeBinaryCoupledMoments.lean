import Suite.PrattResumeLabelDepthBinaryTollMoments
import Mathlib.MeasureTheory.Integral.Prod
namespace Pratt
open MeasureTheory Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 1100000

/-- Root noise and two children on the genuine independent product law. -/
def prattBinaryStep {Ω : Type*} (b w v : ℝ → ℝ) (z : Ω → ℝ)
    (x : ℝ × (Ω×Ω)) : ℝ :=
  b x.1 + w x.1*z x.2.1 + v x.1*z x.2.2

private theorem three_product_int {Ω : Type*} [MeasurableSpace Ω]
    (κ : Measure ℝ) [SFinite κ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℝ→ℝ) (g h : Ω→ℝ) :
    (∫ x, f x.1*(g x.2.1*h x.2.2) ∂κ.prod (μ.prod μ)) =
       (∫ x,f x ∂κ)*((∫ x,g x ∂μ)*(∫ x,h x ∂μ)) := by
  calc
    _ = (∫ x,f x ∂κ)*(∫ y : Ω×Ω,g y.1*h y.2 ∂μ.prod μ) :=
      integral_prod_mul f (fun y : Ω×Ω => g y.1*h y.2)
    _ = _ := congrArg (fun r => (∫ x,f x ∂κ)*r) (integral_prod_mul g h)

theorem pratt_binary_centered_step_moments {Ω : Type*} [MeasurableSpace Ω]
    (κ : Measure ℝ) [IsProbabilityMeasure κ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b w v : ℝ → ℝ) (z : Ω → ℝ)
    (hb : Integrable b κ) (hw : Integrable w κ) (hv : Integrable v κ)
    (hb2 : Integrable (fun x => b x^2) κ)
    (hw2 : Integrable (fun x => w x^2) κ)
    (hv2 : Integrable (fun x => v x^2) κ)
    (hbw : Integrable (fun x => b x*w x) κ)
    (hbv : Integrable (fun x => b x*v x) κ)
    (hwv : Integrable (fun x => w x*v x) κ)
    (hz : Integrable z μ) (hz2 : Integrable (fun x => z x^2) μ)
    (zc : (∫ x,z x ∂μ)=0) :
    Integrable (prattBinaryStep b w v z) (κ.prod (μ.prod μ)) ∧
    Integrable (fun x => (prattBinaryStep b w v z x)^2) (κ.prod (μ.prod μ)) ∧
    (∫ x,prattBinaryStep b w v z x ∂κ.prod (μ.prod μ))=(∫ x,b x ∂κ) ∧
    (∫ x,(prattBinaryStep b w v z x)^2 ∂κ.prod (μ.prod μ))=
      (∫ x,b x^2 ∂κ)+((∫ x,w x^2 ∂κ)+(∫ x,v x^2 ∂κ))*(∫ x,z x^2 ∂μ) := by
  let F (f : ℝ→ℝ) (g h : Ω→ℝ) :=
    fun x : ℝ×(Ω×Ω) => f x.1*(g x.2.1*h x.2.2)
  let ν := κ.prod (μ.prod μ)
  let c : Ω→ℝ := fun _ => 1
  let z2 : Ω→ℝ := fun x => z x^2
  have ci : Integrable c μ := integrable_const _
  have c1 : (∫ x,c x ∂μ)=1 := by simp [c]
  have fi (f : ℝ→ℝ) (g h : Ω→ℝ) (hf : Integrable f κ) (hg : Integrable g μ)
      (hh : Integrable h μ) : Integrable (F f g h) ν := hf.mul_prod (hg.mul_prod hh)
  have fe (f : ℝ→ℝ) (g h : Ω→ℝ) :
      (∫ x,F f g h x ∂ν) = (∫ x,f x ∂κ)*((∫ x,g x ∂μ)*(∫ x,h x ∂μ)) :=
    three_product_int κ μ f g h
  have e1 : prattBinaryStep b w v z=F b c c+F w z c+F v c z := by
    funext x
    simp [prattBinaryStep,F,c]
  have e2 : (fun x => (prattBinaryStep b w v z x)^2)=
      F (fun x=>b x^2) c c+F (fun x=>w x^2) z2 c+F (fun x=>v x^2) c z2+
      F (fun x=>2*(b x*w x)) z c+F (fun x=>2*(b x*v x)) c z+F (fun x=>2*(w x*v x)) z z := by
    funext x
    simp only [prattBinaryStep,Pi.add_apply,F,c,z2,one_mul,mul_one]
    ring
  have B := fi b c c hb ci ci
  have W := fi w z c hw hz ci
  have V := fi v c z hv ci hz
  have B2 := fi (fun x=>b x^2) c c hb2 ci ci
  have W2 := fi (fun x=>w x^2) z2 c hw2 hz2 ci
  have V2 := fi (fun x=>v x^2) c z2 hv2 ci hz2
  have H1 := fi (fun x=>2*(b x*w x)) z c (hbw.const_mul 2) hz ci
  have H2 := fi (fun x=>2*(b x*v x)) c z (hbv.const_mul 2) ci hz
  have H3 := fi (fun x=>2*(w x*v x)) z z (hwv.const_mul 2) hz hz
  change Integrable _ ν ∧ Integrable _ ν ∧ _ 
  refine ⟨e1.symm ▸ (B.add W).add V,e2.symm ▸ (((((B2.add W2).add V2).add H1).add H2).add H3),?_,?_⟩
  · change (∫ x,prattBinaryStep b w v z x ∂ν)=_
    have a := integral_add (B.add W) V
    have b' := integral_add B W
    rw [e1]
    simp only [Pi.add_apply] at a b' ⊢
    rw [a,b',fe,fe,fe,zc,c1]
    ring
  · change (∫ x,(prattBinaryStep b w v z x)^2 ∂ν)=_
    have a1 := integral_add ((((B2.add W2).add V2).add H1).add H2) H3
    have a2 := integral_add (((B2.add W2).add V2).add H1) H2
    have a3 := integral_add ((B2.add W2).add V2) H1
    have a4 := integral_add (B2.add W2) V2
    have a5 := integral_add B2 W2
    rw [e2]
    change (∫ x,
      F (fun x=>b x^2) c c x+F (fun x=>w x^2) z2 c x+F (fun x=>v x^2) c z2 x+
      F (fun x=>2*(b x*w x)) z c x+F (fun x=>2*(b x*v x)) c z x+
      F (fun x=>2*(w x*v x)) z z x ∂ν)=_
    simp only [Pi.add_apply] at a1 a2 a3 a4 a5 ⊢
    rw [a1,a2,a3,a4,a5,fe (fun x=>b x^2) c c,fe (fun x=>w x^2) z2 c,
      fe (fun x=>v x^2) c z2,fe (fun x=>2*(b x*w x)) z c,
      fe (fun x=>2*(b x*v x)) c z,fe (fun x=>2*(w x*v x)) z z,zc,c1]
    change (∫ x,b x^2 ∂κ)*(1*1)+(∫ x,w x^2 ∂κ)*((∫ x,z x^2 ∂μ)*1)+
      (∫ x,v x^2 ∂κ)*(1*(∫ x,z x^2 ∂μ))+_+_+_ = _
    ring

#print axioms pratt_binary_centered_step_moments
end
end Pratt
