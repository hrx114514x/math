import Suite.PrattResumeLabelDepthFourier
import Suite.PrattResumeLabelLogStatisticFirst
import Suite.PrattResumeLabelRenewalMass
import Mathlib.Data.Complex.BigOperators
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2800000

def prattLabelDepthMean (F : ℕ→ℂ) (u : ℝ) : ℂ :=
  (Real.exp (-u):ℂ)*∑ p∈prattLabelExpPrimeCut u,F p

def prattLabelDepthModel (F : ℕ→ℂ) (u : ℝ) : ℂ :=
  ∑ q∈prattLabelExpPrimeCut u,F q/(((q:ℝ)-1):ℂ)

def prattLabelDepthChildMean (F : ℕ→ℂ) (u : ℝ) : ℂ :=
  (Real.exp (-u):ℂ)*∑ p∈prattLabelExpPrimeCut u,∑ q∈children p,F q

theorem pratt_label_children_eq_divisors_filter (p : ℕ) :
    children p=((p-1).divisors.filter Nat.Prime) := by
  ext q
  rw [children,Finset.mem_filter,Nat.mem_primeFactors,Nat.mem_divisors]
  tauto

theorem pratt_label_divisor_coordinate_re (z : ℂ) (q : ℕ) :
    (z/(((q:ℝ):ℂ)-1)).re=z.re/((q:ℝ)-1) := by
  rw [show ((q:ℝ):ℂ)-1=Complex.ofReal ((q:ℝ)-1) by rw [Complex.ofReal_sub,Complex.ofReal_one],Complex.div_ofReal_re]

theorem pratt_label_divisor_coordinate_im (z : ℂ) (q : ℕ) :
    (z/(((q:ℝ):ℂ)-1)).im=z.im/((q:ℝ)-1) := by
  rw [show ((q:ℝ):ℂ)-1=Complex.ofReal ((q:ℝ)-1) by rw [Complex.ofReal_sub,Complex.ofReal_one],Complex.div_ofReal_im]

theorem pratt_labels_complex_log_statistic_first (H : PrattLabelsExternalH) (a B : ℝ)
    (ha : 0<a) (ha' : a<1/2) (hB : 0<B) :
    ∃ K : ℝ,0<K ∧ ∀ u : ℝ,4≤u → ∀ F : ℕ→ℂ,
      (∀ q,q.Prime→‖F q‖≤B*Real.log (q:ℝ)) →
      ‖prattLabelDepthChildMean F u-prattLabelDepthModel F u/(u:ℂ)‖≤K*u^(-a) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_log_statistic_first H a B ha ha' hB
  refine ⟨2*K,by positivity,?_⟩
  intro u hu F hF
  let G := prattLabelDepthChildMean F u-prattLabelDepthModel F u/(u:ℂ)
  have hRe := HK u hu (fun q=>(F q).re) (fun q hq=>(Complex.abs_re_le_norm _).trans (hF q hq))
  have hIm := HK u hu (fun q=>(F q).im) (fun q hq=>(Complex.abs_im_le_norm _).trans (hF q hq))
  have HR : |G.re|≤K*u^(-a) := by
    unfold prattLabelFirstPrefix prattLabelPrimeChildModel at hRe
    unfold G prattLabelDepthChildMean prattLabelDepthModel prattLabelExpPrimeCut
    simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.re_sum,Complex.div_ofReal_re,pratt_label_divisor_coordinate_re,pratt_label_children_eq_divisors_filter] using hRe
  have HI : |G.im|≤K*u^(-a) := by
    unfold prattLabelFirstPrefix prattLabelPrimeChildModel at hIm
    unfold G prattLabelDepthChildMean prattLabelDepthModel prattLabelExpPrimeCut
    simpa only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,Complex.im_sum,Complex.div_ofReal_im,pratt_label_divisor_coordinate_im,pratt_label_children_eq_divisors_filter] using hIm
  exact (Complex.norm_le_abs_re_add_abs_im G).trans
    ((add_le_add HR HI).trans_eq (by ring))

theorem pratt_labels_depth_first_relation (H : PrattLabelsExternalH) (a : ℝ)
    (ha : 0<a) (ha' : a<1/2) :
    ∃ K : ℝ,0<K ∧ ∀ u : ℝ,4≤u → ∀ z : ℂ,‖z‖≤1 →
      ∀ g : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) →
      let G := prattLabelDepthGenerating z g
      ‖prattLabelDepthMean G u-z*prattLabelDepthModel G u/(u:ℂ)‖≤K*u^(-a) := by
  let B := 2/Real.log 2
  have hB : 0<B := by unfold B; positivity
  obtain ⟨K,hK,HK⟩:=pratt_labels_complex_log_statistic_first H a B ha ha' hB
  refine ⟨K+10,by positivity,?_⟩
  intro u hu z hz g hg G
  have hU : 0<u := by linarith
  let P := prattLabelExpPrimeCut u
  have hG (p : ℕ) (hp : p.Prime) : ‖G p‖≤B*Real.log (p:ℝ) :=
    (pratt_label_depth_generating_bound z hz g hg p hp).trans (pratt_label_vertices_log_upper p hp)
  have hR (p : ℕ) (hp : p∈P) : G p=(g p:ℂ)+z*(∑ q∈children p,G q) := by
    have hP := (Finset.mem_filter.mp hp).2
    by_cases h : p=2
    · subst p
      unfold G prattLabelDepthGenerating
      rw [prattDownWords,if_pos (by norm_num : (2:ℕ)≤2)]
      have he : children 2=∅ := by norm_num [children]
      simp [he]
    · exact pratt_label_depth_generating_recursion z g (by have hh:=hP.two_le; omega)
  have hEq : prattLabelDepthMean G u=
      (prattLabelRenewalProfile g u:ℂ)+z*prattLabelDepthChildMean G u := by
    unfold prattLabelDepthMean prattLabelDepthChildMean prattLabelRenewalProfile prattLabelExpPrimeSum
    change (Real.exp (-u):ℂ)*(∑ p∈P,G p)=_+z*((Real.exp (-u):ℂ)*∑ p∈P,∑ q∈children p,G q)
    rw [Finset.sum_congr rfl hR,Finset.sum_add_distrib,←Finset.mul_sum]
    push_cast
    unfold P prattLabelExpPrimeCut
    ring
  have hPow : 10/u≤10*u^(-a) := by
    rw [div_eq_mul_one_div (10:ℝ) u,show 1/u=u^(-(1:ℝ)) by rw [one_div,Real.rpow_neg hU.le,Real.rpow_one]]
    have hA : u^(-(1:ℝ))≤u^(-a) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_left hA (by norm_num)
  have he : prattLabelDepthMean G u-z*prattLabelDepthModel G u/(u:ℂ)=
      (prattLabelRenewalProfile g u:ℂ)+z*(prattLabelDepthChildMean G u-prattLabelDepthModel G u/(u:ℂ)) := by
    rw [hEq,mul_div_assoc]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,norm_mul]
  calc
    _ ≤ 10*u^(-a)+1*(K*u^(-a)) :=
      add_le_add ((pratt_label_renewal_root_bound g hg u hU).trans hPow)
        (mul_le_mul hz (HK u hu G hG) (norm_nonneg _) (by norm_num))
    _ = _ := by ring

#print axioms pratt_labels_complex_log_statistic_first
#print axioms pratt_labels_depth_first_relation
end
end Pratt
