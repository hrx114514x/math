import Suite.PrattResumeLabelPositiveFromTail
import Suite.PrattResumeLabelSharpTailAllEps

namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1900000

def prattLabelUpwardKernel (c : ℕ→ℝ) (q r : ℕ) : ℝ :=
  if q∈children r then c r/c q else 0

/-- Genuine normalized prime Markov transition from each prime label.
This does not assert an infinite coupling or limit of a sampled path. -/
theorem pratt_labels_positive_balance_kernel (H : PrattLabelsExternalH) :
    ∃ c : ℕ→ℝ,(∀ q,0≤c q) ∧ Summable c ∧ (∀ q,q.Prime→0<c q) ∧
      (∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) ∧
      ∀ q,q.Prime→
        (∀ r,0≤prattLabelUpwardKernel c q r) ∧
        (∀ r : ℕ, prattLabelUpwardKernel c q r ≠ 0 → r.Prime ∧ q < r ∧ q ∣ r - 1) ∧
        Summable (prattLabelUpwardKernel c q) ∧
        (∑' r,prattLabelUpwardKernel c q r)=1 := by
  classical
  obtain ⟨c,hC,hP,hSum,hTc,hBalance,hTail⟩:=pratt_labels_sharp_tail_all_eps H
  obtain ⟨K,hK,HK⟩:=hTail (1/4) (by norm_num)
  have hTail' (Z : ℝ) (hZ : 4≤Z) :
      Summable (fun q : ℕ=>if Real.exp Z<(q:ℝ) then |c q-prattLabelRootModel q| else 0) ∧
      (∑' q : ℕ,if Real.exp Z<(q:ℝ) then |c q-prattLabelRootModel q| else 0)≤
        K*Z^(-1-(1/4:ℝ)) := by
    have H₀ : 3≤Real.exp Z := by linarith [Real.add_one_le_exp Z]
    simpa only [Real.log_exp,(show (-(3/2:ℝ)+1/4)=(-1-(1/4:ℝ)) by norm_num)] using
      HK (Real.exp Z) H₀
  have hStrict := pratt_labels_positive_from_tail H c hC hSum hBalance K 4 (1/4) hK
    (by norm_num) hTail'
  refine ⟨c,hC,hSum,hStrict,hTc,?_⟩
  intro q hq
  have hc := hStrict q hq
  let f (r : ℕ) := if q∈children r then c r else (0:ℝ)
  have hF₀ (r : ℕ) : 0≤f r := by unfold f; split <;> first | exact hC _ | exact le_rfl
  have hF : Summable f := Summable.of_nonneg_of_le hF₀
    (fun r=>by unfold f; split <;> first | exact le_rfl | exact hC _) hSum
  have hE (r : ℕ) : prattLabelUpwardKernel c q r=f r*(c q)⁻¹ := by
    unfold prattLabelUpwardKernel f
    by_cases h : q ∈ children r
    · rw [if_pos h, if_pos h, div_eq_mul_inv]
    · rw [if_neg h, if_neg h, zero_mul]
  refine ⟨fun r=>by rw [hE]; exact mul_nonneg (hF₀ r) (inv_nonneg.mpr hc.le),?_,?_,?_⟩
  · intro r hr
    have hqr : q∈children r := by
      by_contra hn
      exact hr (by rw [prattLabelUpwardKernel, if_neg hn])
    have hrp : r.Prime := by
      by_contra nh
      exact hr (by rw [prattLabelUpwardKernel,if_pos hqr,hP r nh,zero_div])
    exact ⟨hrp,child_lt hqr,Nat.dvd_of_mem_primeFactors hqr⟩
  · exact (hF.mul_right ((c q)⁻¹)).congr (fun r=>(hE r).symm)
  · simp_rw [hE]
    rw [tsum_mul_right,←hBalance q,mul_inv_cancel₀ hc.ne']

#print axioms pratt_labels_positive_balance_kernel
end
end Pratt
