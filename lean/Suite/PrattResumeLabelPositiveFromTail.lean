import Suite.PrattResumeLabelFixedProgressionRootLower
import Suite.PrattResumeLabelParentBalanceSource
import Suite.PrattResumeLabelParentBalanceSource
import Suite.PrattResumeLabelRenewalMassLimit

namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2600000

theorem pratt_labels_positive_from_tail (H : PrattLabelsExternalH) (c : ℕ→ℝ)
    (hC : ∀ r,0≤c r) (hSum : Summable c)
    (hBalance : ∀ q,c q=(∑' r,if q∈children r then c r else 0))
    (K Z₀ b : ℝ) (hK : 0<K) (hb : 0<b)
    (hTail : ∀ Z : ℝ,Z₀≤Z→
      Summable (fun q : ℕ=>if Real.exp Z<(q:ℝ) then |c q-prattLabelRootModel q| else 0) ∧
        (∑' q : ℕ,if Real.exp Z<(q:ℝ) then |c q-prattLabelRootModel q| else 0)≤K*Z^(-1-b)) :
    ∀ q : ℕ,q.Prime→0<c q := by
  intro q hq
  obtain ⟨A,hA,HA⟩:=pratt_label_fixed_progression_root_lower H q hq
  by_contra h
  have hqC : c q=0 := le_antisymm (le_of_not_gt h) (hC q)
  let N (r : ℕ) := if q∈children r then c r else (0:ℝ)
  have hN₀ (r : ℕ) : 0≤N r := by unfold N; split <;> first | exact hC _ | exact le_rfl
  have hNs : Summable N := Summable.of_nonneg_of_le hN₀
    (fun r=>by unfold N; split <;> first | exact le_rfl | exact hC _) hSum
  have hNsum : (∑' r,N r)=0 := (hBalance q).symm.trans hqC
  have hZero (r : ℕ) (hr : r.Prime) (hd : q∣r-1) : c r=0 := by
    have hR : q∈children r := by
      unfold children
      exact Nat.mem_primeFactors.mpr ⟨hq,hd,by have H := hr.two_le; omega⟩
    have H := hNs.sum_le_tsum {r} (fun x _=>hN₀ x)
    rw [Finset.sum_singleton,hNsum,show N r=c r from if_pos hR] at H
    exact le_antisymm H (hC r)
  let l := Real.log 2
  have hl : 0<l := Real.log_pos (by norm_num)
  have HN : Tendsto (fun j : ℕ=>(j:ℝ)*l) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos hl).mpr (tendsto_natCast_atTop_atTop (R:=ℝ))
  have Hdec : Tendsto (fun j : ℕ=>K*l^(-1-b)*(j:ℝ)^(-b)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      ((tendsto_rpow_neg_atTop hb).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (K*l^(-1-b))
  have HE : ∀ᶠ J : ℕ in atTop,False := by
    filter_upwards [HA,HN.eventually (eventually_ge_atTop Z₀),
      (tendsto_order.mp Hdec).2 A hA,eventually_ge_atTop (1:ℕ)] with J HJ HZ HS HJ₁
    let Z := (J:ℝ)*l
    have hJ : (0:ℝ)<J := by exact_mod_cast HJ₁
    obtain ⟨S,hS,hA₁⟩:=HJ
    obtain ⟨hd,hTail₁⟩:=hTail Z HZ
    have hL := hd.sum_le_tsum S (fun r _=>by split <;> positivity)
    have hM (r : ℕ) (hr : r∈S) :
        (if Real.exp Z<(r:ℝ) then |c r-prattLabelRootModel r| else 0)=prattLabelRootModel r := by
      obtain ⟨hPr,hDiv,hExp⟩:=hS r hr
      rw [if_pos hExp,hZero r hPr hDiv,zero_sub,abs_neg,abs_of_nonneg (pratt_label_root_model_nonneg r)]
    have HL : (∑ r∈S,prattLabelRootModel r)≤K*Z^(-1-b) := by
      have HM := Finset.sum_congr rfl hM
      rw [HM] at hL
      exact hL.trans hTail₁
    have Hcalc : (J:ℝ)*(K*Z^(-1-b))=K*l^(-1-b)*(J:ℝ)^(-b) := by
      unfold Z
      rw [Real.mul_rpow hJ.le hl.le]
      calc
        _ = (K*l^(-1-b))*((J:ℝ)*(J:ℝ)^(-1-b)) := by ring
        _ = _ := by
          rw [show (J:ℝ)*(J:ℝ)^(-1-b)=(J:ℝ)^(1:ℝ)*(J:ℝ)^(-1-b) by rw [Real.rpow_one],
            ←Real.rpow_add hJ,show (1:ℝ)+(-1-b)= -b by ring]
    have H₁ := mul_le_mul_of_nonneg_left (hA₁.trans HL) hJ.le
    rw [show (J:ℝ)*(A/(J:ℝ))=A by field_simp [hJ.ne'],Hcalc] at H₁
    exact not_lt_of_ge H₁ HS
  obtain ⟨J,hJ⟩:=eventually_atTop.mp HE
  exact hJ J le_rfl

#print axioms pratt_labels_positive_from_tail
end
end Pratt
