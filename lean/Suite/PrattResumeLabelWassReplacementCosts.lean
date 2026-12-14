import Suite.PrattResumeLabelLogWeightedDiscrepancy
import Suite.PrattV14LabelCost
import Mathlib.Analysis.PSeries

namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1900000

def prattLabelShiftedRootModel (q : ℕ) : ℝ :=
  if q.Prime then 1/(((q:ℝ)-1)*Real.log (q:ℝ)) else 0

def prattLabelLogParentSpan (r : ℕ) : ℝ :=
  ∑ q∈children r, Real.log (q:ℝ)*Real.log (Real.log (r:ℝ)/Real.log (q:ℝ))

/-- The two actual root-model replacement costs in the Markov-section
proof are finite. This is not the signed AP comparison or the coupling. -/
theorem pratt_labels_wass_replacement_costs (H : PrattLabelsExternalH) :
    ∃ c : ℕ→ℝ, (∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) ∧
      Summable (fun r=>|c r-prattLabelRootModel r| *prattLabelLogParentSpan r) ∧
      Summable (fun q : ℕ=>Real.log (q:ℝ)*|c q-prattLabelShiftedRootModel q|) := by
  obtain ⟨c,hC,hP,hSum,hTc,hWeighted⟩:=pratt_labels_log_weighted_discrepancy H
  let ℓ := Real.log 2
  have hℓ : 0<ℓ := Real.log_pos (by norm_num)
  let E (q : ℕ) := |c q-prattLabelRootModel q|
  have hZero (q : ℕ) (hq : ¬q.Prime) : E q=0 := by simp [E,hP q hq,prattLabelRootModel,hq]
  have hTwo (q : ℕ) (hq : q.Prime) : ℓ≤Real.log (q:ℝ) :=
    Real.log_le_log (by norm_num : 0<(2:ℝ)) (by exact_mod_cast hq.two_le)
  have hW (q : ℕ) (hq : q.Prime) : Real.log (q:ℝ)≤
      ℓ^(-(1/4):ℝ)*(Real.log (q:ℝ))^(5/4:ℝ) := by
    let L := Real.log (q:ℝ)
    have hL := hℓ.trans_le (hTwo q hq)
    calc
      _ = L^(-(1/4):ℝ)*L^(5/4:ℝ) := by
        rw [←Real.rpow_add hL,show (-(1/4):ℝ)+5/4=1 by norm_num,Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hℓ (hTwo q hq) (by norm_num)) (Real.rpow_nonneg hL.le _)
  refine ⟨c,hTc,?_,?_⟩
  · let B := 4/ℓ^(1/4:ℝ)
    have hSpan (r : ℕ) (hr : r.Prime) : 0≤prattLabelLogParentSpan r ∧
        prattLabelLogParentSpan r≤B*(Real.log (r:ℝ))^(5/4:ℝ) := by
      let L := Real.log (r:ℝ)
      have hL := hℓ.trans_le (hTwo r hr)
      have hChild (q : ℕ) (hq : q∈children r) :
          ℓ≤Real.log (q:ℝ) ∧ Real.log (q:ℝ)≤L :=
        ⟨hTwo q (child_prime hq),Real.log_le_log
          (by exact_mod_cast (child_prime hq).pos) (by exact_mod_cast (child_lt hq).le)⟩
      constructor
      · apply Finset.sum_nonneg
        intro q hq
        have HH := hChild q hq
        refine mul_nonneg (hℓ.le.trans HH.1) (Real.log_nonneg ?_)
        exact (le_div_iff₀ (hℓ.trans_le HH.1)).mpr (by simpa using HH.2)
      · have HS (q : ℕ) (hq : q∈children r) :
            Real.log (q:ℝ)*Real.log (L/Real.log (q:ℝ))≤
              (4*(L/ℓ)^(1/4:ℝ))*Real.log (q:ℝ) := by
          have HH := hChild q hq
          have Hlog := Real.log_le_log (div_pos hL (hℓ.trans_le HH.1))
            (div_le_div_of_nonneg_left hL.le hℓ HH.1)
          have Hpow := Real.log_le_rpow_div (div_nonneg hL.le hℓ.le) (by norm_num : (0:ℝ)<1/4)
          exact (mul_le_mul_of_nonneg_left (Hlog.trans (Hpow.trans_eq (by ring)))
            (hℓ.le.trans HH.1)).trans_eq (mul_comm _ _)
        refine (Finset.sum_le_sum HS).trans ?_
        rw [←Finset.mul_sum]
        calc
          _ ≤ (4*(L/ℓ)^(1/4:ℝ))*L :=
            mul_le_mul_of_nonneg_left (children_log_sum_le hr) (by positivity)
          _ = _ := by
            unfold B
            rw [Real.div_rpow hL.le hℓ.le]
            have HH : L^(1/4:ℝ)*L=L^(5/4:ℝ) := calc
              _ = L^(1/4:ℝ)*L^(1:ℝ) := by rw [Real.rpow_one]
              _ = _ := by rw [←Real.rpow_add hL]; congr 1 <;> ring
            change 4*(L^(1/4:ℝ)/ℓ^(1/4:ℝ))*L=4/ℓ^(1/4:ℝ)*L^(5/4:ℝ)
            rw [←HH]
            ring
    apply Summable.of_nonneg_of_le (f:=fun q=>B*(E q*(Real.log (q:ℝ))^(5/4:ℝ))) _ _
      (hWeighted.mul_left B)
    · intro r
      by_cases hr : r.Prime
      · exact mul_nonneg (abs_nonneg _) (hSpan r hr).1
      · change 0≤E r*_
        rw [hZero r hr,zero_mul]
    · intro r
      change E r*prattLabelLogParentSpan r≤_
      by_cases hr : r.Prime
      · exact (mul_le_mul_of_nonneg_left (hSpan r hr).2 (abs_nonneg _)).trans_eq (by ring)
      · simp [hZero r hr]
  · let B := ℓ^(-(1/4):ℝ)
    let w (q : ℕ) := 2*(1/(q:ℝ)^(2:ℝ))
    have hw : Summable w := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<2)).mul_left 2
    apply Summable.of_nonneg_of_le (f:=fun q=>B*(E q*(Real.log (q:ℝ))^(5/4:ℝ))+w q)
      (fun q=>mul_nonneg (Real.log_natCast_nonneg _) (abs_nonneg _)) _
      ((hWeighted.mul_left B).add hw)
    intro q
    by_cases hq : q.Prime
    · let L := Real.log (q:ℝ)
      have hL := hℓ.trans_le (hTwo q hq)
      have h₂ : (2:ℝ)≤q := by exact_mod_cast hq.two_le
      have hQ : (0:ℝ)<q := by linarith
      have hq1 : 0<(q:ℝ)-1 := by linarith
      have hB : 0≤B := by unfold B; positivity
      have hEq : L*|prattLabelRootModel q-prattLabelShiftedRootModel q|=1/((q:ℝ)*((q:ℝ)-1)) := by
        rw [prattLabelRootModel,prattLabelShiftedRootModel,if_pos hq,if_pos hq]
        change L*|1/((q:ℝ)*L)-1/(((q:ℝ)-1)*L)|=_
        have H : 1/((q:ℝ)*L)≤1/(((q:ℝ)-1)*L) :=
          one_div_le_one_div_of_le (mul_pos hq1 hL) (mul_le_mul_of_nonneg_right (by linarith) hL.le)
        rw [abs_of_nonpos (sub_nonpos.mpr H)]
        field_simp [hQ.ne',hq1.ne',hL.ne']
        <;> ring
      have hR : 1/((q:ℝ)*((q:ℝ)-1))≤w q := by
        have hD : (q:ℝ)*((q:ℝ)/2)≤(q:ℝ)*((q:ℝ)-1) :=
          mul_le_mul_of_nonneg_left (by linarith) hQ.le
        refine (one_div_le_one_div_of_le (by positivity) hD).trans_eq ?_
        unfold w
        have hp : (q:ℝ)^(2:ℝ)=(q:ℝ)^2 := by norm_num
        rw [hp]
        ring
      have hTri := abs_sub_le (c q) (prattLabelRootModel q) (prattLabelShiftedRootModel q)
      change L*|c q-prattLabelShiftedRootModel q|≤_
      refine (mul_le_mul_of_nonneg_left hTri hL.le).trans ?_
      rw [mul_add,hEq]
      exact add_le_add
        ((mul_le_mul_of_nonneg_right (hW q hq) (abs_nonneg _)).trans_eq (by unfold B E; ring))
        hR
    · rw [hP q hq,prattLabelShiftedRootModel,if_neg hq,sub_zero,abs_zero,mul_zero]
      exact add_nonneg (by unfold B E; positivity) (by unfold w; positivity)

#print axioms pratt_labels_wass_replacement_costs
end
end Pratt
