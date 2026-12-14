import Suite.PrattResumeLabelWassModelIntegrated
import Suite.PrattResumeLabelWassReplacementTonelli
import Suite.PrattResumeLabelWassShiftKernel
import Suite.PrattResumeLabelSharpTailAllEps

namespace Pratt
open MeasureTheory Set Filter
open scoped BigOperators Classical ENNReal
noncomputable section
set_option maxHeartbeats 3700000

def prattLabelCProgressionTail (c : ℕ→ℝ) (s : ℝ) (q : ℕ) : ℝ :=
  ∑' r,if q∈children r ∧ Real.exp s<(r:ℝ) then c r else 0

def prattLabelWassActualIntegrand (c : ℕ→ℝ) (q : ℕ) (s : ℝ) : ℝ :=
  if q.Prime ∧ Real.log (q:ℝ)<s then
    (Real.log (q:ℝ)/s)*|prattLabelCProgressionTail c s q-c q*Real.log (q:ℝ)/s|
  else 0

theorem pratt_label_wass_actual_integrand_compare (c : ℕ→ℝ)
    (hC : ∀ r,0≤c r) (hP : ∀ r,¬r.Prime→c r=0) (hS : Summable c)
    (q : ℕ) (s : ℝ) (hs : 0<s) :
    ENNReal.ofReal (prattLabelWassActualIntegrand c q s) ≤
      ENNReal.ofReal (prattLabelWassModelIntegrand q s) +
        (∑' r,ENNReal.ofReal (prattLabelWassReplacementKernel
          (fun r=>|c r-prattLabelRootModel r|) q r s)) +
        ENNReal.ofReal (prattLabelWassShiftKernel c q s) := by
  let L := Real.log (q:ℝ)
  let E (r : ℕ) := |c r-prattLabelRootModel r|
  by_cases hq : q.Prime ∧ L<s
  · have hL : 0<L := Real.log_pos (by exact_mod_cast hq.1.one_lt)
    have hq₀ : (0:ℝ)<q := by exact_mod_cast hq.1.pos
    have hLq : (q:ℝ)≤Real.exp s := by
      rw [← Real.exp_log hq₀]
      exact Real.exp_le_exp.mpr hq.2.le
    have hq1 : 0<(q:ℝ)-1 := by
      have HH : (2:ℝ)≤q := by exact_mod_cast hq.1.two_le
      linarith
    let T (r : ℕ) : Prop := q∈children r ∧ Real.exp s<(r:ℝ)
    let C (r : ℕ) : ℝ := if T r then c r else 0
    let B (r : ℕ) : ℝ := if T r then prattLabelRootModel r else 0
    let W (r : ℕ) : ℝ := if T r then E r else 0
    have hAbs : Summable E := (hS.sub pratt_label_root_model_summable).abs
    have hC' : Summable C := Summable.of_nonneg_of_le
      (fun r=>by unfold C; split <;> first | exact hC _ | exact le_rfl)
      (fun r=>by unfold C; split <;> first | exact hC _ | exact le_rfl) hS
    have hB' : Summable B := pratt_label_wass_progression_summable s q
    have hW' : Summable W := Summable.of_nonneg_of_le
      (fun r=>by unfold W; split <;> first | exact abs_nonneg _ | exact le_rfl)
      (fun r=>by unfold W; split <;> first | exact abs_nonneg _ | exact le_rfl) hAbs
    have hWN (r : ℕ) : W r=|C r-B r| := by
      unfold W C B E
      by_cases H : T r <;> simp [H]
    have hErr : |(∑' r,C r)-(∑' r,B r)|≤∑' r,W r := by
      rw [←hC'.tsum_sub hB']
      have H := norm_tsum_le_tsum_norm (f:=fun r=>C r-B r)
        (by simpa only [Real.norm_eq_abs,←hWN] using hW')
      simpa only [Real.norm_eq_abs,←hWN] using H
    have hD (r : ℕ) : (L/s)*W r = prattLabelWassReplacementKernel E q r s := by
      by_cases hr : r.Prime
      · by_cases hqr : q∈children r
        · have hK : prattLabelWassReplacementKernel E q r s=
              (Ioo L (Real.log (r:ℝ))).indicator (fun t=>E r*(L/t)) s := if_pos ⟨hr,hqr⟩
          rw [hK]
          have hR : (0:ℝ)<r := by exact_mod_cast hr.pos
          have HH : T r ↔ s∈Ioo L (Real.log (r:ℝ)) := by
            constructor
            · intro H
              have h := Real.log_lt_log (Real.exp_pos s) H.2
              rw [Real.log_exp] at h
              exact ⟨hq.2,h⟩
            · intro H
              have hh := Real.exp_lt_exp.mpr H.2
              rw [Real.exp_log hR] at hh
              exact ⟨hqr,hh⟩
          unfold W
          by_cases hx : T r
          · rw [if_pos hx,indicator_of_mem (HH.mp hx)]
            exact mul_comm _ _
          · rw [if_neg hx,indicator_of_not_mem (fun h=>hx (HH.mpr h)),mul_zero]
        · have HK : prattLabelWassReplacementKernel E q r s=0 := if_neg (fun h=>hqr h.2)
          rw [HK]
          unfold W
          rw [if_neg (fun h=>hqr h.1),mul_zero]
      · have HK : prattLabelWassReplacementKernel E q r s=0 := if_neg (fun h=>hr h.1)
        rw [HK]
        have HE : E r=0 := by simp [E,hP r hr,prattLabelRootModel,hr]
        unfold W
        by_cases hT : T r <;> simp [hT,HE]
    have hLT : 0≤L/s := div_nonneg hL.le hs.le
    have hShift : |1/(((q:ℝ)-1)*s)-c q*L/s|=(L/s)*|c q-prattLabelShiftedRootModel q| := by
      rw [prattLabelShiftedRootModel,if_pos hq.1]
      rw [show 1/(((q:ℝ)-1)*s)-c q*L/s= -(L/s)*(c q-1/(((q:ℝ)-1)*L)) by
        field_simp [hq1.ne',hL.ne',hs.ne'] <;> ring]
      rw [abs_mul,abs_neg,abs_of_nonneg hLT]
    have hTri : |(∑' r,C r)-c q*L/s|≤
        |(∑' r,B r)-1/(((q:ℝ)-1)*s)|+(∑' r,W r)+
          (L/s)*|c q-prattLabelShiftedRootModel q| := by
      have HH := (abs_sub_le (∑' r,C r) (∑' r,B r) (c q*L/s)).trans
        (add_le_add hErr (abs_sub_le (∑' r,B r) (1/(((q:ℝ)-1)*s)) (c q*L/s)))
      rw [hShift] at HH
      exact HH.trans_eq (by ring)
    have hTS : ENNReal.ofReal ((L/s)*(∑' r,W r))=
        ∑' r,ENNReal.ofReal (prattLabelWassReplacementKernel E q r s) := by
      simp_rw [←hD]
      rw [←tsum_mul_left,ENNReal.ofReal_tsum_of_nonneg
        (fun r=>mul_nonneg hLT (by unfold W; split <;> first | exact abs_nonneg _ | exact le_rfl))
        (hW'.mul_left _)]
    rw [prattLabelWassActualIntegrand,if_pos hq,prattLabelWassModelIntegrand,if_pos ⟨hq.1,hLq⟩,
      prattLabelWassShiftKernel,if_pos hq.1,indicator_of_mem (show s∈Ioi L from hq.2),←hTS]
    change ENNReal.ofReal ((L/s)*|(∑' r,C r)-c q*L/s|) ≤
      ENNReal.ofReal ((L/s)*|(∑' r,B r)-1/(((q:ℝ)-1)*s)|)+
        ENNReal.ofReal ((L/s)*(∑' r,W r))+ENNReal.ofReal ((L/s)^2*|c q-prattLabelShiftedRootModel q|)
    have HW : 0≤∑' r,W r := tsum_nonneg (fun r=>by unfold W; split <;> first | exact abs_nonneg _ | exact le_rfl)
    rw [←ENNReal.ofReal_add (mul_nonneg hLT (abs_nonneg _)) (mul_nonneg hLT HW),
      ←ENNReal.ofReal_add (add_nonneg (mul_nonneg hLT (abs_nonneg _)) (mul_nonneg hLT HW))
         (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left hTri hLT).trans_eq (by ring)
  · rw [prattLabelWassActualIntegrand,if_neg hq,ENNReal.ofReal_zero]
    exact bot_le

#print axioms pratt_label_wass_actual_integrand_compare
end
end Pratt
