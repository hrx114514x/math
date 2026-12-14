import Suite.PrattResumeEarlyLongRowOneTsum
import Suite.PrattResumeEarlyUnrestrictedRow
import Suite.PrattResumeEarlySeries
import Mathlib.Analysis.PSeries

namespace Pratt
open Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1100000

def prattEarlyActualLongTerm (σ : ℝ) (q m : ℕ) : ℝ :=
  if (m*q+1).Prime ∧ (Real.log (q:ℝ))^(3/4:ℝ)≤Real.log (m:ℝ)
  then prattEarlyWeightRatio σ q (m*q+1) else 0

def prattEarlyActualLongRow (σ : ℝ) (q : ℕ) : ℝ :=
  ∑' m, prattEarlyActualLongTerm σ q m

theorem pratt_early_actual_long_term_nonneg (σ : ℝ) (q m : ℕ) (hq : q.Prime) :
    0≤prattEarlyActualLongTerm σ q m := by
  unfold prattEarlyActualLongTerm
  split_ifs with H
  · exact div_nonneg (pratt_early_row_weight_nonneg σ _ (by exact_mod_cast H.1.one_lt))
      (pratt_early_row_weight_nonneg σ _ (by exact_mod_cast hq.one_lt))
  · rfl

theorem pratt_early_actual_long_row_summable (σ : ℝ) (s0 : 0<σ) (q : ℕ) (hq : q.Prime) :
    Summable (prattEarlyActualLongTerm σ q) ∧
    prattEarlyActualLongRow σ q≤
      2+(250000*Real.exp 2)/Real.log 2*(1+Real.log (8/Real.log 2)+Real.log (2+Real.log q))+
      (250000*Real.exp 2)*(1/2:ℝ)^σ/(σ*Real.log 2) := by
  classical
  let U := fun m : ℕ=>if (m*q+1).Prime then prattEarlyWeightRatio σ q (m*q+1) else 0
  obtain ⟨S,B⟩:=pratt_early_unrestricted_row_tsum σ s0 q hq
  change Summable U at S
  have H (m : ℕ) : prattEarlyActualLongTerm σ q m≤U m := by
    unfold prattEarlyActualLongTerm U
    by_cases p : (m*q+1).Prime
    · by_cases r : (Real.log (q:ℝ))^(3/4:ℝ)≤Real.log (m:ℝ)
      · simp [p,r]
      · simp only [p,r,and_false,if_false,if_true]
        exact div_nonneg (pratt_early_row_weight_nonneg σ _ (by exact_mod_cast p.one_lt))
          (pratt_early_row_weight_nonneg σ _ (by exact_mod_cast hq.one_lt))
    · simp [p]
  have S' := S.of_nonneg_of_le (fun m=>pratt_early_actual_long_term_nonneg σ q m hq) H
  exact ⟨S',(S'.tsum_le_tsum H S).trans B⟩

theorem pratt_early_actual_long_row_nonneg (σ : ℝ) (q : ℕ) (hq : q.Prime) :
    0≤prattEarlyActualLongRow σ q :=
  tsum_nonneg (fun m=>pratt_early_actual_long_term_nonneg σ q m hq)

/-- Actual logarithmic-cost majorant for the exceptional long sources.
The row is the true infinite sum, not an assumed constant bound. -/
theorem pratt_early_long_exception_point_bound (z σ : ℝ)
    (z0 : 0≤z) (z1 : z≤1) (s0 : 0<σ) :
    ∃ C : ℝ,0≤C ∧ ∀ q : ℕ,q.Prime →
      prattEarlySeriesTerm z σ q*prattEarlyActualLongRow σ q≤C*(Real.log q)^2/q := by
  let L := Real.log 2
  let B := 250000*Real.exp 2/L
  let M := 2+B*(2+Real.log (8/L))+(250000*Real.exp 2)*(1/2:ℝ)^σ/(σ*L)
  have l0 : 0<L := Real.log_pos (by norm_num)
  have l1 : L≤1 := by
    unfold L
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have b0 : 0≤B := by unfold B; positivity
  have log0 : 0≤Real.log (8/L) :=
    Real.log_nonneg ((le_div_iff₀ l0).mpr (by linarith only [l1]))
  have m0 : 0≤M := by
    unfold M
    exact add_nonneg (add_nonneg (by norm_num)
      (mul_nonneg b0 (add_nonneg (by norm_num) log0))) (by positivity)
  refine ⟨(2/L)/L^σ*(M/L+B),by positivity,?_⟩
  intro q qP
  let u := Real.log q
  have q0 : (0:ℝ)<q := by exact_mod_cast qP.pos
  have lo : L≤u := Real.log_le_log (by norm_num) (by exact_mod_cast qP.two_le)
  have u0 : 0<u := l0.trans_le lo
  have W0 : 0<L^σ := Real.rpow_pos_of_pos l0 _
  have W := Real.rpow_le_rpow l0.le lo s0.le
  have F0 := pratt_early_mass_nonneg z z0 q q
  have F := (pratt_full_early_mass_log_bound z z0 z1 qP).1.trans
    (pratt_full_early_mass_log_bound z z0 z1 qP).2
  have F' : prattFullEarlyMass z q≤(2/L)*u := by
    change prattFullEarlyMass z q≤2*u/L-1 at F
    calc
      _≤2*u/L-1 := F
      _≤2*u/L := sub_le_self _ (by norm_num)
      _=(2/L)*u := by ring
  have R0 := pratt_early_actual_long_row_nonneg σ q qP
  have R := (pratt_early_actual_long_row_summable σ s0 q qP).2
  have lg : Real.log (2+u)≤1+u := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0<2+u)]
  have MR : prattEarlyActualLongRow σ q≤M+B*u := by
    have S := mul_le_mul_of_nonneg_left lg b0
    change prattEarlyActualLongRow σ q ≤
      2+B*(1+Real.log (8/L)+Real.log (2+u))+(250000*Real.exp 2)*(1/2:ℝ)^σ/(σ*L) at R
    unfold M
    linarith only [R,S]
  have MR' : prattEarlyActualLongRow σ q≤(M/L+B)*u := by
    have L' := mul_le_mul_of_nonneg_left lo (div_nonneg m0 l0.le)
    have E : M/L*L=M := div_mul_cancel₀ _ l0.ne'
    rw [E] at L'
    rw [add_mul]
    exact MR.trans (add_le_add_right L' _)
  have series : prattEarlySeriesTerm z σ q≤((2/L)/L^σ)*u/q := by
    rw [prattEarlySeriesTerm,if_pos qP]
    change prattFullEarlyMass z q/((q:ℝ)*u^σ)≤_
    calc
      _≤prattFullEarlyMass z q/((q:ℝ)*L^σ) :=
        div_le_div_of_nonneg_left F0 (mul_pos q0 W0) (mul_le_mul_of_nonneg_left W q0.le)
      _≤((2/L)*u)/((q:ℝ)*L^σ) := div_le_div_of_nonneg_right F' (mul_nonneg q0.le W0.le)
      _=((2/L)/L^σ)*u/q := by ring
  calc
    _≤(((2/L)/L^σ)*u/q)*((M/L+B)*u) :=
      mul_le_mul series MR' R0 (by positivity)
    _= _ := by dsimp only [u]; ring

#print axioms pratt_early_actual_long_row_summable
#print axioms pratt_early_long_exception_point_bound
end
end Pratt
