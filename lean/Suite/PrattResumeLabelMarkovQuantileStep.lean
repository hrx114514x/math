import Suite.PrattResumeLabelDiscreteQuantile
import Suite.PrattResumeLabelWassActualCompare
import Suite.PrattResumeLabelPositiveBalanceKernel

namespace Pratt
open MeasureTheory Set Filter
open scoped BigOperators Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 2100000

def prattLabelMarkovQuantile (c : ℕ→ℝ) (q : ℕ) (u : ℝ) : ℕ :=
  prattUniformQuantile (prattLabelUpwardKernel c q) u

def prattLabelQuantileIncrement (c : ℕ→ℝ) (q : ℕ) (u : ℝ) : ℝ :=
  Real.log (Real.log (prattLabelMarkovQuantile c q u:ℝ))-Real.log (Real.log (q:ℝ))

theorem pratt_label_markov_quantile_threshold (c : ℕ→ℝ) (q : ℕ) (hq : q.Prime)
    (h₀ : ∀ r,0≤prattLabelUpwardKernel c q r)
    (hS : HasSum (prattLabelUpwardKernel c q) 1)
    (hP : ∀ r : ℕ, prattLabelUpwardKernel c q r ≠ 0 → r.Prime)
    (t : ℝ) :
    {u : ℝ | u∈Ioo (0:ℝ) 1 ∧ t<prattLabelQuantileIncrement c q u}=
      Ioo (prattDiscreteCDF (prattLabelUpwardKernel c q)
        ⌊Real.exp (Real.exp t*Real.log (q:ℝ))⌋₊) 1 := by
  let p := prattLabelUpwardKernel c q
  let N := ⌊Real.exp (Real.exp t*Real.log (q:ℝ))⌋₊
  rw [←pratt_discrete_quantile_uniform_upper p h₀ hS N]
  ext u
  simp only [mem_setOf_eq]
  by_cases hu : u∈Ioo (0:ℝ) 1
  · have hR := hP _ (ne_of_gt (pratt_discrete_quantile_positive_support p h₀ hS u hu))
    let r := prattDiscreteQuantile p u
    have hr : r.Prime := hR
    have hq₀ : 0<Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
    have hr₀ : 0<Real.log (r:ℝ) := Real.log_pos (by exact_mod_cast hr.one_lt)
    have hrpos : (0:ℝ)<r := by exact_mod_cast hr.pos
    have hN (r : ℕ) : N<r ↔ Real.exp (Real.exp t*Real.log (q:ℝ))<(r:ℝ) :=
      by simpa only [not_le] using (not_congr (Nat.le_floor_iff (Real.exp_pos _).le : r≤_ ↔ _))
    simp only [hu,true_and,prattLabelQuantileIncrement,prattLabelMarkovQuantile,prattUniformQuantile,if_pos hu.2]
    change t < Real.log (Real.log (r:ℝ))-Real.log (Real.log (q:ℝ)) ↔ N<r
    rw [hN,lt_sub_iff_add_lt,←Real.exp_lt_exp,Real.exp_add,Real.exp_log hq₀,Real.exp_log hr₀]
    rw [←Real.exp_lt_exp,Real.exp_log hrpos]
  · simp [hu]

theorem pratt_label_markov_quantile_CDF_tail (c : ℕ→ℝ) (q : ℕ) (s : ℝ)
    (hS : HasSum (prattLabelUpwardKernel c q) 1) :
    1-prattDiscreteCDF (prattLabelUpwardKernel c q) ⌊Real.exp s⌋₊=
      prattLabelCProgressionTail c s q/c q := by
  let p := prattLabelUpwardKernel c q
  let N := ⌊Real.exp s⌋₊
  let P (r : ℕ) := if r≤N then p r else 0
  let T (r : ℕ) := if N<r then p r else 0
  have hP₀ (r : ℕ) (hr : r∉Finset.range (N+1)) : P r=0 :=
    if_neg (fun H=>hr (Finset.mem_range.mpr (Nat.lt_succ_of_le H)))
  have hP : Summable P := summable_of_ne_finset_zero hP₀
  have hT : Summable T := by
    refine (hS.summable.sub hP).congr (fun r=>?_)
    change p r-P r=T r
    by_cases hr : r≤N
    · simp [P,T,hr,not_lt_of_ge hr]
    · simp [P,T,hr,lt_of_not_ge hr]
  have hPT (r : ℕ) : P r+T r=p r := by
    by_cases hr : r≤N
    · simp [P,T,hr,not_lt_of_ge hr]
    · simp [P,T,hr,lt_of_not_ge hr]
  have hA : (∑' r,P r)=prattDiscreteCDF p N := by
    rw [tsum_eq_sum hP₀]
    apply Finset.sum_congr rfl
    intro r hr
    exact if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
  have hB : (∑' r,T r)=prattLabelCProgressionTail c s q/c q := by
    unfold prattLabelCProgressionTail
    rw [←tsum_div_const]
    apply tsum_congr
    intro r
    have hN : N<r ↔ Real.exp s<(r:ℝ) :=
      by simpa only [not_le] using (not_congr (Nat.le_floor_iff (Real.exp_pos _).le : r≤_ ↔ _))
    unfold T p prattLabelUpwardKernel
    by_cases hr : N<r
    · by_cases hqr : q∈children r <;> simp [hr,hN.mp hr,hqr]
    · have H : ¬Real.exp s<(r:ℝ) := fun hh=>hr (hN.mpr hh)
      rw [if_neg hr,if_neg (fun hh=>H hh.2),zero_div]
  have HH := hP.tsum_add hT
  have Hsum : (∑' r,(P r+T r))=1 := by
    simp_rw [hPT]
    exact hS.tsum_eq
  rw [Hsum,hA,hB] at HH
  linarith

#print axioms pratt_label_markov_quantile_threshold
#print axioms pratt_label_markov_quantile_CDF_tail
end
end Pratt
