import Suite.PrattResumeLabelTailAsymptotic
import Suite.PrattResumeLabelActualDeficitLower
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem pratt_label_tail_power_normalized (c : ℕ→ℝ) (r : ℝ) (hr : 0<r)
    (h : Tendsto (fun z : ℝ=>Real.log z*(∑' q : ℕ,if z<(q:ℝ) then c q else 0)) atTop (𝓝 1)) :
    Tendsto (fun u : ℝ=>Real.log u*(∑' q : ℕ,if u^r<(q:ℝ) then c q else 0))
      atTop (𝓝 (1/r)) := by
  have H := (h.comp (tendsto_rpow_atTop hr)).const_mul (1/r)
  have HG : Tendsto (fun u : ℝ=>(1/r)*(Real.log (u^r)*(∑' q : ℕ,if u^r<(q:ℝ) then c q else 0)))
      atTop (𝓝 (1/r)) := by simpa only [Function.comp_def,mul_one] using H
  refine HG.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
  have hp : 0<u := by linarith
  rw [Real.log_rpow hp]
  field_simp [hr.ne']
  ring

theorem pratt_label_deficit_tail_partition (c : ℕ→ℝ) (h0 : c 0=0) (z : ℝ) (hz : 0≤z) :
    (∑' q,if q∈Finset.Icc 1 ⌊z⌋₊ then 0 else c q)=(∑' q : ℕ,if z<(q:ℝ) then c q else 0) := by
  apply tsum_congr
  intro q
  by_cases hq : q=0
  · simp [hq,h0,hz]
  have hp : 1≤q := Nat.pos_of_ne_zero hq
  have he : q∈Finset.Icc 1 ⌊z⌋₊ ↔ (q:ℝ)≤z := by
    rw [Finset.mem_Icc]
    exact ⟨fun h=>(Nat.le_floor_iff hz).mp h.2,fun h=>⟨hp,Nat.le_floor h⟩⟩
  by_cases H : (q:ℝ)≤z
  · rw [if_pos (he.mpr H),if_neg (not_lt_of_ge H)]
  · rw [if_neg (mt he.mp H),if_pos (lt_of_not_ge H)]

#print axioms pratt_label_tail_power_normalized
#print axioms pratt_label_deficit_tail_partition
end
end Pratt
