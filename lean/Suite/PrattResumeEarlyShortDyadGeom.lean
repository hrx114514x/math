import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace Pratt
open scoped Topology
open Filter
noncomputable section
set_option maxHeartbeats 2500000

def prattEarlyShortDyadMajorant (ρ : ℝ) (n : ℕ) : ℝ :=
  ∑' j : ℕ, (((n+2:ℕ):ℝ)) ^ (-1-ρ*((j+1:ℕ):ℝ))

/-- Summing first over positive short-run lengths then over multiplier
dyads. This is the analytic summation of the supplied estimate 3,
not a proof of that sieve estimate. -/
theorem pratt_early_short_dyad_majorant_summable (ρ : ℝ) (hρ : 0<ρ) :
    Summable (prattEarlyShortDyadMajorant ρ) := by
  let A : ℝ := (1-(2:ℝ)^(-ρ))⁻¹
  have hBase : (2:ℝ)^(-ρ)<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have HS : Summable (fun n : ℕ=>A*(((n+2:ℕ):ℝ)^(-1-ρ))) := by
    have H := Real.summable_nat_rpow.mpr (show -1-ρ < -1 by linarith)
    exact ((summable_nat_add_iff 2).mpr H).mul_left A
  apply HS.of_nonneg_of_le
  · intro n
    exact tsum_nonneg fun j=>Real.rpow_nonneg (by positivity) _
  · intro n
    let w : ℝ := (n+2:ℕ)
    have hw2 : 2≤w := by dsimp [w]; exact_mod_cast (show 2≤n+2 by omega)
    have hw : 0<w := by linarith
    let r := w^(-ρ)
    have hr0 : 0≤r := Real.rpow_nonneg hw.le _
    have hrB : r≤(2:ℝ)^(-ρ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hw2 (by linarith)
    have hr1 : r<1 := hrB.trans_lt hBase
    have he (j : ℕ) : w^(-1-ρ*((j+1:ℕ):ℝ))=w^(-1-ρ)*r^j := by
      unfold r
      rw [← Real.rpow_natCast,← Real.rpow_mul hw.le,← Real.rpow_add hw]
      congr 1
      push_cast
      ring
    have hEq : prattEarlyShortDyadMajorant ρ n=w^(-1-ρ)*(1-r)⁻¹ := by
      unfold prattEarlyShortDyadMajorant
      simp_rw [show ((n+2:ℕ):ℝ)=w from rfl,he]
      rw [tsum_mul_left,tsum_geometric_of_lt_one hr0 hr1]
    rw [hEq]
    change _≤A*w^(-1-ρ)
    rw [mul_comm A]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hw.le _)
    unfold A
    exact inv_anti₀ (sub_pos.mpr hBase) (by linarith)

theorem pratt_early_short_dyad_tail_vanishes (ρ : ℝ) (hρ : 0<ρ) :
    Tendsto (fun n : ℕ=>∑' j : ℕ,prattEarlyShortDyadMajorant ρ (j+n)) atTop (𝓝 0) := by
  have H := pratt_early_short_dyad_majorant_summable ρ hρ
  have hE (n : ℕ) :
      (∑' j : ℕ,prattEarlyShortDyadMajorant ρ (j+n))=
        (∑' j : ℕ,prattEarlyShortDyadMajorant ρ j)-
          ∑ j∈Finset.range n,prattEarlyShortDyadMajorant ρ j := by
    have K := H.sum_add_tsum_nat_add n
    linarith
  simp_rw [hE]
  simpa using (tendsto_const_nhds (x:=(∑' j : ℕ,prattEarlyShortDyadMajorant ρ j))).sub
    H.hasSum.tendsto_sum_nat

#print axioms pratt_early_short_dyad_tail_vanishes
end
end Pratt
