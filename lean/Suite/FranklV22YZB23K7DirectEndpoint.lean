import Suite.FranklV22YZB23K7Direct
import Suite.FranklV22ShiftSeriesEndpoint
namespace FranklV22YZB23K7DirectEndpoint
open Real Set Filter
open scoped Topology
open Finset (range sum_range_succ sum_nonneg)
open FranklV22YZB23K7Direct
open FranklV22YZB23K6Moment (b H H_series component)
open FranklV22YZB23K6Reciprocal (z)
open FranklV22YZB23K6ActualQuotient (V)
open FranklV22YZB22K5EntropyContact (D_at_one)
open FranklV22YZB22Support (coeff4 slopeG)
open FranklV22YZB18LiteralIdentity (M)

theorem harmonic_diff_sum :
    HasSum (fun n : ℕ=>(1:ℝ)/((n+1:ℝ)*(n+2))) (1:ℝ) := by
  let f := fun n : ℕ=>(1:ℝ)/((n+1:ℝ)*(n+2))
  have P (N : ℕ) : (∑ n∈range N,f n)=1-((N:ℝ)+1)⁻¹ := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ,ih]
      simp only [f,Nat.cast_succ]
      have H1 : (N:ℝ)+1≠0 := by positivity
      have H2 : (N:ℝ)+2≠0 := by positivity
      rw [show (N:ℝ)+1+1=(N:ℝ)+2 by ring]
      field_simp [H1,H2]
      <;> ring
  have S : Summable f := summable_of_sum_range_le (fun _=>by dsimp [f]; positivity)
    (fun N=>by rw [P]; exact sub_le_self _ (by positivity))
  rw [Summable.hasSum_iff_tendsto_nat S]
  simp only [P]
  have ht : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_inv_atTop_zero.comp ht)

theorem H_at_one_series (q : ℝ) : HasSum (fun n : ℕ=>b q n) (H q 1) := by
  have B : HasSum (fun n : ℕ=>if n=0 then A q else 0) (A q) := by
    simpa [eq_comm] using hasSum_ite_eq (0:ℕ) (A q)
  have C : HasSum (fun n : ℕ=>if n=1 then coeff4 q else 0) (coeff4 q) := by
    simpa [eq_comm] using hasSum_ite_eq (1:ℕ) (coeff4 q)
  convert (((harmonic_diff_sum.mul_left M).sub B).add C) using 1
  · ext n
    simp [b,A,div_eq_mul_inv]
  · unfold H A
    rw [D_at_one]
    norm_num
  
theorem actual_directV_at_one {q : ℝ} (Q : q∈Ioo (0:ℝ) 1) :
    V q 1=directV q 1 := by
  have E1 := ((H_at_one_series q).sub ((H_series (q:=q) Q).mul_left 2)).add
    (H_series (q:=q) (square_legal Q))
  have E2 := ((H1_series (q:=q) Q).sub
    ((H1_series (q:=q) (square_legal Q)).mul_left q)).mul_left (2*z q 1)
  have E3 := (H12_series (q:=q) (square_legal Q)).mul_left ((z q 1)^2)
  have F := E1.sub E2 |>.add E3
  have G : HasSum (fun n : ℕ=>b q n*(component (n+1) q 1)^2) (directV q 1) := by
    convert F using 1
    · ext n
      simp only [Pi.add_apply,Pi.sub_apply,component,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,
        one_pow,pow_succ,pow_mul]
      ring
    · simp [directV]
  exact G.tsum_eq
end FranklV22YZB23K7DirectEndpoint
#print axioms FranklV22YZB23K7DirectEndpoint.actual_directV_at_one
