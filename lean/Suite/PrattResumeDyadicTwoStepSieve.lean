import Suite.PrattResumeTwoStepGeometric
import Suite.PrattResumeTwoStepPrimeDensity

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1050000

/-- The actual one- and two-step dyadic sieve estimates with explicit
    selectable log-cutoff t, before absorbing the finite endpoint error. -/
theorem pratt_dyadic_two_step_sieve (M n h : ℕ) (t : ℝ)
    (ht : Real.log 2≤t) (htM : 1952*t≤Real.log (M:ℝ))
    (hInit : ∀ p∈cutoffPrimes ⌊Real.exp t⌋₊,p∣n→p=n)
    (Test : ℕ→Prop) [DecidablePred Test]
    (hAvoid : ∀ x<M, Test x → ∀ p∈cutoffPrimes ⌊Real.exp t⌋₊,
        4≤p → ¬p∣n →
          ¬(p∣n*(M+1+x)+1 ∨ p∣h*(n*(M+1+x)+1)+1)) :
    (∑ x ∈ Finset.range M,if Test x then (1:ℤ) else 0 : ℤ) ≤
      (M:ℝ)*Real.exp (4/3)*
        (if h=0 then 8/t else (8/t)^2*((h:ℝ)/(h.totient:ℝ)))+
        4*Real.exp (Real.log (M:ℝ)/4) := by
  classical
  let z := Real.exp t
  let A := ⌊z⌋₊
  let v := Real.log (M:ℝ)
  let Z := ⌈Real.exp (v/8)⌉₊
  let S := (cutoffPrimes A).filter (fun p => 4≤p ∧ ¬p∣n)
  have ht0 : 0<t := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le ht
  have hv : 0<v := (by positivity : 0<1952*t).trans_le htM
  have hz2 : 2≤z := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<2)]
    exact Real.exp_le_exp.mpr ht
  have hzp : 0<z := Real.exp_pos _
  have hAp : 0<A := by
    exact (Nat.lt_of_lt_of_le (by decide : 0<2) ((Nat.le_floor_iff hzp.le).mpr (by exact_mod_cast hz2)))
  have hLogA : t≤Real.log ((A+1:ℕ):ℝ) := by
    have T := Nat.lt_floor_add_one z
    change z < (A:ℝ)+1 at T
    have H := Real.log_le_log hzp (show z≤((A+1:ℕ):ℝ) by push_cast; exact T.le)
    rwa [Real.log_exp] at H
  have hDen : Real.exp (244*Real.log z)≤(Z:ℝ) := by
    unfold z
    rw [Real.log_exp]
    exact (Real.exp_le_exp.mpr (by linarith only [htM])).trans (Nat.le_ceil _)
  have hEnd : (Z:ℝ)^2≤4*Real.exp (v/4) := by
    have H := Nat.ceil_lt_add_one (Real.exp_pos (v/8)).le
    have H' : 1≤Real.exp (v/8) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by positivity)
    have HH : (Z:ℝ)≤2*Real.exp (v/8) := by unfold Z; linarith
    refine (pow_le_pow_left₀ (by positivity : 0≤(Z:ℝ)) HH 2).trans_eq ?_
    rw [mul_pow,←Real.exp_nat_mul]
    congr 1 <;> norm_num <;> ring
  have HC :
      (∏ p∈S,(1-1/(p:ℝ)))≤8/t :=
    (pratt_cutoff_omit_initial_density A n hAp hInit).trans
      (div_le_div_of_nonneg_left (by norm_num) ht0 hLogA)
  have HC0 : 0≤∏ p∈S,(1-1/(p:ℝ)) := by
    apply Finset.prod_nonneg
    intro p hp
    have H : (4:ℝ)≤p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (show (0:ℝ)<p by linarith)).mpr (by linarith)
  have HS (p : ℕ) (hp : p∈S) : p.Prime ∧ 3≤p :=
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,
      (by decide : 3≤4).trans (Finset.mem_filter.mp hp).2.1⟩
  have HG := pratt_two_step_geometric S Z M (M+1) n h z hz2 hDen
    (Finset.filter_subset _ _) (fun p hp=>(Finset.mem_filter.mp hp).2) Test
    (fun x hx hT p hp=>hAvoid x hx hT p (Finset.mem_filter.mp hp).1
      (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2)
  refine HG.trans (add_le_add ?_ hEnd)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hh : h=0
  · subst h
    simpa only [dvd_zero,if_true] using HC
  · rw [if_neg hh]
    exact (pratt_two_step_euler_density S h (Nat.pos_of_ne_zero hh) HS).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ HC0 HC _) (by positivity))

#print axioms pratt_dyadic_two_step_sieve
end
end Pratt
