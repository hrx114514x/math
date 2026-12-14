import Suite.PrattResumeEarlyRetainedDyadSummation
import Suite.PrattResumeEarlyRetainedPrimeRows

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

def prattEarlyRetainedRootDyad (Good : ℕ→Prop) (σ : ℝ) (i : ℕ) : ℝ :=
  let M := (2:ℕ)^i
  let w := Real.log (M:ℝ)
  ∑ j∈Finset.Icc 1 ⌊w^(1/32:ℝ)⌋₊,
    ∑ x∈prattEarlyAffinePrimeRoots M 1 0,
      ∑ u∈prattEarlyRetainedFamily Good M 1 0 j w x,
        prattEarlyWeight σ (readPrimePath (M+1+x) u)

theorem pratt_early_retained_root_budget_summable (Good : ℕ→Prop)
    (hGate : PrattEarlyIntermediateGate Good) (σ : ℝ) (hσ : 0<σ) :
    Summable (prattEarlyRetainedRootDyad Good σ) := by
  have hNatPow (i : ℕ) : i+1≤(2:ℕ)^i := by induction i with
    | zero => simp
    | succ i ih => rw [pow_succ]; omega
  have hPow : Tendsto (fun i : ℕ=>(2:ℕ)^i) atTop atTop := tendsto_atTop.2 (fun b=>by
    filter_upwards [eventually_ge_atTop b] with i hi; exact hi.trans ((Nat.le_succ i).trans (hNatPow i)))
  have hLog := Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ=>(m:ℝ)) atTop atTop).comp hPow)
  have hPowNeg := ((tendsto_rpow_neg_atTop (y:=(1/128000:ℝ)) (by norm_num)).comp hLog).eventually_le_const
    (show (0:ℝ)<1/2 by norm_num)
  have ev := hPow.eventually (pratt_early_retained_prime_root_dyad_row Good hGate σ hσ.le)
  have hBound : ∀ᶠ i : ℕ in atTop, prattEarlyRetainedRootDyad Good σ i≤
      (2*(Real.log 4+2))*(prattEarlyDyadLog i)^(-1-(σ+1/128000)) := by
    filter_upwards [ev,hLog.eventually_ge_atTop 1,hPowNeg] with i hRow hw hr
    let M := (2:ℕ)^i
    let w := Real.log (M:ℝ)
    let S := Finset.Icc 1 ⌊w^(1/32:ℝ)⌋₊
    have Hw : 1≤w := hw
    have hw0 := zero_lt_one.trans_le Hw
    have hS (j : ℕ) (hj : j∈S) : 0<j ∧ (j:ℝ)≤w^(1/32:ℝ) := by
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
      exact ⟨hl,(Nat.le_floor_iff (by positivity)).mp hu⟩
    unfold prattEarlyRetainedRootDyad
    dsimp only
    refine (Finset.sum_le_sum (fun j hj=>hRow j (hS j hj).1 (hS j hj).2)).trans ?_
    rw [←Finset.mul_sum]
    have HB := pratt_early_retained_geometric_finite (1/128000) w (by norm_num) hw hr S
      (fun j hj=>(hS j hj).1)
    refine (mul_le_mul_of_nonneg_left HB (by positivity :
      0≤(Real.log 4+2)*(w^(-(1:ℝ))*w^(-σ)))).trans_eq ?_
    change (Real.log 4+2)*(w^(-(1:ℝ))*w^(-σ))*(2*w^(-(1/128000:ℝ)))=2*(Real.log 4+2)*w^(-1-(σ+1/128000))
    rw [show (-1-(σ+1/128000):ℝ)=(-1)+(-σ)+(-(1/128000)) by ring,
      Real.rpow_add hw0,Real.rpow_add hw0]
    ring
  obtain ⟨N,hN⟩ := eventually_atTop.mp hBound
  apply (summable_nat_add_iff N).mp
  refine ((summable_nat_add_iff N).mpr
    ((pratt_early_retained_dyad_budget_summable _ (by positivity : 0<σ+1/128000)).mul_left
      (2*(Real.log 4+2)))).of_nonneg_of_le (fun i=>?_ ) (fun i=>hN _ (by omega))
  unfold prattEarlyRetainedRootDyad
  dsimp only
  exact Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>
    div_nonneg (by norm_num) (mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_natCast_nonneg _) _))

theorem pratt_early_empty_root_budget_summable (σ : ℝ) (hσ : 0<σ) :
    Summable (fun i : ℕ=>∑ q∈prattSparsePrimeDyad ((2:ℕ)^i),prattEarlyWeight σ q) := by
  let f := fun i : ℕ=>∑ q∈prattSparsePrimeDyad ((2:ℕ)^i),prattEarlyWeight σ q
  apply (summable_nat_add_iff 1).mp
  refine ((summable_nat_add_iff 1).mpr
    ((pratt_early_retained_dyad_budget_summable σ hσ).mul_left (Real.log 4))).of_nonneg_of_le
    (fun i=>?_ ) (fun i=>?_ )
  · apply Finset.sum_nonneg
    intro q _
    exact div_nonneg (by norm_num) (mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_natCast_nonneg _) _))
  · let M := (2:ℕ)^(i+1)
    let w := Real.log (M:ℝ)
    have hM : 2≤M := by
      dsimp [M]
      rw [pow_succ]
      have H : 0<(2:ℕ)^i := by positivity
      omega
    have hM' : (1:ℝ)<M := by exact_mod_cast (show 1<M by omega)
    have hM0 := zero_lt_one.trans hM'
    have hw0 := Real.log_pos hM'
    change f (i+1)≤Real.log 4*w^(-1-σ)
    have hR (q : ℕ) (hq : q∈prattSparsePrimeDyad M) : prattEarlyWeight σ q≤1/((M:ℝ)*w^σ) := by
      have hqN := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      have hqR : (M:ℝ)≤q := by exact_mod_cast hqN.le
      have hqLog := Real.log_le_log hM0 hqR
      apply one_div_le_one_div_of_le (show (0:ℝ)<(M:ℝ)*w^σ by positivity)
      exact mul_le_mul hqR (Real.rpow_le_rpow hw0.le hqLog hσ.le) (by positivity) (by positivity)
    calc
      _ ≤ ∑ q∈prattSparsePrimeDyad M,1/((M:ℝ)*w^σ) := Finset.sum_le_sum hR
      _ = ((prattSparsePrimeDyad M).card:ℝ)*(1/((M:ℝ)*w^σ)) := by simp only [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ((M:ℝ)*Real.log 4/w)*(1/((M:ℝ)*w^σ)) :=
        mul_le_mul_of_nonneg_right (pratt_seed_prime_dyad_upper M hM) (by positivity)
      _ = _ := by
        rw [sub_eq_add_neg,Real.rpow_add hw0,Real.rpow_neg_one,Real.rpow_neg hw0.le]
        field_simp [hM0.ne',hw0.ne',(Real.rpow_pos_of_pos hw0 σ).ne'] <;> ring

#print axioms pratt_early_retained_root_budget_summable
#print axioms pratt_early_empty_root_budget_summable
end
end Pratt
