import Suite.PrattResumeGEMCouplingExact
import Suite.PrattResumeBinaryLawUniqueness
namespace Pratt
open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem pratt_gem_centered_law_unique (m n : Measure ℝ)
    [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    (im : PrattCenteredLaw m) (in' : PrattCenteredLaw n)
    (fm : prattGEMLawStep m=m) (fn : prattGEMLawStep n=n) : m=n := by
  apply pratt_measure_eq_of_arbitrarily_close_couplings m n im in'
  let F (p : {η : Measure (ℝ×ℝ) // IsProbabilityMeasure η}) :
      {η : Measure (ℝ×ℝ) // IsProbabilityMeasure η} :=
    letI := p.2
    ⟨prattGEMCoupleStep p.1,inferInstance⟩
  let q (k : ℕ) := F^[k] ⟨m.prod n,inferInstance⟩
  let η (k : ℕ) := (q k).1
  have hp (k : ℕ) : IsProbabilityMeasure (η k) := (q k).2
  have ηs (k : ℕ) : η (k+1)=@prattGEMCoupleStep (η k) (hp k) :=
    congrArg Subtype.val (Function.iterate_succ_apply' F k _ )
  have marg (k : ℕ) : (η k).map Prod.fst=m ∧ (η k).map Prod.snd=n := by
    induction k with
    | zero => change (m.prod n).map Prod.fst=m ∧ (m.prod n).map Prod.snd=n; simp
    | succ k ih =>
      letI := hp k
      rw [ηs]
      constructor
      · have a := pratt_gem_couple_first (η k)
        haveI : IsProbabilityMeasure ((η k).map Prod.fst) :=
          isProbabilityMeasure_map measurable_fst.aemeasurable
        exact a.trans ((prattGEMLawStep_eq_of_eq _ _ ih.1).trans fm)
      · have a := pratt_gem_couple_second (η k)
        haveI : IsProbabilityMeasure ((η k).map Prod.snd) :=
          isProbabilityMeasure_map measurable_snd.aemeasurable
        exact a.trans ((prattGEMLawStep_eq_of_eq _ _ ih.2).trans fn)
  have cost (k : ℕ) : prattCouplingCost (η k)=(1/2 : ℝ)^k*prattCouplingCost (η 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      letI := hp k
      rw [ηs,(pratt_gem_coupled_step_cost_exact _ ((marg k).1.symm ▸ im)
        ((marg k).2.symm ▸ in')).2,ih,pow_succ]
      ring
  intro δ dp
  have ht : Tendsto (fun k=>prattCouplingCost (η k)) atTop (𝓝 0) := by
    rw [show (fun k => prattCouplingCost (η k)) =
      (fun k => (1/2:ℝ)^k*prattCouplingCost (η 0)) from funext cost]
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_const
        (prattCouplingCost (η 0))
  obtain ⟨k,hk⟩ := (ht.eventually_lt_const dp).exists
  exact ⟨η k,hp k,(marg k).1,(marg k).2,hk⟩

#print axioms pratt_gem_centered_law_unique
end
end Pratt
