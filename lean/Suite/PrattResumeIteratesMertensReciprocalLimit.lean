import Suite.PrattResumeLabelMertensBand

namespace Pratt
open Filter
open scoped Topology BigOperators Classical
noncomputable section

def prattMertensPrimeReciprocal (t : ℝ) : ℝ :=
  ∑ p∈(Finset.Icc 1 ⌊Real.exp t⌋₊).filter Nat.Prime,1/(p:ℝ)

def prattMertensReciprocalResidual (t : ℝ) : ℝ :=
  prattMertensPrimeReciprocal t-Real.log t

/-- The actual finite-prime prefix has the same exact endpoint
increments as the proved analytic band; no replacement by density. -/
theorem pratt_mertens_reciprocal_residual_cauchy_bound (a b : ℝ)
    (ha : 1≤a) (hab : a≤b) :
    |prattMertensReciprocalResidual b-prattMertensReciprocalResidual a|≤
      2*prattLabelMertensError/a := by
  let P (t : ℝ) := (Finset.Icc 1 ⌊Real.exp t⌋₊).filter Nat.Prime
  let f (p : ℕ) := 1/(p:ℝ)
  have AB : P a⊆P b := by
    intro p hp
    obtain ⟨H,hP⟩ := Finset.mem_filter.mp hp
    obtain ⟨H1,Ha⟩ := Finset.mem_Icc.mp H
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨H1,Ha.trans
      (Nat.floor_mono (Real.exp_le_exp.mpr hab))⟩,hP⟩
  have cut : (P b).filter (fun p : ℕ=>a<Real.log (p:ℝ))=P b\P a := by
    ext p
    constructor
    · intro hp
      obtain ⟨hB,hAP⟩:=Finset.mem_filter.mp hp
      refine Finset.mem_sdiff.mpr ⟨hB,?_⟩
      intro hA
      obtain ⟨HA,hP⟩:=Finset.mem_filter.mp hA
      have A := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp HA).2
      have L := Real.log_le_log (by exact_mod_cast hP.pos) A
      rw [Real.log_exp] at L
      exact (not_le_of_gt hAP) L
    · intro hp
      obtain ⟨hB,hA⟩:=Finset.mem_sdiff.mp hp
      refine Finset.mem_filter.mpr ⟨hB,?_⟩
      by_contra H
      have hP := (Finset.mem_filter.mp hB).2
      have A := Real.exp_le_exp.mpr (le_of_not_gt H)
      rw [Real.exp_log (by exact_mod_cast hP.pos : (0:ℝ)<p)] at A
      exact hA (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hP.pos,
        (Nat.le_floor_iff (Real.exp_pos _).le).mpr A⟩,hP⟩)
  have E : (∑ p∈(P b).filter (fun p : ℕ=>a<Real.log (p:ℝ)),f p)=
      prattMertensPrimeReciprocal b-prattMertensPrimeReciprocal a := by
    rw [cut,eq_sub_iff_add_eq]
    exact Finset.sum_sdiff AB
  have H := pratt_label_mertens_band_mass a b ha hab
  change |(∑ p∈(P b).filter (fun p : ℕ=>a<Real.log (p:ℝ)),f p)-
    (Real.log b-Real.log a)|≤_ at H
  rw [E] at H
  convert H using 1
  congr 1
  unfold prattMertensReciprocalResidual
  ring

/-- Existence of the true prime reciprocal Mertens constant, with an
explicit O(1/t) rate. This is distinct from identifying the product
constant as Euler's constant. -/
theorem pratt_mertens_prime_reciprocal_limit :
    ∃ B : ℝ, Tendsto prattMertensReciprocalResidual atTop (𝓝 B) ∧
      ∀ a : ℝ, 1≤a → |prattMertensReciprocalResidual a-B|≤2*prattLabelMertensError/a := by
  have D0 := pratt_label_mertens_error_nonneg
  have C : CauchySeq prattMertensReciprocalResidual := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    let R := max 1 (2*prattLabelMertensError/ε+1)
    have R0 : 0<R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have Rlt : 2*prattLabelMertensError/ε<R := by
      have H := le_max_right (1:ℝ) (2*prattLabelMertensError/ε+1)
      linarith
    have eR : 2*prattLabelMertensError/R<ε := by
      apply (div_lt_iff₀ R0).mpr
      simpa only [mul_comm] using (div_lt_iff₀ hε).mp Rlt
    refine eventually_atTop.mpr ⟨(R,R),?_⟩
    rintro ⟨a,b⟩ H
    change R≤a ∧ R≤b at H
    have ha : 1≤a := (le_max_left _ _).trans H.1
    have hb : 1≤b := (le_max_left _ _).trans H.2
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
    rw [Real.dist_eq]
    rcases le_total a b with ab|ba
    · rw [abs_sub_comm]
      exact (pratt_mertens_reciprocal_residual_cauchy_bound a b ha ab).trans_lt
        ((div_le_div_of_nonneg_left (by positivity) R0 H.1).trans_lt eR)
    · exact (pratt_mertens_reciprocal_residual_cauchy_bound b a hb ba).trans_lt
        ((div_le_div_of_nonneg_left (by positivity) R0 H.2).trans_lt eR)
  obtain ⟨B,H⟩ := cauchySeq_tendsto_of_complete C
  refine ⟨B,H,?_⟩
  intro a ha
  have T₀ : Tendsto (fun b=>prattMertensReciprocalResidual a-prattMertensReciprocalResidual b)
      atTop (𝓝 (prattMertensReciprocalResidual a-B)) := tendsto_const_nhds.sub H
  have T := T₀.abs
  apply le_of_tendsto T
  filter_upwards [eventually_ge_atTop a] with b hb
  rw [abs_sub_comm]
  exact pratt_mertens_reciprocal_residual_cauchy_bound a b ha hb

#print axioms pratt_mertens_reciprocal_residual_cauchy_bound
#print axioms pratt_mertens_prime_reciprocal_limit
end
end Pratt
