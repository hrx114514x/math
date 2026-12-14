import Suite.PrattResumeQuantitativeActualSingleGroupFixedAfterLoss
namespace QuantitativePratt
open Filter Classical
noncomputable section
/-- In the original fixed small-μ case the qualifying group set is
exactly the sole interval; the two clock-availability assumptions are
eventual consequences of the original literal clock. -/
theorem source_multi_original_small_mu_split_availability :
    ∀ᶠ n : ℕ in atTop, ∀ μ : ℝ, 1/2≤μ → μ≤1 →
    let k := ⌈μ⌉₊
    let J := ⌊Real.log n/μ⌋₊
    ∀ Q : Finset ℕ,Q⊆Finset.range k → k≤2*Q.card →
      Q={0} ∧ 2≤J ∧ (J:ℝ)/n≤1/384 := by
  have hc := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hsmall := Real.isLittleO_log_id_atTop.bound (show 0<(1/768:ℝ) by norm_num)
  filter_upwards [hc.eventually hsmall,
    hc.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4:ℝ))),
    eventually_ge_atTop (1:ℕ)] with n hsmall hlog hn
  intro μ hμ hμ' k J Q hQ hkQ
  have hk : k=1 := by
    have a : k≤1 := Nat.ceil_le.mpr (by simpa using hμ')
    have b : 0<k := Nat.ceil_pos.mpr (by linarith)
    omega
  have hQ' : Q={0} := by
    have hsub : Q⊆{0} := by simpa [hk] using hQ
    have hpos : 0<Q.card := by omega
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hpos
    have e : j=0 := Finset.mem_singleton.mp (hsub hj)
    subst j
    exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hj)
  have hμ0 : 0<μ := by linarith
  have hlog0 : 0≤Real.log (n:ℝ) := by linarith
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hJlo : 2≤J := by
    apply Nat.le_floor
    rw [le_div_iff₀ hμ0]
    push_cast
    linarith
  have hJhi : (J:ℝ)≤2*Real.log n := by
    have a : (J:ℝ) ≤ Real.log n/μ := Nat.floor_le (by positivity)
    apply a.trans
    rw [div_le_iff₀ hμ0]
    have hh := mul_le_mul_of_nonneg_left hμ (by positivity : 0≤2*Real.log (n:ℝ))
    linarith
  have hs : Real.log (n:ℝ) ≤ (1/768)*(n:ℝ) := by
    simpa only [Real.norm_eq_abs,id_eq,abs_of_nonneg hlog0,abs_of_pos hn0] using hsmall
  refine ⟨hQ',hJlo,(div_le_iff₀ hn0).mpr ?_⟩
  linarith only [hJhi,hs]

#print axioms source_multi_original_small_mu_split_availability

end
end QuantitativePratt
