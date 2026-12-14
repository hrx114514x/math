import Suite.PrattResumeEulerTimeRounding
import Suite.PrattResumeEarlyThreshold

namespace Pratt
open scoped BigOperators Topology
open Filter Classical
noncomputable section
set_option maxHeartbeats 4000000

/-- The actual prime band (L^a,2L^a], with L=exp T. -/
def prattEulerTimePrimeBand (a T : ℝ) : Finset ℕ :=
  (Finset.range (⌊2*Real.exp (a*T)⌋₊+1)).filter
    (fun q=>q.Prime ∧ Real.exp (a*T)<(q:ℝ))

theorem pratt_euler_time_prime_band_mem (a T : ℝ) (q : ℕ) :
    q∈prattEulerTimePrimeBand a T ↔
    q.Prime ∧ Real.exp (a*T)<(q:ℝ) ∧ (q:ℝ)≤2*Real.exp (a*T) := by
  unfold prattEulerTimePrimeBand
  rw [Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff,
    Nat.le_floor_iff (by positivity : 0≤2*Real.exp (a*T))]
  tauto

/-- The source first/last-time corollary as a conditional transfer
for either uniform finite input model. In addition to the prime-band
nonemptiness, the hypotheses state exactly the still-supplied analytic
events and budgets; the first/last and four error claims are literal. -/
theorem pratt_euler_source_first_last_conditional
    (Sample Exceptional : ℕ→Finset ℕ) (T d : ℕ→ℝ) (a c ε : ℝ)
    (hε : 0<ε) (hc : ε<c) (hb : ε<1-a)
    (_hProfile : prattEarlyEulerProfile c=a)
    (hT : Tendsto T atTop atTop) (hD : Tendsto d atTop (𝓝 0))
    (hExc : Tendsto (fun Q : ℕ=>((Exceptional Q).card:ℝ)/((Sample Q).card:ℝ)) atTop (𝓝 0))
    (hBand : ∀ᶠ Q : ℕ in atTop,(prattEulerTimePrimeBand a (T Q)).Nonempty)
    (hAnalytic : ∀ᶠ Q : ℕ in atTop,∀ n∈Sample Q,n∉Exceptional Q→
      let S := prattEulerTimePrimeBand a (T Q)
      let J := prattTimeEarlyCut c ε (T Q)
      let K := prattTimeLateCut (1-a) ε (T Q)
      let s := prattTimeWindowLo c ε (T Q)
      let t := prattTimeWindowHi (1-a) ε (T Q)
      0<n ∧ prattEulerWindowHolds S n s t ∧
      (∀ q∈S, Real.exp ((1-a-ε/4)*T Q)≤(prattEulerV n q ⌊T Q⌋₊:ℝ)) ∧
      (((prattEulerWindowLabels S n 0 J).card:ℝ)+
        ((prattEulerWindowLabels S n K n).card:ℝ)+
        ((prattEulerLargeLife S n (Real.exp ((1-a+ε/4)*T Q))).card:ℝ))≤d Q*(S.card:ℝ)) :
    ∀ η : ℝ, 0<η→
      Tendsto (fun Q : ℕ=>(((Sample Q).filter (fun n=>
        (¬∀ q∈prattEulerTimePrimeBand a (T Q),∀ k : ℕ,
          (c+ε)*T Q≤(k:ℝ)→(k:ℝ)≤Real.exp ((1-a-ε)*T Q)→phiActive n k q) ∨
        η<prattEulerFourErrorFraction (prattEulerTimePrimeBand a (T Q)) n ⌊T Q⌋₊ (T Q) c (1-a) ε)).card:ℝ)/
        ((Sample Q).card:ℝ)) atTop (𝓝 0) := by
  intro η hη
  let S (Q : ℕ) := prattEulerTimePrimeBand a (T Q)
  let J (Q : ℕ) := prattTimeEarlyCut c ε (T Q)
  let K (Q : ℕ) := prattTimeLateCut (1-a) ε (T Q)
  let s (Q : ℕ) := prattTimeWindowLo c ε (T Q)
  let t (Q : ℕ) := prattTimeWindowHi (1-a) ε (T Q)
  let k₀ (Q : ℕ) := ⌊T Q⌋₊
  obtain ⟨T₀,HR⟩ := pratt_time_source_rounding c (1-a) ε hε hc hb
  have hLarge := hT.eventually_ge_atTop T₀
  have hScale : ∀ᶠ Q : ℕ in atTop, (S Q).Nonempty ∧ 0<T Q ∧ Real.log 2≤(ε/4)*T Q ∧
      c-ε≤(J Q:ℝ)/(T Q) ∧ Real.log (1+(K Q:ℝ))/(T Q)≤1-a+ε ∧
      (s Q:ℝ)/(T Q)≤c+ε ∧ 1-a-ε≤Real.log (1+(t Q:ℝ))/(T Q) ∧ s Q≤t Q := by
    filter_upwards [hLarge,hBand] with Q hQ hB
    obtain ⟨ht,hlog,hJ,hK,hs,ht',hs',_⟩ := HR (T Q) hQ
    exact ⟨hB,ht,hlog,hJ,hK,hs,ht',hs'⟩
  have H := pratt_euler_four_times_conditional_typical Sample Exceptional S k₀ J K s t T d c (1-a) ε
    (by linarith) hε hExc hD hScale hAnalytic η hη
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (Eventually.of_forall (fun Q=>by positivity))
  filter_upwards [hLarge] with Q hQ
  obtain ⟨_,_,_,_,_,_,_,hW⟩ := HR (T Q) hQ
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hN,hE⟩ := Finset.mem_filter.mp hn
  refine Finset.mem_filter.mpr ⟨hN,?_⟩
  rcases hE with hE|hE
  · left
    intro h
    exact hE (fun q hq k hlo hhi=>h q hq k (hW k hlo hhi))
  · exact Or.inr hE

#print axioms pratt_euler_source_first_last_conditional
end
end Pratt
