import Suite.PrattResumeEarlyPrimeDyad
import Suite.PrattResumePrimeDyadElementaryLower
import Suite.PrattResumeEulerLateLowerTypical

namespace Pratt
open Set Filter
open scoped Topology BigOperators Classical
noncomputable section

/-- Only the true prime exceptional set and residue count are
analytic inputs. The sample-size bound is derived elementarily. -/
def PrattEarlyResidueDyadInput : Prop :=
  ∀ α∈Set.Ioo (0:ℝ) 1,∃ (C : ℝ) (G : ℕ→Finset ℕ),
    0≤C ∧ (∀ N,G N⊆prattEarlyDyadPrimeSample N) ∧
    Tendsto (fun N : ℕ=>(((prattEarlyDyadPrimeSample N\G N).card:ℕ):ℝ) /
      ((prattEarlyDyadPrimeSample N).card:ℝ)) atTop (𝓝 0) ∧
    (∀ᶠ N : ℕ in atTop,∀ q∈(Finset.range (N+1)).filter Nat.Prime,
      (((G N).filter (fun p=>q∈(p-1).primeFactors)).card:ℝ)≤
        (C*(N:ℝ)/(Real.log N ^ α))/(q:ℝ))

def PrattEarlySourceSeries : Prop :=
  ∀ z∈Set.Ioo (0:ℝ) 1,∀ σ : ℝ,z<σ→Summable (prattEarlySeriesTerm z σ)

theorem pratt_early_prime_sample_count_elementary :
    ∀ᶠ N : ℕ in atTop, (Real.log 4/18)*(N:ℝ)/Real.log (N:ℝ)≤
      ((prattEarlyDyadPrimeSample N).card:ℝ) := by
  have hHalf : Tendsto (fun N : ℕ=>N/2) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro c
    exact ⟨2*c,fun N hN=>by omega⟩
  filter_upwards [hHalf.eventually pratt_prime_dyad_count_elementary,
    eventually_ge_atTop (4:ℕ)] with N hM hN
  let M := N/2
  have NM : N≤3*M := by dsimp [M]; omega
  have MN : 2*M≤N := by dsimp [M]; omega
  have M2 : 2≤M := by dsimp [M]; omega
  have ltM : (1:ℝ)<((2*M:ℕ):ℝ) := by exact_mod_cast (by omega : 1<2*M)
  have lg := Real.log_le_log (by linarith : (0:ℝ)<((2*M:ℕ):ℝ))
    (show (((2*M:ℕ):ℝ))≤(N:ℝ) by exact_mod_cast MN)
  have lg0 := Real.log_pos ltM
  have subS : prattSparsePrimeDyad M⊆prattEarlyDyadPrimeSample N := by
    intro p hp
    obtain ⟨hp,pp⟩:=Finset.mem_filter.mp hp
    obtain ⟨h1,h2⟩:=Finset.mem_Ioc.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1,h2.trans MN⟩,pp⟩
  have d0 := (Real.log_pos (by norm_num : (1:ℝ)<4)).le
  have Hsub : ((prattSparsePrimeDyad M).card:ℝ)≤((prattEarlyDyadPrimeSample N).card:ℝ) := by
    exact_mod_cast Finset.card_le_card subS
  refine le_trans ?_ (hM.trans Hsub)
  have A : (Real.log 4/18)*(N:ℝ)≤(Real.log 4/6)*(M:ℝ) := by
    have H := mul_le_mul_of_nonneg_left (by exact_mod_cast NM : (N:ℝ)≤3*(M:ℝ)) d0
    linarith only [H]
  refine (div_le_div_of_nonneg_right A (lg0.trans_le lg).le).trans ?_
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using
    div_le_div_of_nonneg_left (by positivity : 0≤(Real.log 4/6)*(M:ℝ)) lg0 lg

theorem pratt_early_prime_dyad_without_cardinality_input (ε : ℝ) (he : 0<ε)
    (hSeries : PrattEarlySourceSeries) (hInput : PrattEarlyResidueDyadInput) :
    Tendsto (fun M : ℕ=>((prattEarlyPrimeDyadErrors ε M).card:ℝ)/
      ((prattEarlyDyadPrimeSample (2*M)).card:ℝ)) atTop (𝓝 0) := by
  apply pratt_early_prime_dyad_profile_conditional ε he hSeries
  intro α hα
  obtain ⟨C,G,hC,hS,hO,hR⟩:=hInput α hα
  exact ⟨C,Real.log 4/18,G,hC,div_pos (Real.log_pos (by norm_num)) (by norm_num),
    hS,pratt_early_prime_sample_count_elementary,hO,hR⟩

#print axioms pratt_early_prime_sample_count_elementary
#print axioms pratt_early_prime_dyad_without_cardinality_input
end
end Pratt
