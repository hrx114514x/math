import Suite.PPTV22BufferedPower
import Suite.PPTV22SingleRational

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
local notation "J" => PPTChoi.choi
local notation "Mat" => fun A : Type => Matrix A A ℂ

/-- Strict positivity, rationality, both PT symmetries, and exact
index at ANY prescribed positive rational weight of a rational
bistochastic channel against complete depolarization. -/
theorem arbitrary_exact_strict_PPT_depolarized (m : ℕ) (t : ℚ) (t0 : 0<t) (t1 : t<1) :
    ∃ K : Type, ∃ f : Fintype K, ∃ d : DecidableEq K,
    ∃ P : Mat K→ₗ[ℂ]Mat K, P 1=1 ∧ (∀ Z,(P Z).trace=Z.trace) ∧ RationalPPTLink (J P) ∧
    let T := (t:ℂ)•P+(1-(t:ℂ))•depolarizeMap
    T 1=1 ∧ (∀ Z,(T Z).trace=Z.trace) ∧ (J T).PosDef ∧ RationalPPTLink (J T) ∧
      ∀ n, productSeparable (J (iterPositive T n)) ↔ m<n := by
  obtain ⟨A,f,d,G,hu,ht,hp,hw,hl,hr,hn,he⟩ := arbitrarily_large_exact_rational_PPT_index m
  letI := f
  letI := d
  have tR0 : 0<(t:ℝ) := by exact_mod_cast t0
  have tR1 : (t:ℝ)<1 := by exact_mod_cast t1
  obtain ⟨r,rp,hno⟩ := normalized_buffer_survives G m hu ht hn (t:ℝ) tR0 tR1
  let K := Σ i,padTypes A r i
  let P := assembledBlockLinearMap (padTypes A r) (padMaps G r)
  let T := (t:ℂ)•P+(1-(t:ℂ))•depolarizeMap
  have eq : T=((t:ℝ):ℂ)•P+(1-((t:ℝ):ℂ))•depolarizeMap := by rfl
  have no : ¬productSeparable (J (iterPositive T m)) := by rw [eq]; exact hno
  haveI : Nonempty K := ⟨⟨true,⟨0,rp⟩⟩⟩
  obtain ⟨pu,pt⟩ := padMaps_unital_tp G r rp hu ht
  have pc := padded_choi_rational_ppt G ⟨hp,hw,hl,hr⟩ r
  obtain ⟨tu,tt,tp,tc⟩ := noise_channel_cert P pc pu pt t t0.le t1
  have PE := padMaps_power_EB G r (m+1) rp he
  have yes : productSeparable (J (iterPositive T (m+1))) := by
    rw [eq]
    simpa only [Complex.ofReal_sub,Complex.ofReal_one] using
      noisy_power_EB P pt pu (t:ℝ) tR0.le tR1.le (m+1) PE
  exact ⟨K,inferInstance,inferInstance,P,pu,pt,pc,tu,tt,tp,tc,eb_power_exact_threshold T tc.1 m no yes⟩

#print axioms arbitrary_exact_strict_PPT_depolarized
end
end LeanSuite.PPTSlot
