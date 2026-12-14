import Suite.PrattResumeIteratesSeedAllCappedFromP
import Suite.PrattResumeIteratesOriginalRealFromDensity

namespace Pratt
open Filter Set
open scoped Topology
noncomputable section

theorem pratt_iterates_original_all_capped_density_from_P_BV
    (hP : PrattProgressionP) (hBV : PrattIteratesDyadicBV) :
    PrattOriginalAllCappedLocalDensity := by
  intro m δ hm hm1 hδ hF
  have hF' : δ<m*(1-Real.log m) := by
    rw [pratt_early_profile_eq] at hF
    convert hF using 1 <;> ring
  exact pratt_iterates_capped_density_from_P_BV hP hBV m δ 2 hm hδ hF'

theorem pratt_iterates_original_real_joint_from_P_BV
    (primeOnly : Bool) (ε : ℝ) (he : 0<ε)
    (hSeries : PrattEarlySourceSeries) (hInput : primeOnly=true→PrattEarlyResidueDyadInput)
    (hP : PrattProgressionP) (hBV : PrattIteratesDyadicBV) :
    Tendsto (fun x : ℝ=>((prattRealEulerProfileErrors primeOnly x ε ∪
      prattRealCarmichaelProfileErrors primeOnly x ε).card:ℝ)/
      ((prattActualRealInputDyad primeOnly x).card:ℝ)) atTop (𝓝 0) :=
  pratt_iterates_original_real_joint_from_source_capped_density primeOnly ε he hSeries hInput hBV
    (pratt_iterates_original_all_capped_density_from_P_BV hP hBV)

theorem pratt_iterates_fixed_time_and_product_from_P_BV
    (primeOnly : Bool) (ε : ℝ) (hε : 0<ε) (hε1 : ε≤1)
    (hP : PrattProgressionP) (hBV : PrattIteratesDyadicBV) :
    (Tendsto (fun x : ℝ=>((prattAmbientFixedErrors primeOnly ε x).card:ℝ)/
      ((prattActualFullPrefix primeOnly ⌊x⌋₊).card:ℝ)) atTop (𝓝 0)) ∧
    (Tendsto (fun x : ℝ=>((prattOriginalPhiProductErrors primeOnly ε x).card:ℝ)/
      ((prattActualFullPrefix primeOnly ⌊x⌋₊).card:ℝ)) atTop (𝓝 0)) := by
  obtain ⟨η,a,b,hη,hη1,ha,ham,hmb,hCap⟩ :=
    pratt_iterates_capped_density_from_P_BV hP hBV 1 (1-ε/2) 2
      (by norm_num) (by linarith) (by rw [Real.log_one]; linarith)
  exact pratt_iterates_fixed_time_and_product_from_original_density primeOnly ε η a b
    hε hε1 hη hη1 ha ham hmb hBV hCap

#print axioms pratt_iterates_original_real_joint_from_P_BV
#print axioms pratt_iterates_fixed_time_and_product_from_P_BV
end
end Pratt
